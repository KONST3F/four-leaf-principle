"""Adapted from Critical Finiteness (Apache 2.0). Build, audit and replay."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
from collections import Counter


ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CACHE_ENTRIES = {".git", ".lake"}


def audit_sources():
    sources = [*ROOT.glob("*.lean"), *ROOT.glob("Critical/**/*.lean"),
               *ROOT.glob("Tanglegrams/**/*.lean"), *ROOT.glob("FourLeaf/**/*.lean")]
    for path in sorted(sources):
        relative = path.relative_to(ROOT)
        text = path.read_text(encoding="utf-8")
        statements = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        statements = re.sub(r"--[^\n]*", "", statements)
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|debug\.skipKernelTC)\b", statements):
            raise SystemExit(f"Unexpected proof hole or axiom in {relative}")


def manifest_fingerprint(manifest):
    canonical = json.dumps(manifest, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def cache_entry(name, relative):
    return relative in CACHE_ENTRIES or (
        name == "proofwidgets" and relative == "widget/package-lock.json.hash"
    )


def canonical_source(content):
    if b"\r\n" not in content or b"\0" in content:
        return content
    try:
        content.decode("utf-8")
    except UnicodeDecodeError:
        return content
    return content.replace(b"\r\n", b"\n")


def package_fingerprint(directory, name, symlinks):
    files = {}
    pending = [directory]
    while pending:
        for path in pending.pop().iterdir():
            relative = path.relative_to(directory).as_posix()
            info = path.lstat()
            if stat.S_ISLNK(info.st_mode):
                if relative not in symlinks:
                    raise ValueError(f"unexpected symbolic link: {relative}")
                target = os.readlink(path).replace(os.sep, "/")
                if target != symlinks[relative]:
                    raise ValueError(f"symbolic link has the wrong target: {relative}")
                files[relative] = hashlib.sha256(target.encode("utf-8")).digest()
                continue
            if getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT:
                raise ValueError(f"unexpected filesystem redirect: {relative}")
            if cache_entry(name, relative):
                continue
            if stat.S_ISDIR(info.st_mode):
                pending.append(path)
            elif stat.S_ISREG(info.st_mode):
                # Git on Windows can store a tracked symbolic link as its target text.
                content = path.read_bytes()
                if relative not in symlinks:
                    content = canonical_source(content)
                files[relative] = hashlib.sha256(content).digest()
            else:
                raise ValueError(f"unexpected filesystem entry: {relative}")

    digest = hashlib.sha256()
    for relative, blob in sorted(files.items()):
        digest.update(relative.encode("utf-8") + b"\0" + blob)
    return len(files), digest.hexdigest()


def verify_package(directory, dependency, pin):
    name = dependency["name"]
    revision = dependency["rev"]
    if not directory.is_dir() or directory.is_symlink():
        raise SystemExit(f"Missing or redirected local dependency: {name}")
    if getattr(directory.lstat(), "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT:
        raise SystemExit(f"Missing or redirected local dependency: {name}")
    if not (directory / dependency["configFile"]).is_file():
        raise SystemExit(f"Local dependency {name} has no {dependency['configFile']}")
    try:
        count, digest = package_fingerprint(directory, name, pin.get("symlinks", {}))
    except OSError as error:
        raise SystemExit(f"Cannot read local dependency {name} at {revision}: {error.strerror}") from None
    except ValueError as error:
        raise SystemExit(f"Cannot verify local dependency {name} at {revision}: {error}") from None
    if (count, digest) != (pin["file_count"], pin["sha256"]):
        raise SystemExit(
            f"Local dependency {name} does not match pinned revision {revision} "
            f"(expected {pin['file_count']} files, examined {count}). "
            "Use a clean checkout or source export of that revision."
        )
    return count


def offline_options(package_directory):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    pins = json.loads((ROOT / "dependency-pins.json").read_text(encoding="utf-8"))
    if pins["format"] != 1 or pins["manifest_sha256"] != manifest_fingerprint(manifest):
        raise SystemExit("The offline dependency pins do not match lake-manifest.json")
    entries = []
    checked_files = 0
    for dependency in manifest["packages"]:
        name = dependency["name"]
        pin = pins["packages"].get(name)
        if pin is None or pin["revision"] != dependency["rev"]:
            raise SystemExit(f"No matching offline pin for dependency {name}")
        directory = package_directory.resolve() / name
        checked_files += verify_package(directory, dependency, pin)
        entry = {
            key: dependency[key]
            for key in ("name", "scope", "configFile", "manifestFile", "inherited")
        }
        entries.append(dict(entry, type="path", dir=directory.as_posix()))
    print(f"Verified pinned source contents for {len(entries)} dependencies ({checked_files} files).", flush=True)
    target = ROOT / ".lake" / "offline-packages.json"
    target.parent.mkdir(exist_ok=True)
    target.write_text(
        json.dumps({"version": manifest["version"], "packages": entries}),
        encoding="utf-8",
    )
    return ["--packages=.lake/offline-packages.json", "--no-cache"]


def check_pins():
    spec = (ROOT / "FourLeaf/Spec.lean").read_text(encoding="utf-8")
    pin = (ROOT.parent / "blueprint/spec.sha256").read_text().split()[0]
    if hashlib.sha256(spec.encode()).hexdigest() != pin:
        raise SystemExit("The target specification changed")
    expected = set()
    for line in (ROOT.parent / "docs/provenance.txt").read_text().splitlines():
        digest, origin = line.split("  ", 1)
        path = ROOT / origin.split("/lean/")[1]
        expected.add(path)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Changed upstream module: {path.name}")
    if expected != set(ROOT.glob("Critical/*.lean")) | set(ROOT.glob("Tanglegrams/*.lean")):
        raise SystemExit("Upstream inventory mismatch")


def run(command):
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    text = result.stdout
    if result.returncode:
        # Keep local paths, process environments and identities out of diagnostics.
        print("Command failed:", command[0], "exit", result.returncode)
        for line in text.splitlines():
            if "@" not in line and not re.search(r"[A-Za-z]:[\\/]|/home/|/Users/|trace:", line):
                if line.startswith(("error:", "leanchecker", "uncaught exception")):
                    print(line[:300])
        raise SystemExit(result.returncode)
    return text


def replay(options):
    files = {'.'.join(p.relative_to(ROOT).with_suffix('').parts): p
             for folder in ['FourLeaf', 'Critical', 'Tanglegrams']
             for p in (ROOT / folder).glob('*.lean')}
    files.update(FourLeaf=ROOT / 'FourLeaf.lean', Verify=ROOT / 'Verify.lean')
    seen = set()

    def visit(name):
        if name in seen or name not in files:
            return
        seen.add(name)
        source = files[name].read_text(encoding='utf-8-sig')
        for other in re.findall(r'^(?:public )?import[ \t]+([\w.]+)', source, re.M):
            visit(other)

    visit('Verify')
    if seen != set(files):
        raise SystemExit("Outside replay closure: " + ", ".join(sorted(set(files)-seen)))
    print("Replaying Verify and all its imports from an empty kernel environment",
          dict(Counter(x.split('.')[0] for x in seen)), flush=True)
    output = run(["lake", *options, "env", "leanchecker", "--fresh", "-v", "Verify"])
    if "replaying Verify with --fresh" not in output:
        raise SystemExit("Missing fresh replay confirmation")
    print("Fresh kernel replay passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, help="directory with the pinned packages already present")
    args = parser.parse_args()
    audit_sources()
    check_pins()
    options = offline_options(args.packages) if args.packages else []
    print("Building the library", flush=True)
    log = run(["lake", *options, "build"])
    warnings = [line for line in log.splitlines() if line.startswith("warning:")]
    if any("FourLeaf" in line or "Verify.lean" in line for line in warnings):
        raise SystemExit("New module warnings found")
    print(len(warnings), "upstream build warnings")
    audit = run(["lake", *options, "env", "lean", "Verify.lean"])
    if "warning:" in audit:
        raise SystemExit("Warning in the statement audit")
    sys.stdout.reconfigure(encoding="utf-8")
    print("\n".join(line for line in audit.splitlines() if line.startswith(chr(39)) and "@" not in line))
    requested = set(re.findall(r"^#print axioms (\S+)", (ROOT / "Verify.lean").read_text(encoding="utf-8"), re.M))
    audited = set()
    for name, axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", audit, re.M):
        used = set(axioms.split(", ")) if axioms else set()
        if used - ALLOWED_AXIOMS:
            raise SystemExit(f"{name} uses unexpected axioms: {', '.join(sorted(used - ALLOWED_AXIOMS))}")
        audited.add(name)
    if not requested or requested != audited:
        raise SystemExit(f"Unexpected axiom report: missing {sorted(requested - audited)}")

    replay(options)
    print(run([sys.executable, "-B", "check_seven.py"]).strip())


if __name__ == "__main__":
    main()
