# Reproducing the verification

Use Lean and Lake from [lean-toolchain](../lean/lean-toolchain), Python 3.10 or newer, and the versions in [lake-manifest.json](../lean/lake-manifest.json). Run commands in the `lean` directory. No editable sibling project is needed to check the proof.

## With dependency downloads available

```sh
lake exe cache get
python verify.py
```

Keep the supplied manifest to reproduce the pinned versions. The verifier checks the source inventory, specification digest, compilation, expanded statements, axiom reports, replay and the small diagnostic. The full replay can take appreciably longer than incremental compilation.

## With an existing offline package cache

```sh
python verify.py --packages /path/to/packages
```

The directory contains one folder per pinned Lake dependency, including mathlib, with compatible build caches. A checkout without Git metadata is supported. The verifier recomputes the source fingerprints in [dependency-pins.json](../lean/dependency-pins.json) and writes a local path override only under `.lake`. It checks package source files against the recorded pins, ignoring build and Git directories. The path override is local machine state. It must stay out of any source copy. Cache fingerprints do not authenticate the compiler or cached binaries.

For a clean run copy the project without any `.lake` or Python cache directory and run the same command there. The local modules will all be rebuilt. Dependency binaries may still be reused. The project uses the two upstream libraries as source code. [vendor.py](../lean/vendor.py) is solely a maintenance tool for reconstructing their import closure in the original sibling-directory arrangement.

## Checking the specification digest separately

From the `lean` directory, run the following command. It prints the normalized SHA-256 value for comparison with [the recorded digest](../blueprint/spec.sha256).

```sh
python -c "import hashlib, pathlib; print(hashlib.sha256(pathlib.Path('FourLeaf/Spec.lean').read_text(encoding='utf-8').encode('utf-8')).hexdigest())"
```

## What each check establishes

* [Spec](../lean/FourLeaf/Spec.lean) can be built on its own with `lake build FourLeaf.Spec`. It imports the original critical model and ordered real sums. The public proof modules are downstream. The verifier normalizes line endings to LF before computing the [specification digest](../blueprint/spec.sha256) in UTF-8. A raw file hash can differ on CRLF files. The repository-wide `SHA256SUMS.txt` records the exact bytes, including line endings.
* [Verify](../lean/Verify.lean) independently spells out the main statements and requires the actual proofs to inhabit those types. It asks Lean for transitive axioms. The driver requires a report for every requested name and rejects anything outside `propext`, `Classical.choice` and `Quot.sound`.
* The driver checks that the import closure of Verify covers all local modules. It runs `lake env leanchecker --fresh -v Verify` with the same package options. In Lean 4.35 this replays the imported constants into a fresh kernel environment. The built-in checker uses Lean's kernel. This is not an independent kernel implementation.
* The negative control [Seven](../lean/FourLeaf/Seven.lean) shows that simply choosing two nonadjacent marks can fail even with unit costs. Its finite reductions are kernel checked. The local recursion-depth increase concerns elaboration. The separate [Python check](../lean/check_seven.py) computes the four protected minima by enumerating full frontiers. No mathematical theorem imports Python results.
* [Statement review](statement-review.md) describes the semantic audit. Neither checking the source digest nor comparing types in one Lean environment implements the separate Lean Comparator protocol. Consult the [run record](progress.md) for which checks were actually performed.
