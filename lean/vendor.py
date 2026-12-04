"""Copy the local import closure from the two sibling projects, recording provenance."""
from pathlib import Path
import hashlib, re
root = Path(__file__).resolve().parent
sources = ['critical-tanglegram-finiteness', 'tanglegram-crossing-bound']
pattern = r'^(?:public )?import\s+([\w.]+)'
todo = [name for p in (root/'FourLeaf').glob('*.lean')
        for name in re.findall(pattern, p.read_text(encoding='utf-8-sig'), re.M)]
seen = {}
while todo:
    name = todo.pop()
    if name in seen or not name.startswith(('Critical.', 'Tanglegrams.')):
        continue
    rel = Path(name.replace('.', '/') + '.lean')
    paths = [(s, root.parents[1] / s / 'lean' / rel) for s in sources]
    found = [(s, p) for s, p in paths if p.exists()]
    if not found:
        raise ValueError('Missing source: '+name)
    data = found[0][1].read_bytes()
    assert all(p.read_bytes() == data for _, p in found)
    assert not (root/rel).exists() or (root/rel).read_bytes() == data
    (root/rel).parent.mkdir(exist_ok=True)
    (root/rel).write_bytes(data)
    seen[name] = f'{hashlib.sha256(data).hexdigest()}  {found[0][0]}/lean/{rel.as_posix()}'
    todo.extend(re.findall(r'^(?:public )?import\s+([\w.]+)', data.decode('utf-8-sig'), re.M))
(root.parent/'docs'/'provenance.txt').write_text('\n'.join(sorted(seen.values()))+'\n', encoding='utf8')
print(len(seen), 'modules')
