from pathlib import Path
import hashlib, json, re
ROOT = Path(__file__).resolve().parent
BASE, ADD = ROOT/'replay', ROOT/'AK3-length12-insertion-007'
EXPECTED = "'AK3.Cost13.Batch.original_requires_cost13_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def sums(root, manifest):
    lines = manifest.read_text(encoding='utf-8').splitlines()
    for line in lines:
        h, rel = line.split('  ', 1)
        if sha(root/rel) != h:
            raise ValueError('SHA-256 mismatch: '+rel)
    return len(lines)
def plan():
    baseline = {Path(n).with_suffix('').as_posix().replace('/','.') for n in (BASE/'LOCAL_MODULES.txt').read_text().splitlines()}
    assert len(baseline) == 1116
    seen, order = set(), []
    def visit(p):
        if p in seen: return
        seen.add(p)
        for line in p.read_text(encoding='utf-8-sig').splitlines():
            if line.startswith('import '):
                for name in line.split()[1:]:
                    if name == '--': break
                    path = ADD/Path(*name.split('.')).with_suffix('.lean')
                    if path.is_file(): visit(path)
                    elif name not in baseline and not name.startswith(('Mathlib','Lean','Init','Std','Aesop','Batteries')): raise ValueError('Missing import: '+name)
        order.append(p)
    visit(ADD/'AK3Cap13PackDone.lean')
    return order
def verify():
    n = sums(ROOT, ROOT/'SHA256SUMS')
    assert sums(BASE, BASE/'SHA256SUMS') == 1124
    e = ROOT/'evidence'
    s = json.loads((e/'SUB_CHECK.json').read_text(encoding='utf-8-sig'))
    assert s['checked_shards'] == s['total_shards'] == 972 and s['checked_packs'] == 242 and s['checked_groups'] == 36
    assert s['cover_checked'] and s['status']['state'] == 'passed' and s['final_axiom_audit'] == EXPECTED
    assert EXPECTED in (e/'AK3Cap13PackDone.log').read_text(encoding='utf-8-sig')
    forbidden = ('sorryAx', 'Lean.ofReduceBool', 'Lean.trustCompiler')
    assert not any(a in s['final_axiom_audit'] for a in forbidden)
    r = json.loads((ADD/'packs.json').read_text(encoding='utf-8-sig'))
    names = [a['name'] for a in r['packs']] + r['groups'] + [f'AK3Cap13Shard{i:04}' for i in r['reuse']] + ['AK3Cap13CoverChecked','AK3Cap13PackDone']
    for a in names:
        rec = json.loads((e/'receipts'/f'{a}.pass.json').read_text(encoding='utf-8-sig'))
        assert rec['name'] == a and sha(ADD/f'{a}.lean') == rec['source_sha256'].lower()
    order = plan()
    assert set(names).issubset({p.stem for p in order})
    print(f'PASS_SNAPSHOT files={n}; add-on dependency closure={len(order)}')
if __name__ == '__main__':
    verify()
