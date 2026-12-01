from pathlib import Path
import argparse, hashlib, os, subprocess, tempfile
p=argparse.ArgumentParser()
p.add_argument('workspace',type=Path)
p.add_argument('--sub-incremental',action='store_true')
a=p.parse_args()
root=a.workspace.resolve()
replay=root/'replay'
supp=Path(__file__).resolve().parent
names=['AK3ThirdTwistBase','AK3PhiInjective','AK3Cap13Connect']
audit={
 'AK3ThirdTwistBase':'AK3.LabelReplay.Grounding.EndoLimit.four_descends',
 'AK3PhiInjective':'AK3.PhiSplit.phiZ_injective',
 'AK3Cap13Connect':'AK3.Cap13Connect.fixed_witness_requires_cost13'}
for ln in (supp/'SOURCE_SHA256SUMS').read_text().splitlines():
    h,n=ln.split('  ',1)
    if hashlib.sha256((supp/n).read_bytes()).hexdigest()!=h: raise SystemExit('hash mismatch: '+n)
v=subprocess.check_output(['lean','--version'],cwd=replay,text=True)
if 'version 4.35.0' not in v: raise SystemExit(v)
print(v.strip(),flush=True)
deps=[replay/'replay-build']
env=os.environ.copy()
if a.sub_incremental:
    deps += [root/'AK3-length12-insertion-007'/'object']
    deps += [root/f'AK3-length12-insertion-{i:03}' for i in (6,5,4)]
    deps += [root/'AK3-length12-lean-001']
    deps += [k/'.lake'/'build'/'lib'/'lean' for k in sorted((replay/'.lake'/'packages').iterdir()) if k.is_dir()]
else:
    deps += [root/'fresh-addon']
    if not env.get('LEAN_PATH'): raise SystemExit('Run via lake env from replay')
if not any((d/'AK3Cap13PackDone.olean').is_file() for d in deps): raise SystemExit('Build base package first')
with tempfile.TemporaryDirectory(prefix='ak3-cap13-connect-') as tmp:
    env['LEAN_PATH']=os.pathsep.join([tmp,*map(str,deps),env.get('LEAN_PATH','')])
    for n in names:
        print('START '+n,flush=True)
        r=subprocess.run(['lean','-j1','-s','65536','-M','3072','--root='+str(supp),'-o',str(Path(tmp)/(n+'.olean')),str(supp/(n+'.lean'))],cwd=replay,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=r.stdout.decode('utf-8','replace')
        print(out,end='',flush=True)
        expected=f"'{audit[n]}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if r.returncode or expected not in out or any(x in out for x in ('sorryAx','Lean.ofReduceBool','Lean.trustCompiler')):
            raise SystemExit('FAIL '+n)
        print('PASS '+n,flush=True)
print('PASS_COST13_CONNECTION_SUPPLEMENT',flush=True)
