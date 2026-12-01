from verify_snapshot import ROOT, BASE, ADD, EXPECTED, plan, verify
import os, subprocess

verify()
version = subprocess.check_output(['lean','--version'], text=True)
if 'version 4.35.0' not in version:
    raise SystemExit(version)
import json
for pkg in json.loads((BASE/'lake-manifest.json').read_text())['packages']:
    got = subprocess.check_output(['git','-C',str(BASE/'.lake'/'packages'/pkg['name']), 'rev-parse','HEAD'],text=True).strip()
    if got != pkg['rev']: raise SystemExit('Dependency revision mismatch: '+pkg['name'])
baseout, addout, logs = BASE/'replay-build', ROOT/'fresh-addon', ROOT/'fresh-build-logs'
for p in (baseout, addout, logs):
    if p.exists(): raise SystemExit('Use a fresh extraction: '+str(p))
for p in (baseout, addout, logs): p.mkdir()
src = BASE/'src'
env = os.environ.copy()
deps = env.get('LEAN_PATH', '')
env['LEAN_PATH'] = os.pathsep.join([str(addout),str(baseout),deps])
def run(file, root, dest, label, stack, mem):
    dest.parent.mkdir(parents=True, exist_ok=True)
    log = logs/(label+'.log')
    cmd = ['lean','-j1','-s',str(stack),'-M',str(mem),'-DElab.async=false','--root='+str(root),'-o',str(dest),str(file)]
    print(label, file.name, flush=True)
    with log.open('wb') as f: result = subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=env,cwd=BASE)
    if result.returncode or not dest.is_file(): raise SystemExit('Build failed, see '+str(log))
    return log
for i, name in enumerate((BASE/'LOCAL_MODULES.txt').read_text().splitlines(),1):
    run(src/name, src, (baseout/name).with_suffix('.olean'),f'base-{i:04}',131072,7168)
for file in plan():
    log = run(file, ADD, addout/(file.stem+'.olean'), file.stem,65536,3072)
    if file.stem == 'AK3Cap13PackDone':
        audit = log.read_text(encoding='utf-8',errors='replace')
        if EXPECTED not in audit or 'sorryAx' in audit: raise SystemExit('Final audit failed: '+str(log))
        print(EXPECTED)
print('PASS_COST13_KERNEL_REBUILD')
