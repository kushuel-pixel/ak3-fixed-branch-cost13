from pathlib import Path
import ctypes, hashlib, json, os, subprocess, time

root = Path(__file__).resolve().parent
src = root / 'src'
out = root / 'replay-build'
status = root.parent / 'build-resume-status.json'
logs = root.parent / 'resume-module-logs'
def state(stage, count, **extra):
    data = dict(stage=stage, count=count, total=1116, **extra)
    tmp = status.with_suffix('.tmp')
    tmp.write_text(json.dumps(data), encoding='utf-8')
    tmp.replace(status)
def free_bytes():
    a = (ctypes.c_ulonglong * 8)()
    a[0] = ctypes.sizeof(a)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(a)):
        raise OSError('Cannot read system memory')
    return a[2]

for line in (root/'SHA256SUMS').read_text().splitlines():
    h, rel = line.split('  ', 1)
    if hashlib.sha256((root/rel).read_bytes()).hexdigest() != h:
        raise SystemExit('source hash mismatch: '+rel)
manifest = json.loads((root/'lake-manifest.json').read_text())
for p in manifest['packages']:
    have = subprocess.check_output(['git','-C',str(root/'.lake'/'packages'/p['name']),'rev-parse','HEAD'], text=True).strip()
    if have != p['rev']:
        raise SystemExit('unexpected revision: '+p['name'])
version = subprocess.check_output(['lean','--version'],text=True).strip()
if 'version 4.35.0' not in version:
    raise SystemExit(version)
mods = (root/'LOCAL_MODULES.txt').read_text().splitlines()
if len(mods) != 1116 or len(set(mods)) != 1116 or mods[-1] != 'AK3FactorBridgeBudgetEleven.lean':
    raise SystemExit('unexpected module list')
if any(src.rglob('*.olean')):
    raise SystemExit('pre-existing project object detected in source tree')
old = json.loads((root.parent/'build-status.json').read_text())
if old != dict(stage='failed',count=38,total=1116,module='AK3ReadPos10.lean',exit=3221226505):
    raise SystemExit('unexpected initial run status')
have = {p.relative_to(out).as_posix() for p in out.rglob('*.olean')}
need = {Path(m).with_suffix('.olean').as_posix() for m in mods[:38]}
if have != need or any(not (root.parent/'module-logs'/f'{i:04}.log').is_file() for i in range(1,39)):
    raise SystemExit('initial build does not contain exactly the 38 expected objects and logs')
logs.mkdir(exist_ok=False)
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join((str(out), env.get('LEAN_PATH','')))
state('building', 38, version=version)
t0 = time.monotonic()
for i, name in enumerate(mods[38:], 39):
    while free_bytes() < 9 * 1024**3:
        state('waiting-for-memory', i-1, module=name)
        time.sleep(30)
    state('building', i-1, module=name)
    f = src / name
    dst = (out/name).with_suffix('.olean')
    dst.parent.mkdir(parents=True,exist_ok=True)
    with (logs/(str(i).zfill(4)+'.log')).open('wb') as log:
        cmd = ['lean','-j2','-s','131072','-M','7168','-DElab.async=false',
               '--root='+str(src),'-o',str(dst),str(f)]
        child = subprocess.Popen(cmd, env=env, cwd=src, stdout=log, stderr=subprocess.STDOUT)
        while child.poll() is None:
            if free_bytes() < 3 * 1024**3:
                child.kill()
                child.wait()
                state('memory-guard-stop', i-1, module=name)
                raise SystemExit('Stopped Lean to preserve system memory: '+name)
            time.sleep(1)
        res = child
    if res.returncode != 0 or not dst.is_file():
        state('failed', i-1, module=name, exit=res.returncode)
        raise SystemExit('Failed: '+name)
final = (logs/'1116.log').read_text(encoding='utf-8',errors='replace')
expected = "'AK3.FactorBridge.original_requires_reduced_cost_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]"
if expected not in final or 'sorryAx' in final:
    state('axiom-audit-failed', 1116)
    raise SystemExit('Final axiom output did not match')
state('passed',1116,version=version,elapsed=round(time.monotonic()-t0,1))
print('PASS_INDEPENDENT_SUB_BUDGET_ELEVEN',flush=True)
