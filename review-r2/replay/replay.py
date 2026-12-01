#!/usr/bin/env python3
from pathlib import Path
import os
import subprocess

root = Path(__file__).resolve().parent
src = root / 'src'
out = root / 'replay-build'
if out.exists():
    raise SystemExit('replay-build already exists; use a fresh extraction.')
out.mkdir()
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join((str(out), env.get('LEAN_PATH', '')))
mods = (root / 'LOCAL_MODULES.txt').read_text().splitlines()
for i, rel in enumerate(mods, 1):
    f = src / rel
    obj = (out / rel).with_suffix('.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    print(f'[{i}/{len(mods)}] {rel}', flush=True)
    cmd = ['prlimit', '--as=8589934592:8589934592', '--', 'lean', '-j1', '-s', '32768',
           '-DElab.async=false', f'--root={src}', '-o', str(obj), str(f)]
    subprocess.run(cmd, env=env, cwd=src, check=True)
print('PASS_ORIGINAL_FREE_EQUATION_BUDGET_ELEVEN_FROM_SOURCES')
