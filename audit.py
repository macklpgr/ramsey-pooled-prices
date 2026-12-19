"""Elaborate a fresh audit file and reject any unexpected dependencies."""
from pathlib import Path
import os, re, subprocess, sys, tempfile
base = Path(__file__).resolve().parent
second = '--v2' in sys.argv[1:]
if second:
    sys.argv.remove('--v2')
conditional = sys.argv[1:] == ['--conditional']
if sys.argv[1:] and not conditional:
    sys.exit('Usage: python3 -B audit.py [--conditional]')
target = 'Pool.Close' if conditional else 'Pool.Final'
stdlib = {'propext','Quot.sound','Classical.choice'}
native = {f'Batch{i:04d}_ok._native.native_decide.ax_1_1' for i in range(0,1568,64)}
native.add('validOffers._native.native_decide.ax_1_1')
expected = {name:stdlib for name in ['Pool.Proof.of_certificate','Pool.Proof.decimal','Pool.root_bound','Pool.diagonal']}
expected['Pool.Proof.from_prices'] = stdlib | native
if not conditional:
    expected['Subthree.listed_price'] = stdlib
    expected['Pool.pooled_ramsey'] = stdlib | native
if second:
    target = target.replace('Pool.', 'PoolV2.')
    expected = {name.replace('Pool.', 'PoolV2.'):deps for name,deps in expected.items()}
    base = base / 'v2'
ns = 'PoolV2' if second else 'Pool'
code = f'import {target}\nset_option pp.universes false\n'
code += f'#print {ns}.Proof.Pay\n#print Subthree.Listed\n#print Overlaps.ramseyNumber\n'
code += ''.join(f'#check {name}\n#print axioms {name}\n' for name in expected)
env = os.environ.copy()
env['LEAN_PATH'] = str(Path('.lake/build/lib/lean').resolve()) + os.pathsep + env.get('LEAN_PATH','')
with tempfile.TemporaryDirectory() as d:
    q = Path(d)/'Inspect.lean'
    q.write_text(code)
    output = subprocess.run(['lean',q],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
report = output.stdout
print(report,flush=True)
if output.returncode:
    sys.exit(output.returncode)
found = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",report))
for name, allowed in expected.items():
    if name not in found:
        sys.exit('No axiom list printed for '+name)
    actual = {n.strip().removeprefix(ns+'.Proof.') for n in found[name].split(',')}
    if actual != allowed:
        sys.exit(f'Unexpected axiom list for {name}. Added {actual-allowed}, absent {allowed-actual}')
if 'sorryAx' in report:
    sys.exit('Detected sorryAx')
name = 'conditional' if conditional else 'final'
out = base/'output'/f'{name}-audit.txt'
out.parent.mkdir(exist_ok=True)
out.write_text(subprocess.check_output(['lean','--version'],text=True)+report)
print(f'Passed {name} audit including {len(native)} explicitly enumerated compiler checks.')
