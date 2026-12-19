"""Rebuild Lean modules in dependency order using the current Lean environment.

Run from the pinned RamseyLean directory after generating Pool. Pass --partial
to precompile available upstream dependencies during a resumable checkout.
For a release audit, start in an empty build directory and run without --partial.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import os, re, subprocess, sys

out = Path('.lake/build/lib/lean').resolve()
logs = Path('.local-logs')
logs.mkdir(exist_ok=True)
if os.name == 'posix':
    import fcntl
    # The second graph uses only frozen table modules during the upstream build.
    second_only = sys.argv[1:] in (['PoolV2.Close'],['PoolV2.Profile'])
    lock = (logs/('pool-v2.lock' if second_only else 'pool-build.lock')).open('a')
    if sys.argv[1:] == ['--partial']:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print('A build is active. Skipping the optional precompile pass.')
            sys.exit(0)
    else:
        fcntl.flock(lock, fcntl.LOCK_EX)
out.mkdir(parents=True, exist_ok=True)
os.environ['LEAN_PATH'] = str(out) + os.pathsep + os.environ.get('LEAN_PATH','')
os.environ.setdefault('LEAN_NUM_THREADS','2')
workers = max(1,int(os.environ.get('POOL_JOBS','3')))
pattern = re.compile(r'^(?:(?:public|private|meta|all) )*import ((?:Subthree|Overlaps|Reduction|Pool|PoolV2)\b[.\w]*)',re.M)
partial = sys.argv[1:] == ['--partial']
paths = {}
graph = {}
# Import chains exceed Python's recursion limit in the upstream analytic proof.
if partial:
    todo = ['.'.join(p.with_suffix('').parts) for folder in ('Subthree','Overlaps')
            for p in sorted(Path(folder).rglob('*.lean'))]
else:
    todo = sys.argv[1:] or ['Pool.Final']
while todo:
    m = todo.pop()
    if m in graph:
        continue
    p = Path(m.replace('.','/')+'.lean')
    if not p.exists():
        if not partial:
            raise FileNotFoundError(p)
        graph[m] = set()
        continue
    paths[m] = p
    graph[m] = set(pattern.findall(p.read_text()))
    todo.extend(graph[m])

def dest(m):
    return out / paths[m].with_suffix('.olean')
unavailable = set()
pending = set()
for m in TopologicalSorter(graph).static_order():
    if m not in paths or graph[m] & unavailable:
        unavailable.add(m)
        continue
    if graph[m] & pending or not dest(m).exists() or dest(m).stat().st_mtime_ns < max(
            [paths[m].stat().st_mtime_ns] + [dest(x).stat().st_mtime_ns for x in graph[m]]):
        pending.add(m)
print(len(pending),'to build,',len(graph)-len(unavailable),'available,',len(unavailable),'unavailable', flush=True)
if os.name == 'posix' and second_only and any(not m.startswith('PoolV2.') for m in pending):
    sys.exit('Build the common table dependencies using Pool.Close before the second graph.')
def compile_one(m):
    obj = dest(m)
    obj.parent.mkdir(parents=True,exist_ok=True)
    with (logs/m).open('w') as f:
        status = subprocess.call(['lean','-o',obj,paths[m]],stdout=f,stderr=f)
    if status:
        obj.unlink(missing_ok=True)
    return status
failed = set()
running = {}
with ThreadPoolExecutor(workers) as pool:
    while pending:
        ready = sorted(m for m in pending if not (graph[m] & pending) and m not in failed and m not in running.values())
        for m in ready[:workers-len(running)]:
            running[pool.submit(compile_one,m)] = m
        if not running:
            print('blocked',len(pending),'failed',len(failed),flush=True)
            sys.exit(1)
        for job in wait(running,return_when=FIRST_COMPLETED)[0]:
            m = running.pop(job)
            if job.result():
                failed.add(m)
                print('FAILED',m,(logs/m).read_text()[:320],flush=True)
            else:
                pending.remove(m)
                print('ok',m,len(pending),flush=True)
