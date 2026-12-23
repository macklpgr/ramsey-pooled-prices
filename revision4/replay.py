"""Run with lake env python3 -B /absolute/path/to/revision4/replay.py in RamseyLean.

Modules that did not change since version 3 are read from revision3. A module
present in revision4 replaces the one of the same name."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import hashlib, os, re, shutil, subprocess, sys, tempfile

base = Path(__file__).resolve().parent
repo = base.parent
src = Path.cwd().resolve()
sys.path.insert(0, str(repo))
from prepare import verify, PIN

if sys.argv[1:] not in ([], ["--built-deps"], ["--arithmetic"]):
    sys.exit("Use no arguments, --built-deps, or --arithmetic.")
if (
    not __debug__
    or subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() != PIN
):
    sys.exit("Enable assertions and check out Swarm Math " + PIN)
verify()
os.environ["R"] = str(src)
os.environ.setdefault("LEAN_NUM_THREADS", "1")
os.environ.setdefault("POOL_JOBS", "1")
(repo / "upstream").mkdir(exist_ok=True)
for line in (repo / "inputs.sha256").read_text().splitlines():
    digest, name = line.split()
    file = Path(name).name
    data = (
        src / "Subthree" / ("Table" if file.startswith("Rows") else "") / file
    ).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(file)
    (repo / name).write_bytes(data)


def run(*args, cwd=base):
    subprocess.run(args, cwd=cwd, check=True)


run(sys.executable, "-B", "check.py")
if sys.argv[1:] == ["--arithmetic"]:
    sys.exit()

folders = ("Fine", "Peak", "Pool", "Heat", "Window", "Move")
imports = re.compile(r"^import (\S+)", re.M)


def locate(name):
    for root in (base, repo / "revision3"):
        file = root / (name.replace(".", "/") + ".lean")
        if file.exists():
            return file
    raise FileNotFoundError(name)


graph, targets, todo = {}, set(), ["Move.Final"]
while todo:
    name = todo.pop()
    if name in graph:
        continue
    found = imports.findall(locate(name).read_text())
    graph[name] = {m for m in found if m.split(".")[0] in folders}
    targets |= {m for m in found if m.startswith("Subthree.")}
    todo += graph[name]
if len(graph) != 73:
    raise ValueError(f"expected 73 modules, found {len(graph)}")
# Build only pinned upstream dependencies in Swarm Math's tree.
if not sys.argv[1:]:
    run(sys.executable, "-B", repo / "compile.py", *sorted(targets), cwd=src)

with tempfile.TemporaryDirectory(prefix="ramsey-revision4-") as tmp:
    work = Path(tmp)
    for name in graph:
        file = work / (name.replace(".", "/") + ".lean")
        file.parent.mkdir(exist_ok=True)
        shutil.copyfile(locate(name), file)
    for name in ("Inspect.lean", "Reject.lean"):
        shutil.copyfile(base / name, work / name)
    os.environ["LEAN_PATH"] = os.pathsep.join(
        [tmp, str(src / ".lake/build/lib/lean"), os.environ.get("LEAN_PATH", "")]
    )

    def compile_module(name):
        file = Path(name.replace(".", "/") + ".lean")
        run("lean", "-o", file.with_suffix(".olean"), file, cwd=work)
        return name

    jobs = max(1, int(os.environ["POOL_JOBS"]))
    done, live, left = set(), {}, set(graph)
    with ThreadPoolExecutor(jobs) as pool:
        while left or live:
            for name in sorted(left):
                if len(live) < jobs and graph[name] <= done:
                    live[pool.submit(compile_module, name)] = name
                    left.discard(name)
            if not live:
                raise ValueError("import cycle")
            for job in wait(live, return_when=FIRST_COMPLETED)[0]:
                del live[job]
                done.add(job.result())
                print(f"{len(done)}/{len(graph)}", job.result(), flush=True)
    run("lean", "Reject.lean", cwd=work)
    print("Damaged certificates rejected", flush=True)
    run(sys.executable, "-B", base / "audit.py", cwd=work)
