"""Run with lake env python3 -B /absolute/path/to/revision2/replay.py in RamseyLean."""

from pathlib import Path
import hashlib, os, subprocess, sys, tempfile

base = Path(__file__).resolve().parent
repo = base.parent
src = Path.cwd().resolve()
sys.path.insert(0, str(repo))
from prepare import verify, PIN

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
if sys.argv[1:]:
    sys.exit("Use no options for Lean or --arithmetic for just the rational checks.")
# Build only pinned upstream dependencies in Swarm Math's tree.
targets = sorted(
    {
        line.split()[1]
        for folder in ("Fine", "Peak", "Pool")
        for file in (base / folder).glob("*.lean")
        for line in file.read_text().splitlines()
        if line.startswith("import Subthree.")
    }
)
run(sys.executable, "-B", repo / "compile.py", *targets, cwd=src)
with tempfile.TemporaryDirectory(prefix="ramsey-revision2-") as tmp:
    dest = Path(tmp)
    os.environ["LEAN_PATH"] = os.pathsep.join(
        [tmp, str(src / ".lake/build/lib/lean"), os.environ.get("LEAN_PATH", "")]
    )
    built = set()

    def compile_module(name):
        if name in built:
            return
        file = Path(name.replace(".", "/") + ".lean")
        for line in (base / file).read_text().splitlines():
            if line.startswith(("import Fine.", "import Peak.", "import Pool.")):
                compile_module(line.split()[1])
        obj = dest / file.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print("Checking", name, flush=True)
        run("lean", "-o", obj, file)
        built.add(name)

    compile_module("Fine.Final")
    run(sys.executable, "-B", "audit.py")
