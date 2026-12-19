"""Negative controls on isolated copies of the certificate."""

import sys
import subprocess
import tempfile
import shutil
from pathlib import Path

base = Path(__file__).resolve().parent
flag = sys.argv[1:]
assert flag in ([], ["--v2"])
data = base / "v2" if flag else base
tables = (data / "cover.tsv").read_text()
profile = (data / "profile.txt").read_text()
changes = [
    (
        "remove a degree interval",
        tables.replace(tables.splitlines(True)[2], "", 1),
        profile,
    ),
    (
        "wrong colour order",
        tables.replace("73\t1\t1\t719000010000", "73\t1\t0\t719000010000", 1),
        profile,
    ),
    ("omit a ratio strip", "".join(tables.splitlines(True)[6:]), profile),
    (
        "lower an interior knot",
        tables,
        profile.replace(
            "72 " + profile.split("\n72 ")[1].splitlines()[0], "72 400000000000", 1
        ),
    ),
    (
        "overspend at the diagonal",
        tables,
        profile.replace(profile.splitlines()[-1], "200 547000000000"),
    ),
]
with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    for file in ["check_exact.py", "replay.py", "inputs.sha256"]:
        shutil.copy(base / file, out / file)
    (out / "upstream").symlink_to(base / "upstream", target_is_directory=True)
    target = out / "v2" if flag else out
    target.mkdir(exist_ok=True)
    for name, c, f in changes:
        if (c, f) == (tables, profile):
            raise RuntimeError("mutation failed")
        (target / "profile.txt").write_text(f)
        (target / "cover.tsv").write_text(c)
        for script in ["check_exact.py", "replay.py"]:
            p = subprocess.run(
                [sys.executable, "-B", script, *flag], cwd=out, capture_output=True, text=True
            )
            if p.returncode != 1 or "AssertionError" not in p.stderr:
                raise RuntimeError((name, script, p.stdout, p.stderr))
        print("Both rejected:", name, flush=True)
