"""Run from revision3 with the built proof on LEAN_PATH."""

import re
import subprocess
from pathlib import Path

std = {"propext", "Quot.sound", "Classical.choice"}


def native(*names):
    return {name + "._native.native_decide.ax_1_1" for name in names}


grid = native(
    *(
        "Heat.Proof." + name
        for name in ("ordered", "bracketed", "validOffers", "passed")
    )
)
solo = native("FineSolo.validated")
tariff = native("Peak.Proof.allCovered")
window = native("Heat.Schedule.verified")
expected = {
    name: std
    for name in (
        "Subthree.listed_price",
        "Heat.root_bound",
        "Heat.Proof.decimal",
        "Heat.Normal.large_rate",
        "Heat.Normal.paired_rate",
        "Heat.Window.small",
        "Heat.Schedule.Budget.sound",
        "Heat.Schedule.checkTest_ok",
    )
}
expected.update(
    {
        "Heat.Proof.from_prices": std | grid,
        "Heat.Proof.certified": std | solo,
        "Heat.Schedule.close": std | tariff,
        "Heat.Schedule.unconditional": std | tariff | window,
        "Heat.Schedule.diagonal": std
        | grid
        | solo
        | tariff
        | window
        | native("Heat.Scalar.checked"),
    }
)
version = subprocess.check_output(["lean", "--version"], text=True)
if "version 4.35.0," not in version:
    raise ValueError(version)
report = subprocess.check_output(["lean", "Inspect.lean"], text=True)
found = {
    name: set(re.split(r",\s*", names))
    for name, names in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report
    )
}
if found != expected or "sorry" in report:
    raise ValueError(report)
print(version + report, end="")
