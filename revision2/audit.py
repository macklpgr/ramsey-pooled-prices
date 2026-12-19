"""Run from revision2 with the built proof on LEAN_PATH."""

import re
import subprocess
from pathlib import Path

std = {"propext", "Quot.sound", "Classical.choice"}


def native(*names):
    return {name + "._native.native_decide.ax_1_1" for name in names}


prices = native("FineSolo.validated", "Peak.Proof.allCovered", "Fine.Proof.newCheck")
book = native(
    *(
        "Fine.Proof." + name
        for name in ("ordered", "bracketed", "validOffers", "passed")
    )
)
expected = {
    "Subthree.listed_price": std,
    "Fine.Proof.certified": std | prices,
    "Fine.root_bound": std,
    "Fine.Proof.decimal": std,
    "Fine.Proof.from_prices": std | book,
    "Fine.ramsey_2987390": std | book | prices,
}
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
