"""Compare the axioms of 15 declarations with fixed sets. Called by replay.py."""

import re
import subprocess
import sys

std = {"propext", "Quot.sound", "Classical.choice"}


def native(*names):
    return {name + "._native.native_decide.ax_1_1" for name in names}


records = native(*(f"Move.checked{k}" for k in range(8)))
prices = native("Move.fits", "Move.priced")
profile = native(
    "Heat.Proof.bracketed",
    "Heat.Proof.validOffers",
    *(f"Heat.Proof.{name}{k}" for name in ("order", "passed") for k in range(12)),
)
solo = native("FineSolo.validated")
tariff = native("Peak.Proof.allCovered")
expected = {
    name: std
    for name in (
        "Subthree.listed_price",
        "Move.cost_shrink",
        "Move.J_shrink",
        "Move.Excluded.carry",
        "Move.carries_ok",
        "Heat.Scalar.upgrade",
        "Heat.Schedule.checkTest_ok",
        "Heat.root_bound",
        "Heat.Proof.decimal",
    )
}
expected |= {
    "Heat.Proof.certified": std | solo,
    "Heat.Proof.from_prices": std | profile,
    "Move.Base.sound": std | tariff,
    "Move.checked": std | records,
    "Move.settled": std | tariff,
    "Move.diagonal": std | solo | tariff | profile | records | prices,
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
    sys.exit("Unexpected axioms\n" + report)
print(version + report, end="")
print(
    len(found), "declarations match.",
    len(expected["Move.diagonal"] - std), "compiled evaluations in Move.diagonal",
)
