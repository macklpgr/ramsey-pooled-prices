# Replaying version 2

[Paper](output/pdf/pooled-prices.pdf) · [Theorem](Fine/Final.lean) · [Lean audit](output/final-audit.txt) · [Arithmetic](output/exact-checks.txt)

The theorem `Fine.ramsey_2987390` proves the root bound and the strict eventual inequality in the paper. It has no price hypothesis. [Inspect.lean](Inspect.lean) prints the definition of the Ramsey number and the forcing predicate and type-checks the statement again.

## Run the proof

Use Python 3.10 or newer with assertions enabled, Git, and Lean via elan. From the root of this release, choose a fresh checkout for the dependency. Keep its toolchain and manifest. The cache download needs disk space. A complete build includes several thousand modules.

```sh
set -eu
P="$PWD"
git clone https://github.com/wamlat/swarm-math.git ../swarm-math-ramsey-v2
cd ../swarm-math-ramsey-v2
git checkout --detach f1ae579423838533405f9c3c84d616667760427a
cd diagonal-ramsey-2.9921/RamseyLean
python3 -B "$P/revision2/replay.py" --arithmetic
lake exe cache get
lake env lean --version
POOL_JOBS=1 LEAN_NUM_THREADS=1 lake env python3 -Bu "$P/revision2/replay.py"
```

The arithmetic command needs only Python and Git. The full command repeats it, checks the pinned upstream source blobs, builds any missing or stale upstream dependencies, compiles all revision modules in a fresh temporary directory and runs [audit.py](audit.py). It accepts exactly three standard Lean axioms and seven named compiler-backed evaluations in the final theorem. These evaluations rely on Lean's compiler. The release replay used previously built dependencies at the pinned revision. Use a clean checkout to rebuild them.

## What to inspect

* [Pool/ListedPrice.lean](Pool/ListedPrice.lean) uses Sohum Sukhatankar’s analytic argument for the original plans. [Fine/Solo.lean](Fine/Solo.lean) and [Peak/Tariff.lean](Peak/Tariff.lean) transfer known cost estimates. [Fine/Witness.lean](Fine/Witness.lean) checks the joint certificates. [Fine/Pay.lean](Fine/Pay.lean) handles all three kinds of plan.
* [Fine/Cert.lean](Fine/Cert.lean) defines the integer tests. [Fine/Sound.lean](Fine/Sound.lean) and [Fine/Fill.lean](Fine/Fill.lean) prove the support and interpolation steps. [Fine/Book.lean](Fine/Book.lean) encodes the cover. [Fine/Close.lean](Fine/Close.lean) applies it. The graph argument culminates in [Fine/Diagonal.lean](Fine/Diagonal.lean).
* [check.py](check.py) reconstructs the descent from the text, TSV and JSON files. [single.py](single.py) and [joint.py](joint.py) check the price data with rational bounds. Diagnostic margins are printed as floats after exact comparisons. This numerical replay assumes the upstream analytic lemmas. Lean checks the theorem using its own embedded certificate.

To rebuild the paper from this directory, run `python3 figure.py` with ReportLab installed, then `tectonic --outdir output/pdf pooled-prices.tex`. The figure compares the fine heights with the previous release’s second profile.
