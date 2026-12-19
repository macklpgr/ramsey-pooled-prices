# Replaying version 3

[Paper](output/pdf/pooled-prices.pdf) · [Final theorem](Window/Final.lean) · [Lean audit](output/final-audit.txt) · [Rational checks](output/exact-checks.txt)

`Heat.Schedule.diagonal` gives the root bound and the strict eventual inequality with no hypotheses. [Inspect.lean](Inspect.lean) prints the graph definition and checks the claim against a fresh type. The proof uses Sohum Sukhatankar’s [Swarm Math development](https://github.com/wamlat/swarm-math/tree/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921), including its graph extraction, tariff estimates, Fourier rows and finite-window comparisons. The uniform induction in [Heat](Heat) adapts the upstream Overlaps argument.

## Replay

Use Git, Python 3.10 or later with assertions enabled and Lean via elan. Start at the repository root. A fresh upstream build involves several thousand modules and needs space for the mathlib cache.

```sh
set -eu
P="$PWD"
shasum -a 256 -c SHA256SUMS
git clone https://github.com/wamlat/swarm-math.git ../swarm-math-ramsey-v3
cd ../swarm-math-ramsey-v3
git checkout --detach f1ae579423838533405f9c3c84d616667760427a
cd diagonal-ramsey-2.9921/RamseyLean
python3 -B "$P/revision3/replay.py" --arithmetic
lake exe cache get
lake env lean --version
POOL_JOBS=1 LEAN_NUM_THREADS=1 lake env python3 -Bu "$P/revision3/replay.py"
```

The arithmetic command needs only Python and Git. The full command repeats it, builds missing or stale upstream dependencies, then compiles all 46 modules for this revision in a new temporary directory. [Reject.lean](Reject.lean) checks eight damaged records. [audit.py](audit.py) compares the dependencies of 13 declarations with fixed sets. For the release run we verified 4,766 upstream source blobs at the pinned commit and used `--built-deps` to reuse the compiled upstream dependencies. The default command above builds them in the new checkout.

## What Lean checks

* [Heat/Reduction.lean](Heat/Reduction.lean) extracts a scalar obstruction from a failed plan. [Heat/Inputs.lean](Heat/Inputs.lean) checks the caps for 159 families. Its intermediate theorem takes the obstruction list as a hypothesis.
* [Window/Regular.lean](Window/Regular.lean) adds independent Gaussian noise to the wider spectrum. [Test](Window/Test.lean) and [Split](Window/Split.lean) prove the quadratic lower bound. [Combine](Window/Combine.lean) handles both orders and the boosted weight.
* [Window/Pairing.lean](Window/Pairing.lean) and [Mixture](Window/Mixture.lean) compute the likelihood moments. [Remove](Window/Remove.lean) controls the outside error. [Arms](Window/Arms.lean) chooses compatible mixture fractions. [Grid](Window/Grid.lean) proves that the interval endpoint checks suffice.
* [Window/Closure.lean](Window/Closure.lean) checks six variance bands in both orders for every family. [Window/Final.lean](Window/Final.lean) supplies the entire obstruction list to the descent theorem.

The final audit permits `propext`, `Classical.choice`, `Quot.sound` and eight named evaluations by Lean’s compiler. Four verify the profile, ordering, offers and corner inequalities. The others check the single-column witnesses, tariff, density caps and joint records. These evaluations trust the compiler. Neither Python nor a numerical optimiser supplies a premise to the theorem.

## Reading the data

[windows.py](windows.py) reads the embedded Lean records and checks 55,947 intervals using rational Taylor enclosures. [check.py](check.py) reconstructs the profile and checks 70,780 corner inequalities. These calculations use the upstream analytical results and print diagnostic margins as decimals. The table in [prices.json](prices.json) includes the original bids before applying [reductions.tsv](reductions.tsv). The first field of a reduction is a zero-based index. Each selected row has twelve tests in band order, red first and then blue. Each test carries zero, one or two budgets. A schedule integer encodes an upper endpoint in thousandths times 1,000 plus a fraction in hundredths.

For the paper, run `python3 -B figure.py` with ReportLab installed, then `tectonic --outdir output/pdf pooled-prices.tex` in this directory. The figure compares the current profile with version 2.
