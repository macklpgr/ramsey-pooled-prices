# Replaying version 4

[Paper](output/pdf/pooled-prices.pdf) · [Final theorem](Move/Final.lean) · [Lean audit](output/final-audit.txt) · [Exact checks](output/exact-checks.txt)

`Move.diagonal` proves limsup R(n,n)^(1/n) ≤ exp(1.092101046) < 2.9805298, and R(n,n) < 2.9805298^n for all large n. It has no hypotheses. [Inspect.lean](Inspect.lean) prints the graph definition and checks the claim against a fresh type. The proof uses Sohum Sukhatankar’s [Swarm Math development](https://github.com/wamlat/swarm-math/tree/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921).

## Replay

Use Git, Python 3.10 or later with assertions enabled and Lean via elan. Start at the repository root. The upstream sources take about 1 GB. A fresh upstream build involves several thousand modules and needs further space for the mathlib cache.

```sh
set -eu
P="$PWD"
shasum -a 256 -c SHA256SUMS
git init -q ../swarm-math-ramsey-v4
cd ../swarm-math-ramsey-v4
git remote add origin https://github.com/wamlat/swarm-math.git
git sparse-checkout set diagonal-ramsey-2.9921
git fetch -q --depth 1 --filter=blob:none origin f1ae579423838533405f9c3c84d616667760427a
git checkout -q --detach FETCH_HEAD
cd diagonal-ramsey-2.9921/RamseyLean
python3 -B "$P/revision4/replay.py" --arithmetic
lake exe cache get
lake env lean --version
POOL_JOBS=1 LEAN_NUM_THREADS=1 lake env python3 -Bu "$P/revision4/replay.py"
```

The arithmetic command needs only Python and Git and takes under a minute after the download. The full command repeats it, builds missing or stale upstream dependencies, then compiles the 73 modules of this proof in a new temporary directory. `POOL_JOBS` sets the number of parallel compiles. With the upstream modules already built, add `--built-deps` to skip that step.

Of the 73 modules, 39 are in this directory. The other 34 are unchanged since version 3 and are read from [revision3](../revision3). A module here replaces the one of the same name there.

After the build, [Reject.lean](Reject.lean) checks that damaged records, prices and strips fail. [audit.py](audit.py) compares the axioms of 15 declarations with fixed sets.

For the release, Lean compiled the 73 modules from source on 23 December 2026 against compiled upstream modules. All 4,766 upstream source files matched the pinned commit. The upstream modules were not compiled again for this version.

## What Lean trusts

The audit permits `propext`, `Classical.choice`, `Quot.sound` and 38 named evaluations by Lean’s compiler (`native_decide`):

| Evaluations | Number | What they check |
| --- | --- | --- |
| `Move.checked0` to `checked7` | 8 | the 1,254 records |
| `Move.fits`, `Move.priced` | 2 | the 1,761 prices and the records that pay for them |
| `Heat.Proof.passed0` to `passed11` | 12 | the 1,568 strips |
| `Heat.Proof.order0` to `order11` | 12 | that the strips are listed in order with none missing |
| `Heat.Proof.validOffers`, `bracketed` | 2 | the listed offers and the polygon above the profile |
| `FineSolo.validated` | 1 | the 537 single-column plans |
| `Peak.Proof.allCovered` | 1 | the tariff |

`Move.Excluded.carry`, `Move.cost_shrink` and `Move.J_shrink` use only the three standard axioms.

## Reading the files

* [Move/Thin.lean](Move/Thin.lean) and [Move/Fee.lean](Move/Fee.lean) bound the change of the two costs when a density falls. [Move/Site.lean](Move/Site.lean) carries an exclusion to other sites. [Move/Close.lean](Move/Close.lean) applies it to the list of prices.
* [Window/Price.lean](Window/Price.lean) and [Window/Closure.lean](Window/Closure.lean) are the version 3 files, restated for costs that are only bounded above.
* A line of `Move/Records*.lean` gives two densities, the design weights, two caps and a gain in millionths, then the twelve tests in the format of version 3. A line of [Move/Entries.lean](Move/Entries.lean) gives a record number, the plan and the logarithms that price it.
* A line of `Heat/Book*.lean` gives a mesh index, the first degree and a logarithm. Each piece then has an offer number, an orientation bit and its last degree in trillionths. The offers are the 1,227 upstream ones, the 537 single-column plans and the 1,761 prices, in that order.

## Exact arithmetic

[check.py](check.py) reads these Lean files and repeats every finite check with integers and fractions. [records.py](records.py) handles the records. They share the exponential bounds and tariff reader of [revision3/joint.py](../revision3/joint.py), and take the analytic theorems as given. The search that found the data used floating point and is not included. The proof does not depend on it.

For the paper, run `python3 -B figure.py` with ReportLab installed, then pdfLaTeX on `pooled-prices.tex` in this directory.
