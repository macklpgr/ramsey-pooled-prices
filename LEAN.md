# Replaying version 1

For the base 2.982453 see [version 3](revision3/README.md). For the earlier base 2.987390 see [version 2](revision2/README.md).

The original conditional result is [Pool.Proof.from_prices](lean/Close.lean). Its [audit](output/conditional-audit.txt) prints the full proposition and its single mathematical input

```lean
∀ {s : Subthree.Setting} (Q : Subthree.Plan s), Subthree.Listed Q → Q.Admissible
```

This gives the limsup bound with exponent 1.095438500282, the strict comparison with 2.99049372826875 and the eventual bound with base 2.9905. It does not supply a starting order. The Ramsey number is the least forcing number defined in the pinned Overlaps.Ramsey module.

[listed_price.lean](listed_price.lean) proves this input using Sukhatankar's original plans. [Pool.pooled_ramsey](lean/Final.lean) applies the conditional theorem to that proof and has no hypotheses in its statement. The [first audit](output/final-audit.txt) and [second audit](v2/output/final-audit.txt) passed. Both final statements have no remaining hypotheses.

The stronger version is `PoolV2.Proof.from_prices`. Its [audit](v2/output/conditional-audit.txt) gives exactly the same mathematical input and the same axiom policy, with exponent 1.095420726182, strict decimal upper bound 2.99044057540655 and eventual base 2.99045. Its separate [generator](v2/generate.py) checks the input digests and applies the new constants to the same graph and verification routines. It also inserts a [sharper log 100 estimate](v2/entropy.lean.inc) for the first entropy segment.

## Inputs

Use Python 3.10 or newer with assertions enabled. Obtain a separate, clean checkout of [wamlat/swarm-math](https://github.com/wamlat/swarm-math/tree/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean) at commit `f1ae579423838533405f9c3c84d616667760427a`. Work in its `diagonal-ramsey-2.9921/RamseyLean` directory. Use the pinned Lean and mathlib 4.35.0 toolchain and the existing Lake manifest. Upstream sources and compiled objects are excluded from this repository.

Run the following from this note's directory, setting `R` to your checkout. A new checkout avoids reuse of previously compiled objects. The cache command needs network access and disk space. The final build includes several thousand Lean files. Reduce `POOL_JOBS` to 1 if memory is tight.

```sh
set -e
P="$PWD"
R="/path/to/swarm-math/diagonal-ramsey-2.9921/RamseyLean"
cd "$R"
test "$(git rev-parse HEAD)" = f1ae579423838533405f9c3c84d616667760427a
python3 -B "$P/prepare.py"
python3 -B "$P/v2/generate.py"
cd "$P"
shasum -a 256 -c inputs.sha256
python3 -B check_exact.py
python3 -B replay.py
python3 -B test_rejection.py
python3 -B check_exact.py --v2
python3 -B replay.py --v2
python3 -B test_rejection.py --v2
cd "$R"
lake env lean --version
lake exe cache get
export POOL_JOBS=2 LEAN_NUM_THREADS=2
lake env python3 -Bu "$P/compile.py" Pool.Close
lake env python3 -B "$P/audit.py" --conditional
lake env python3 -Bu "$P/compile.py" PoolV2.Close
lake env python3 -B "$P/audit.py" --v2 --conditional
lake env python3 -Bu "$P/compile.py" Pool.Final
lake env python3 -B "$P/audit.py"
lake env python3 -Bu "$P/compile.py" PoolV2.Final
lake env python3 -B "$P/audit.py" --v2
```

The project does not need a new Lake target. The compiler driver puts its objects under `.lake/build/lib/lean` and sends diagnostics to `.local-logs/<module>`. Run the same commands to resume an interrupted build. If an interruption leaves a partial object, remove only that failed module's object before resuming. The local partial checkout mode is for downloading and testing. A clean full run omits `--partial`.

The first script compares every upstream Lean file and the project metadata to that Git tree, then materialises eleven local reference inputs and writes a separate `Pool/` directory. It leaves tracked upstream files unchanged. [graph.py](graph.py) generates the graph argument from the pinned sources. [data.py](data.py) transforms the saved profile and cover into explicit Lean lists. Neither the numerical optimiser nor its Python output supplies a proof.

## What Lean checks

1. [Cert](lean/Cert.lean) defines integer tests. [Sound](lean/Sound.lean) identifies each entry in the original table and derives real endpoint inequalities from those tests. The original plan keeps both original support coefficients.
2. [Fill](lean/Fill.lean) interpolates inside one listed family. It also interpolates two auxiliary supports and proves coverage up to degree one, allowing a reversal of both colours at the target.
3. [Close](lean/Close.lean) verifies the slope cutoffs, covers every ratio index from 32 through 1599 and applies the graph theorem. The Lean mesh subdivides each 1/400 segment into eight equal pieces without changing the polygon. A finite series gives the strict decimal upper bound.
4. The generated Book checks the list order with `decide +kernel`. Its 25 batches and one validation of the original offers use `native_decide`. These 26 Boolean evaluations add trust in the compiler. They are enumerated in [audit.py](audit.py). The general implication from valid inputs, the graph theorem and the decimal comparison use only `propext`, `Classical.choice` and `Quot.sound`.
5. In full mode the audit requires only those three standard axioms for `Subthree.listed_price` and permits exactly the same 26 additional evaluations in `Pool.pooled_ramsey`. It rejects missing declarations, unexpected axioms and `sorryAx`. Review the printed theorem types as well as the axiom names. The final report is written to `output/final-audit.txt` only on success.

For the second version the final report goes to `v2/output/final-audit.txt`. The two final statements use the same unchanged `Subthree.listed_price` proof. The second source tree and its objects are separate from the first.

## Optional numerical reproduction

From the directory containing this note, after preparing the reference inputs, run `python3 -B v2/reproduce.py`. The tested environment used Python 3.10.9, NumPy 1.26.4 and SciPy 1.10.0. Search outputs can depend on the numerical libraries. The replay scripts check the saved files directly. The paper can be built with `cd v2 && tectonic --outdir output/pdf pooled-prices.tex`. The figure is included. To regenerate it from the parent directory use `python3 -B figure.py --v2` with ReportLab installed.

## Reading the mathematical dependency

The upstream implication uses failure of admissibility to construct a run. Its limit supplies a represented lift and the cost predicate. The original listed interpolation, calibration, scaling and fee theorems imply coverage. The Fourier certificate excludes the lift. This is where an independent reviewer should check the argument on page 2. The old numerical Ramsey bound alone would not justify the new one.
