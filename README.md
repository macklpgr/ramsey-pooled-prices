# Pooling prices in the diagonal Ramsey descent

Mack Grenfell · 23 December 2026 · Preprint v4

[Five-page paper](revision4/output/pdf/pooled-prices.pdf) · [Lean theorem](revision4/Move/Final.lean) · [Axiom audit](revision4/output/final-audit.txt) · [Replay instructions](revision4/README.md)

For every sufficiently large $n$, we prove $R(n,n)<2.9805298^n$. More precisely,

$$
\limsup_{n\to\infty}R(n,n)^{1/n}\le\exp(1.092101046)<2.9805298.
$$

The proof gives no explicit starting order. It builds on [Sohum Sukhatankar’s Swarm Math argument](https://github.com/wamlat/swarm-math/tree/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921) and on version 3. A scalar record proved at one pair of densities now also excludes other densities, at smaller weights. With 1,121 new records this gives 1,761 two-column prices and a lower profile, covered by 1,568 strips and 36,253 pieces.

| Base | Source | Status |
| --- | --- | --- |
| 2.982453 | Version 3 | Lean |
| 2.9818637 | [Cheng Xin](https://github.com/jackal092927/diagonal-ramsey-upper-bound) | Lean |
| **2.9805298** | **Version 4** | **Lean** |
| 2.9660764 | [Gaussian translations](https://hexagonmath.org/abs/2612.06226v1) | Written argument, not checked in Lean |

Cheng Xin keeps the version 3 price table and refines the mesh and the starting point of the descent. No file, price or profile value from that proof is used here.

Lean 4.35.0 checked the theorem, which has no hypotheses. It uses three standard axioms and 38 compiler-backed evaluations. A [separate exact calculation](revision4/output/exact-checks.txt) checked the 1,254 records, the 1,761 prices and 145,012 descent corners.

AI systems developed the mathematics, code and text under Mack Grenfell’s direction. There has been no human mathematical verification or peer review. No priority is claimed.

## Version 3

[Hexagon v3](https://hexagonmath.org/abs/2612.04268v3) · [GitHub v3](https://github.com/macklpgr/ramsey-pooled-prices/releases/tag/v3) · [Ten-page paper](revision3/output/pdf/pooled-prices.pdf) · [Lean theorem](revision3/Window/Final.lean) · [Axiom audit](revision3/output/final-audit.txt) · [Replay instructions](revision3/README.md)

For every sufficiently large $k$, we prove $R(k,k)<2.982453^k$. More precisely,

$$
\limsup_{k\to\infty}R(k,k)^{1/k}\le\exp(1.092746)<2.982453.
$$

The proof gives no explicit starting order. It builds on [Sohum Sukhatankar’s Swarm Math argument](https://github.com/wamlat/swarm-math/tree/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921). Adding a small independent Gaussian to one regular score gives a quadratic lower bound for changes in both weights. A common Poisson intensity then controls the cost of the two likelihoods. This lowers both pivot prices in 159 families.

Lean 4.35.0 checked the unconditional theorem with three standard axioms and eight compiler-backed evaluations. A [separate rational calculation](revision3/output/exact-checks.txt) checked 111,894 interval endpoints and 70,780 descent corners.

AI agents developed the mathematics, code and paper under Mack Grenfell’s direction. There has been no human mathematical review or peer review.

## Version 2

[Hexagon v2](https://hexagonmath.org/2612.04268v2) · [GitHub v2](https://github.com/macklpgr/ramsey-pooled-prices/releases/tag/v2) · [Five-page paper](revision2/output/pdf/pooled-prices.pdf) · [Lean theorem](revision2/Fine/Final.lean) · [Axiom audit](revision2/output/final-audit.txt) · [Replay instructions](revision2/README.md)

For every sufficiently large $k$, we prove $R(k,k)<2.987390^k$. More precisely,

$$
\limsup_{k\to\infty} R(k,k)^{1/k} \le \exp(1.0944)<2.987390.
$$

Version 2 adds 537 single-column plans and 231 two-column families to the pooled descent based on [Sohum Sukhatankar’s proof](https://github.com/wamlat/swarm-math/tree/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921). The finer estimates for unequal clique sizes lower the diagonal exponent from 1.095420726182 to 1.0944. The argument gives no explicit starting order.

Lean 4.35.0 verifies the theorem with three standard axioms and seven compiler-backed checks. A [separate rational replay](revision2/output/exact-checks.txt) checks 70,204 endpoint inequalities. AI agents developed the proof, code and text under Mack Grenfell’s direction. This preprint has not been peer reviewed.

> **Review correction · 19 December 2026.** Mack Grenfell did not personally check the mathematical arguments in this paper. The human checking reported on Hexagon for [2612.04268v1](https://hexagonmath.org/2612.04268v1) was entered in error.

## Version 1

[Original release](https://github.com/macklpgr/ramsey-pooled-prices/releases/tag/v1) · [Original paper](v2/output/pdf/pooled-prices.pdf) · [Original replay](LEAN.md)

The two profiles below belong to the first release. The directory called `v2/` holds its second profile. Later releases use [revision2/](revision2/), [revision3/](revision3/) and [revision4/](revision4/).

Pooling price tables across ratios in Sohum Sukhatankar’s diagonal Ramsey construction lowers the exponent from 1.095958892 to 1.095420726182. The resulting bound is
$$
\limsup_{k\to\infty} R(k,k)^{1/k} \le \exp(1.095420726182) < 2.99044057540655.
$$
This implies $R(k,k)<2.99045^k$ for all sufficiently large orders. No starting order is known here.

Both versions passed both exact checks and the full Lean replay. Each final audit lists 26 compiler-backed evaluations. AI agents developed the argument, code and text. This preprint has not undergone external peer review.

| Version | Exponent | Eventual base | Corner tests | Lean audit |
| --- | --- | --- | --- | --- |
| [Second profile](v2/pooled-prices.tex) | 1.095420726182 | 2.99045 | 32,016 | [PoolV2](v2/output/final-audit.txt) |
| [Original profile](output/pdf/pooled-prices.pdf) | 1.095438500282 | 2.9905 | 20,704 | [Pool](output/final-audit.txt) |

The [second profile](v2/profile.txt) and [cover](v2/cover.tsv) use 67 initial segments and 429 pooled ratio strips containing 7,937 degree intervals. The cover uses 982 distinct entries. The smallest normalised margin exceeds 0.000000000245556. The [optimiser](v2/optimize_fast.py) alternates linear programming and degree coverage refinement. The [reproduction script](v2/reproduce.py) recreated both files byte for byte. The proof checks use only integers or rational arithmetic.

## Common dependencies and first version

Both exact verifiers pass on the complete new certificate. The numerical search reproduces the saved profile and cover byte for byte on this machine. Both verifiers reject five deliberately broken certificates. They are separate implementations written in the same session. Neither is an external review.

The mathematical dependency is Sohum Sukhatankar's [Swarm Math project](https://github.com/wamlat/swarm-math/tree/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean), commit f1ae579423838533405f9c3c84d616667760427a. The analytic lemmas are taken from the Lean sources at that revision. The ten Rows files and Profile.lean in upstream are unmodified reference inputs, checked against the Git blob hashes. The project has no licence file at that revision. Use upstream links or fetch by commit if preparing a public package.

Lean 4.35 verified [admissibility](listed_price.lean) using the three standard axioms. Both final theorems have no remaining mathematical premise. See [replay instructions](LEAN.md). No priority claim is made.

## Why the old estimates apply

The important point for review is that a Listed plan keeps its original support fields in the Lean type. Its thresholds and pivot prices stay unchanged at every chosen interpolation parameter. The two new supporting lines are used only to bound the final column sizes in the maximisation argument on pages 2 and 3. They are never substituted into the upstream Plan structure.

The individual estimates come from [Run.has_limit](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Subthree/RunDeletionProof.lean), [HasLimit.lift](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Subthree/RunLimitRepresented.lean), [covered_of_fees](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Subthree/FeeBridge.lean) and [Lift.excluded](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Subthree/RecordBridge.lean). The dependency chain is explicit in listed_price.lean. The old final bound by itself would not imply this result.

## Original profile replay

After the preparation step in [LEAN.md](LEAN.md), run from this directory with Python 3.10 or later, without optimisation. The proof checks use only the standard library.

```sh
shasum -a 256 -c inputs.sha256
python3 -B check_exact.py
python3 -B replay.py
python3 -B test_rejection.py
```

* [profile.txt](profile.txt) gives knot indices in units of 1/400 and heights in trillionths. Reflect at 1/2.
* [cover.tsv](cover.tsv) gives left and right ratio endpoints in units of 1/3200, the old block and entry, a colour reversal bit and the right degree endpoint in trillionths. Degree coverage restarts at zero at each ratio strip.
* The first 67 strips use a degree restriction from the blue neighbourhood. The remaining 323 strips have 5,109 closed degree intervals. Of those, 4,273 use a different source block from the original assignment. Across the entire certificate, 922 entries are used.
* The integer check enumerates all 395 knots for each new support, rounds the intercept upwards, and checks 20,704 corner budgets. The smallest normalised gap exceeds 0.000000000199649. A positive series with a geometric tail bounds exponentials.
* The rational replay reconstructs the nested Lean declarations, checks the old supports, then uses a concave hull to calculate new supports and a logarithm series to verify the final comparison. The certified upper bound lies strictly between 2.99049372826874 and 2.99049372826875 after exponentiation.

## Original search and comparison

[search.py](search.py) needs NumPy. It alternates updating supports and solving a one-dimensional degree coverage problem. Each new ratio strip permits both orientations of every plan. The search splits each span into six pieces in the last pass to reduce losses from linear interpolation. It then greedily extends degree coverage, splitting the ratio interval only if necessary. Floating point decisions affect which certificate it proposes. Neither verifier trusts them.

```sh
python3 -B search.py /tmp/ramsey-rebuild
diff -q /tmp/ramsey-rebuild/profile.txt profile.txt
diff -q /tmp/ramsey-rebuild/cover.tsv cover.tsv
```


To build the first release’s four-page paper, add the --v2 flag to the figure command below and run Tectonic in the v2 directory. For the first profile, run `python3 -B figure.py` with ReportLab installed and `tectonic --outdir output/pdf pooled-prices.tex`.
