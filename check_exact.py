"""Verify the new deterministic descent using the listed prices of Sukhatankar.
No imported search code. This does not rebuild upstream Lean or prove the analytic inputs.
"""

from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import re
import sys

D = Path(__file__).resolve().parent
S = 10**12
N = 3200
if not __debug__:
    raise RuntimeError("Use Python without -O")


def source():
    rows = {}
    hashes = {
        file: h
        for h, file in (
            r.split() for r in (D / "inputs.sha256").read_text().splitlines()
        )
    }
    for i in range(4, 200, 20):
        name = f"upstream/Rows{i:03d}.lean"
        data = (D / name).read_bytes()
        assert sha256(data).hexdigest() == hashes[name]
        for line in data.decode().splitlines():
            if not line.startswith("def block"):
                continue
            label, rest = line.split(":=")
            j, *v = map(int, re.findall(r"\d+", rest))
            assert label.strip() == f"def block{j} : Block" and j not in rows
            rows[j] = [v[:9]]
            if ".high" in rest:
                assert j >= 72 and (len(v) - 18) % 15 == 0
                rows[j].append(v[9:18])
                rows[j].extend(v[k : k + 15] for k in range(18, len(v), 15))
            else:
                assert ".low" in rest and j < 72 and len(v) == 10
    assert sorted(rows) == list(range(4, 200))
    assert sum(map(len, rows.values())) == 1227
    return rows


def exp_bounds(x):
    # Sum through degree 40. From term 41 onward each ratio is <= x/42.
    assert 0 < x < 6
    y = a = Q(1)
    for j in range(1, 41):
        a = a * x / j
        y += a
    return y, y + a * x / 41 / (1 - x / 42)


def verify(v2=False):
    data = D / "v2" if v2 else D
    rows = source()
    F = dict(
        tuple(map(int, r.split())) for r in (data / "profile.txt").read_text().splitlines()
    )
    assert sorted(F) == [0, *range(4, 201)] and min(F.values()) > 0
    F.update({400 - j: f for j, f in F.items()})
    # Majorize the entropy tangent at 1/100 at its two endpoints.
    assert exp_bounds(Q(F[0], S))[0] > Q(100, 99)
    assert exp_bounds(Q(F[4] * 100, S))[0] > Q(100**100, 99**99)
    assert max(F.values()) < S

    @lru_cache(None)
    def intercept(v, a, h):
        # y = v/S, price x = a/(S h). Round the intercept up in trillionths.
        assert a * S >= v * F[400] * h
        return max(
            -((j * a * S - 400 * v * f * h) // ((400 - j) * S * h))
            for j, f in F.items()
            if j != 400
        )

    used = set()
    margins = []

    def test(i, k, flip, lo, hi, x, y):
        assert flip in (0, 1) and 0 <= k < len(rows[i])
        used.add((i, k))
        d, w, u, p, q, a, b, c, e, *rest = rows[i][k]
        assert w > 0 and 0 <= lo < hi <= S and x < y and x // 8 == (y - 1) // 8
        for deg in (lo, hi):
            z = S - deg if flip else deg
            if k < 2:
                assert u == 0 and z >= d
                h = 1
                P = p
                Qb = q
                A = a
                C = c
            else:
                r, t, aa, bb, cc, ee = rest
                left = p + 100
                h = d - left
                assert h > 0 and left <= z <= d and u > 0

                def mix(m, n):
                    return (d - z) * m + (z - left) * n

                P = mix(p, r)
                Qb = mix(q, t)
                A = mix(a, aa)
                C = mix(c, cc)
            assert 0 < P < z * h and 0 < Qb < S * h and (u == 0 or Qb < (S - z) * h)
            assert A > 0 and C > 0
            B = intercept(S, A, h)
            E = intercept(u, C, h)
            assert B >= 0 and E >= 0
            for j in (x, y):
                knot = j // 8
                v = j % 8
                f = (8 - v) * F[knot] + v * F[knot + 1] if v else 8 * F[knot]
                a1 = N - j if flip else j
                gap = N * (S + w + u) * f * h - 8 * S * (
                    (N - a1) * (A + h * E) + a1 * (h * B + C)
                )
                assert gap > 0, (i, k, flip, z, j)
                margins.append(Q(gap, 8 * N * (S + w + u) * S * h))

    for i in range(4, 71):
        d = rows[i][0][0]
        slope = Q(F[i] + (400 - i) * (F[i + 1] - F[i]), S)
        assert exp_bounds(slope)[0] * (S - d) > S
        test(i, 0, 0, d, S, 8 * i, 8 * (i + 1))
    right = 71 * 8
    end = S
    strips = pieces = 0
    for line in (data / "cover.tsv").read_text().splitlines():
        x, y, i, k, flip, d = map(int, line.split())
        if end == S:
            assert x == right and x < y <= N // 2
            left, right, end = x, y, 0
            strips += 1
        assert (x, y) == (left, right)
        test(i, k, flip, end, d, x, y)
        end = d
        pieces += 1
    assert (right, end) == (N // 2, S)
    rate = Q(2 * F[200], S)
    lower, h = exp_bounds(rate)
    assert h < (Q(299045, 100000) if v2 else Q(29905, 10000))
    print(f"{strips} pooled ratio strips, {pieces} degree intervals, 67 slope strips")
    print(
        f"{len(used)} distinct listed designs with rows, {len(margins)} endpoint budgets"
    )
    print("minimum normalized budget margin >", int(min(margins) * 10**15), "/ 10^15")
    print(
        "exact exponent",
        rate,
        "; exponential between",
        int(lower * 10**14),
        "and",
        int(h * 10**14) + 1,
        "in 1e-14 units",
    )


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--v2"]):
        sys.exit("Usage: python3 -B check_exact.py [--v2]")
    verify(bool(sys.argv[1:]))
