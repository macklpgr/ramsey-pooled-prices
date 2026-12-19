"""Exact replay, independent of all optimisation code. Standard library only.
Assumes the cited analytic and tariff results as checked by upstream Lean.
"""

import json, re, sys, os
from fractions import Fraction as Q
from pathlib import Path
from functools import cache

if not __debug__:
    raise RuntimeError("enable assertions")
src = Path(__file__).resolve().parent.parent
up = Path(os.environ["R"]) / "Subthree"
sys.path.insert(0, str(src))
import check_exact

S = 10**12
pairs = [
    list(map(int, re.findall(r"-?\d+", line)))
    for line in (up / "Minima.lean").read_text().splitlines()
    if "⟨.b" in line
]
raw = list(map(int, re.findall(r"^(\d+)", (up / "RateData.lean").read_text(), re.M)))
assert len(raw) == 526 and len(pairs) == 62


def slots(n, k):
    a = []
    for _ in range(k):
        n, z = divmod(n, 10**16)
        a.append(Q(z, S))
    assert n == 0
    return a


@cache
def exp(x):
    # Bound exp by a Taylor sum in fixed point, with a geometric tail.
    if x < 0:
        a, b = exp(-x)
        return 1 / b, 1 / a
    assert 0 <= x <= 6
    L = 10**28
    a = x.numerator
    b = x.denominator
    lo = hi = s = t = L
    for n in range(1, 36):
        lo = lo * a // (b * n)
        hi = -((-hi * a) // (b * n))
        s += lo
        t += hi
    return Q(s, L), Q(t + hi, L)


def low(x):
    return exp(x)[0]


def high(x):
    return exp(x)[1]


rates = {}
for l in range(236, 762):
    for k in range(99, 0, -1):
        val = raw[l - 236] // 10 ** (16 * k) % 10**16
        rates[l, k] = min(
            val or 10**13, rates.get((l, k + 1), 10**13), rates.get((l - 1, k), 10**13)
        )


def request(p, t, K):
    assert 100 * t == int(100 * t)
    i = int(1000 * p)
    j = next(
        k
        for k in [12, 18, 22, 25, 27, 29, 31, 33, *range(34, 41), *range(42, 100, 2)]
        if k >= 100 * t
    )
    assert 236 <= i <= 761 and 0 <= t <= Q(j, 100)
    fee = Q(rates[i, j], 10**8)
    assert 0 < fee and fee * t * t <= K, (i, j, float(fee * t * t - K))


def inner(sp, joint):
    stop, w, u, p, q, A, b, C, e, P, Q1, A1, b1, C1, e1 = sp
    assert 0 < w and 0 < u and 0 < p < P < S and 0 < Q1 < q < S
    assert min(b, b1, e, e1) >= S and min(e, e1) >= u
    red, blue, tests = joint
    sites = []
    for code, m, x, y, r, s in [(red, S, p, P, A, A1), (blue, u, q, Q1, C, C1)]:
        D, a, l, h, k = slots(code, 5)
        d = Q(min(x, y), S)
        assert 0 < D <= 1 and D * low(a) >= 1 and x * low(l) >= S and y * low(h) >= S
        assert w * a + m * l <= r and w * a + m * h <= s
        t = Q(3, 25)
        request(d, t, k * t * t)
        mu = Q(m, w)
        assert 2 * mu * k <= 5
        sites.append((d, mu, D))
    assert len(tests) == 12
    least = Q(1)
    for n, (idx, cut, left, right) in enumerate(tests):
        assert 0 <= idx < len(pairs)
        band, j, i, k, V, _ = pairs[idx]
        assert band == n // 2
        ts = [Q(i, 50), Q(j, 50)]
        zs = [Q(-k, 200), Q(k, 200)]
        if n % 2:
            ts.reverse()
            zs.reverse()
        a, H, rho, m = slots(cut, 4)
        assert a > 0 and H > 0 and m > 0 and rho * (low(a) - 1 - a) >= a
        mains = []
        fulls = []
        ps = []
        rises = []
        falls = []
        for color, side in enumerate([left, right]):
            d, mu, _ = sites[1 - color]
            D = sites[color][2]
            t = ts[color]
            beta, c, pstar, B, F, L, U, R, T, K, r = slots(side, 11)
            alpha = 1 - beta
            assert 0 < beta <= 1 and 0 <= t <= r < 1
            v = (t - alpha * r) / beta
            assert 0 <= v <= t
            q = beta * v
            assert a <= (1 - t + q) * H
            assert beta * (
                high(H / beta) - 1 - H / beta - (low(v * H) - 1 - v * H)
            ) <= (1 + pstar) * (low(H) - 1 - H)
            assert c * (1 + rho * (1 - q)) <= pstar
            rises.append(
                (t - q) * (high((1 + alpha * t / beta) * H) - 1) / H / (1 + pstar)
            )
            falls.append((alpha + beta * (1 - v * ts[1 - color]) * v) / (1 + pstar))
            request(d, r, K)

            def J(x, l, h):
                assert low(l) >= 1 + x * (1 - d) / d and (1 - x) * high(h) <= 1
                return (d + (1 - d) * x) * l - (1 - d) * (1 - x) * h

            assert D * high(zs[color] + mu * (beta * J(v, L, U) + alpha * K)) <= B
            assert D * high(zs[color] + mu * J(t, R, T)) <= F
            assert F * high((t - q) * rho * m) <= B * (1 + c)
            mains.append(B)
            fulls.append(F)
            ps.append(pstar)
        total = sum(mains)
        least = min(least, Q(V, 10**8) - total)
        for j in range(2):
            assert rises[j] <= falls[1 - j]
            assert fulls[j] * high(-m) + fulls[1 - j] <= total
            assert mains[j] * high(m * ps[j]) + mains[1 - j] * high(-m) <= total
    assert least > 0
    return least
