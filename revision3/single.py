"""Integer reconstruction of Sukhatankar's OuterData.ok with original paid requests."""

from fractions import Fraction as Q
from math import factorial
from functools import cache
from pathlib import Path
import json, re

BASE = 10**16
S = 10**12
import os

U = Path(os.environ["R"]) / "Subthree"
solo = [
    (Q(i, 1000), Q(j, 1000), Q(k, 10**8))
    for i, j, k, l in [
        map(int, re.findall(r"\d+", r))
        for r in (U / "Minima.lean")
        .read_text()
        .split("def solo : List SoloRow :=")[1]
        .split("]")[0]
        .splitlines()
        if "⟨" in r
    ]
]
if not __debug__:
    raise ValueError("requires assertions")


def unpack(n, k):
    assert 0 <= n < BASE**k
    return [Q(n // BASE**i % BASE, S) for i in range(k)]


def originals():
    orig = {}
    for path in (U / "Table").glob("Rows*.lean"):
        for line in path.read_text().splitlines():
            m = re.match(r"def block(\d+) .*? := ⟨\d+, ⟨\d+, ⟨\d+, 0⟩, ⟨(\d+),", line)
            if m:
                orig[int(m[1])] = Q(int(m[2]), S)
    out = {}
    for path in (U / "Joint").glob("Outer*.lean"):
        for line in path.read_text().splitlines():
            if not line.startswith("def front"):
                continue
            j, *opt, red, blue, cut, side = map(int, re.findall(r"\d+", line))
            t = Q(*opt[:2]) if len(opt) == 4 else solo[opt[0]][0]
            out[j] = orig[j], t, unpack(side, 10)[9]
    return out


den = factorial(14) * 14 * (8 * S) ** 14


@cache
def endpoint(m, upper):
    x = Q(m, 8 * S)
    val = sum(x**j / factorial(j) for j in range(14))
    if upper:
        assert m <= 8 * S
        val += Q(15 * m**14, den)
    return Q(int(val**8 * S) + int(upper), S)


def lo(x):
    return endpoint(int(x * S), False)


def hi(x):
    return endpoint(int(x * S) + 1, True)


def replay(row, orig):
    i, (d, w, u, p, q, A, b, C, e), [j, opt, red, blue, cut, side] = row
    assert w > 0 and u == 0 and 0 < p < d < S and 0 < q < S
    X, xr, pr, R = unpack(red, 4)
    db, xb, L, O = unpack(blue, 4)
    a, h, rho, m, delta = unpack(cut, 5)
    beta, cap, P, Y, full, lp, lm, llp, llm, K = unpack(side, 10)
    if len(opt) == 4:
        t, c = Q(*opt[:2]), Q(*opt[2:])
        assert X + Y < 1 + c
        weight = hi(t * c) / (lo(1 - t) * t)
    else:
        assert len(opt) == 1 and 0 <= opt[0] < len(solo)
        t, z, V = solo[opt[0]]
        c = 0
        assert 2 * S * K <= w * t * t and X + Y <= V
        weight = hi(z)
    p = Q(p, S)
    p0, t0, K0 = orig[j]
    assert p >= p0 and 0 < t <= t0 < 1 and K * t0 * t0 >= K0 * t * t
    assert X * lo(xr) >= 1 and p * lo(pr) >= 1 and db * lo(xb) >= 1
    assert w * (xr + c) + pr * S <= A and w * xb <= C
    assert h == a and m > 0 and a > 0 and a <= rho * (lo(a) - 1 - a)
    assert 0 < beta <= 1
    assert beta * (hi(a / beta) - 1 - a / beta - (lo(t * a) - 1 - t * a)) <= (1 + P) * (
        lo(a) - 1 - a
    )
    assert cap * (1 + rho * (1 - beta * t)) <= P
    assert (
        lp == llp
        and lm == llm
        and lo(lp) >= 1 + t * (1 - p) / p
        and (1 - t) * hi(lm) <= 1
    )
    J = (p + (1 - p) * t) * lp - (1 - p) * (1 - t) * lm
    assert J >= 0
    assert weight * db * hi((beta * J + (1 - beta) * K) * S / w) <= Y
    assert weight * db * hi(J * S / w) <= full
    assert full * hi((1 - beta) * t * rho * m) <= Y * (1 + cap)
    assert full <= Y * lo(delta)
    assert X / lo(m) + Y * hi(delta) <= X + Y
    assert X / lo(m) + Y * hi(m * P) <= X + Y
