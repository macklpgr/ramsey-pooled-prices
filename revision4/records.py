"""Rational replay of the scalar records in Move/Records*.lean."""

import re
from pathlib import Path

from joint import Q, S, high, low, pairs, rates, request, slots
from windows import schedule

here = Path(__file__).resolve().parent
steps = [12, 18, 22, 25, 27, 29, 31, *range(33, 39), 40, 42, 44]


def read():
    """Return the records in the order used by Move/Records.lean."""
    out = []
    for k in range(8):
        text = (here / f"Move/Records{k}.lean").read_text()
        rows = re.findall(r'^  base "([^"]*)"\]?,?$', text, re.M)
        assert len(rows) == text.count("base \"")
        for row in rows:
            head, tests = row.split("#")
            out.append((tuple(map(int, head.split())), tests))
    return out


def J(d, t, a, b):
    """Upper bound for J(d,t), given upper and lower bounds for two logarithms."""
    assert low(a) >= 1 + t * (1 - d) / d and (1 - t) * high(b) <= 1
    return (d + (1 - d) * t) * a - (1 - d) * (1 - t) * b


def two_branch(sites, gain, bound, ts, zs, cut, sides):
    """The joint test of the upstream development, with both bids scaled by gain."""
    a, H, rho, m = slots(cut, 4)
    assert min(a, H, m) > 0 and rho * (low(a) - 1 - a) >= a
    mains, fulls, ps, rises, falls = [], [], [], [], []
    for c, side in enumerate(sides):
        d, mu = sites[1 - c][:2]
        D, t = sites[c][2], ts[c]
        beta, extra, p, B, F, L, U, R, T, K, r = slots(side, 11)
        alpha = 1 - beta
        assert 0 < beta <= 1 and 0 <= t <= r < 1 and r <= Q(44, 100)
        v = (t - alpha * r) / beta
        q = beta * v
        assert 0 <= v <= t and a <= (1 - t + q) * H
        assert beta * (high(H / beta) - 1 - H / beta - (low(v * H) - 1 - v * H)) <= (
            1 + p
        ) * (low(H) - 1 - H)
        assert extra * (1 + rho * (1 - q)) <= p
        rises.append((t - q) * (high((1 + alpha * t / beta) * H) - 1) / H / (1 + p))
        falls.append((alpha + beta * (1 - v * ts[1 - c]) * v) / (1 + p))
        request(d, r, K)
        assert D * high(zs[c] + mu * (beta * J(d, v, L, U) + alpha * K)) <= B
        assert D * high(zs[c] + mu * J(d, t, R, T)) <= F
        assert F * high((t - q) * rho * m) <= B * (1 + extra)
        mains.append(B)
        fulls.append(F)
        ps.append(p)
    total = sum(mains)
    assert gain * total <= bound
    for j in range(2):
        assert rises[j] <= falls[1 - j]
        assert fulls[j] * high(-m) + fulls[1 - j] <= total
        assert mains[j] * high(m * ps[j]) + mains[1 - j] * high(-m) <= total
    return bound - gain * total


def heated(sites, gain, bound, ts, zs, sides, line, wide, R, u, L):
    """A budget for the Poisson window at one choice of R and boost 1+u."""
    terms, *arms = line.split("/")
    A, F, B, H, P, m, dep, X, Y = (Q(int(z), S) for z in terms.split())
    target = bound + u * L - R * u * u
    assert 0 < m <= 1 and 0 <= dep <= min(A, B) * (1 - m / 2)
    assert max(A + B + X + Y, max(F, H) + min(F, H) * high(-m)) <= P < target
    count = 0
    for c, (U, V, arm, top) in enumerate([(A, F, arms[0], X), (B, H, arms[1], Y)]):
        d, mu = sites[1 - c][:2]
        t = ts[c]
        k = next(k for k in steps if k >= 100 * t)
        K = Q(rates[int(1000 * d), k], 10**8) * t * t
        request(d, t, K)
        a, b = slots(sides[c], 11)[7:9]
        W = (1 + u if c == wide else 1) * gain * sites[c][2]
        assert W * high(zs[c] + mu * K) <= U <= V
        assert W * high(zs[c] + mu * J(d, t, a, b)) <= V
        count += schedule(arm, m, dep, V - U, R * (1 + u) ** 2, top)
    return target - P, count


def verify(record):
    """Check one record. Return its kinds of test, intervals and least margin."""
    (p, q, w, u, D, E, g), text = record
    head, *tests = text.split("|")
    h, *fees = map(int, head.split())
    assert h == g and len(tests) == 12 and min(p, q, w, u, D, E) > 0
    gain = 1 + Q(g, 10**6)
    sites = []
    for d, weight, cap, fee in ((p, S, D, fees[0]), (q, u, E, fees[1])):
        d, mu, k = Q(d, S), Q(weight, w), Q(fee, S)
        assert d < 1 and gain * cap <= S
        t = Q(3, 25)
        request(d, t, k * t * t)
        assert 2 * mu * k <= 5
        sites.append((d, mu, Q(cap, S), k))
    kinds, count, least = [0, 0, 0], 0, Q(1)
    for n, line in enumerate(tests):
        first, *banks = line.split("+")
        index, cut, *sides = map(int, first.split())
        band, x, y, z, v, _ = pairs[index]
        assert band == n // 2
        bound, wide = Q(v, 10**8), n % 2
        ts, zs = [Q(y, 50), Q(x, 50)], [Q(-z, 200), Q(z, 200)]
        if wide:
            ts.reverse()
            zs.reverse()
        kinds[len(banks)] += 1
        if not banks:
            least = min(least, two_branch(sites, gain, bound, ts, zs, cut, sides))
            continue
        assert 2 * sites[wide][1] * sites[wide][3] <= Q("4.59")
        if len(banks) == 1:
            assert bound <= Q(".9") and x <= 15
            options = [(Q("3.15"), 0, 0)]
        else:
            assert Q(".56") <= bound <= Q(".89") and x <= 13
            options = [(Q(2), 0, 0), (Q("3.15"), Q(".011"), Q(".56"))]
        for bank, option in zip(banks, options, strict=True):
            gap, k = heated(sites, gain, bound, ts, zs, sides, bank, wide, *option)
            least = min(least, gap)
            count += k
    return kinds, count, least
