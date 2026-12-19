"""Rational replay of the decoded schedules and the reduction in each span."""

import re
from collections import Counter
from pathlib import Path
from functools import cache
from joint import pairs, slots, rates, request, high, low, S, Q

base = Path(__file__).parent


def arrays(name):
    return [
        list(map(int, re.findall(r"\d+", line)))
        for line in (base / name).read_text().splitlines()
        if line.startswith("⟨")
    ]


@cache
def variance(d, z):
    a = 1 - d
    k = a / d
    return (
        a * a * high(2 * z)
        + 2 * a * d * high(-2 * k * z)
        + d * d * high(2 * k * k * z)
        - 1
    )


def schedule(text, m, dep, gap, R, L):
    prev = x = Q(0)
    entries = text.split()
    for piece in entries:
        y, d = divmod(int(piece), 1000)
        y, d = Q(y, 1000), Q(d, 100)
        assert prev <= d <= 1 and 0 < d and x < y
        for z in (x, y):
            assert gap * d + R * variance(d, z) - dep * z <= L
        prev, x = d, y
    assert x == m
    return len(entries)


def grants(data, reductions):
    spans = arrays("Heat/Spans.lean")
    caps = arrays("Heat/Inputs.lean")
    records = re.findall(
        r'decode "([^"]+)"', (base / "Window/Records.lean").read_text()
    )
    assert len(records) == len(spans) == len(caps) == len(reductions) == 159
    assert len(set(i for i, h in reductions)) == 159
    counts = Counter()
    pieces = 0
    least = Q(1)
    for span, cap, record, (i, h) in zip(spans, caps, records, reductions):
        sp, (red, blue, tests) = data[i]
        head, *lines = record.split("|")
        g, rfee, bfee = map(int, head.split())
        assert len(lines) == len(tests) == 12 and 0 < g < 10000
        gain = 1 + Q(g, 10**6)
        w, u = sp[1:3]
        for j in [5, 7, 11, 13]:
            sp[j] -= h
        assert sp == span
        sites = []
        for j, (code, fee, p, weight) in enumerate(
            [(red, rfee, sp[3], S), (blue, bfee, sp[10], u)]
        ):
            D, a, l, r, k = slots(code, 5)
            assert fee == S * k
            discount = (h * S + w - 1) // w
            assert cap[7 * j : 7 * j + 7] == [
                D * S,
                1,
                g,
                10**6,
                a * S - discount,
                l * S,
                r * S,
            ]
            assert gain * D * low(a - Q(discount, S)) >= 1
            for e in [0, 6]:
                assert (
                    w * (a - Q(discount, S)) + weight * (l if not e else r)
                    <= sp[5 + 2 * j + e]
                )
            sites.append((Q(p, S), Q(weight, w), gain * D, k))
        for n, ((idx, cut, left, right), line) in enumerate(zip(tests, lines)):
            params, *banks = line.split("+")
            assert list(map(int, params.split())) == [idx, cut, left, right]
            band, x, y, z, v, _ = pairs[idx]
            assert band == n // 2
            bound = Q(v, 10**8)
            side = [slots(a, 11) for a in [left, right]]
            counts[len(banks)] += 1
            if not banks:
                assert gain * sum(a[3] for a in side) < bound
                continue
            b = n % 2
            assert 2 * sites[b][1] * sites[b][3] <= Q("4.59")
            ts = [Q(y, 50), Q(x, 50)]
            zs = [Q(-z, 200), Q(z, 200)]
            if b:
                ts.reverse()
                zs.reverse()
            if len(banks) == 1:
                assert bound <= Q(".9") and x <= 15
                options = [(Q("3.15"), 0, 1)]
            else:
                assert len(banks) == 2 and Q(".56") <= bound <= Q(".89") and x <= 13
                options = [(2, 0, 1), (Q("3.15"), Q(".56"), Q("1.011"))]
            for line, (R, L, c) in zip(banks, options):
                terms, first, second = line.split("/")
                U, F, V, H, P, m, dep, A, B = (Q(int(t), S) for t in terms.split())
                target = bound + (c - 1) * L - R * (c - 1) ** 2
                assert 0 < m <= 1 and 0 <= dep <= min(U, V) * (1 - m / 2)
                assert (
                    max(U + V + A + B, max(F, H) + min(F, H) * high(-m)) <= P < target
                )
                least = min(
                    least, target - max(U + V + A + B, max(F, H) + min(F, H) * high(-m))
                )
                for j, (a, f, arm, top) in enumerate(
                    [(U, F, first, A), (V, H, second, B)]
                ):
                    p, mu, _, _ = sites[1 - j]
                    t = ts[j]
                    k = next(
                        k
                        for k in [12, 18, 22, 25, 27, 29, 31, 33, 34, 35, 36, 37, 38]
                        if k >= 100 * t
                    )
                    K = Q(rates[int(1000 * p), k], 10**8) * t * t
                    request(p, t, K)
                    boost = c if b == j else 1
                    assert boost * sites[j][2] * high(zs[j] + mu * K) <= a <= f
                    assert boost * gain * side[j][4] <= f
                    pieces += schedule(arm, m, dep, f - a, R * c * c, top)
    assert counts == {0: 1410, 1: 233, 2: 265}
    print("159 reductions, 1410 scaled, 233 global, 265 paired")
    print(
        pieces,
        "intervals,",
        2 * pieces,
        "endpoint checks, least bank margin",
        float(least),
    )
