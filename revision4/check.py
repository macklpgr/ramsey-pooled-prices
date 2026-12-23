"""Exact replay of the version 4 certificate, read directly from the Lean files.

Needs the variable R (the RamseyLean directory at the pinned commit) and the ten
Rows files in upstream/. Run replay.py --arithmetic to set up both. Python
integers and fractions only. The search is not imported."""

import json
import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")
here = Path(__file__).resolve().parent
v3 = here.parent / "revision3"
sys.path[:0] = [str(here), str(v3), str(here.parent)]

import check_exact
import records
import single
from joint import Q, S, high, low

U = 8 * S  # unit of the ordinates
HALF = 1600


def text(name):
    file = here / name
    return (file if file.exists() else v3 / name).read_text()


def numbers(name, start, end):
    body = text(name).split(start)[1].split(end)[0]
    return list(map(int, re.findall(r"\d+", body)))


def ceil(a, b):
    return -(-a // b)


def singles():
    """The 537 single-column plans, with the certificates used since version 2."""
    body = text("Fine/Solo.lean").split("-- BEGIN")[1].split("-- END")[0]
    plans = [
        list(map(int, re.findall(r"\d+", line)))[:9]
        for line in body.splitlines()
        if line.lstrip().startswith("⟨⟨")
    ]
    source = json.loads((v3 / "outer.json").read_text())
    original = single.originals()
    assert len(plans) == len(source) == 537
    for plan, row in zip(plans, source):
        assert plan == row[1]
        single.replay(row, original)
    return [(w, u, (p, q, a, c), (p, q, a, c)) for d, w, u, p, q, a, b, c, e in plans]


def listed():
    """The 1,227 upstream offers in the order of Grid.Table.rows."""
    out = []
    for i, rows in sorted(check_exact.source().items()):
        for d, w, u, p, q, a, b, c, e, *r in rows:
            lo = (p, q, a, c)
            out.append((w, u, lo, (r[0], r[1], r[2], r[4]) if r else lo))
    return out


def carries(p, mu, s, nu):
    """The condition of Move.carries on a density p>0 and weight mu>0."""
    if not (0 < p < 1 and 0 < s and 0 < nu <= mu):
        return False
    if p <= s:
        return True
    a = s * (1 - p) / (p * (1 - s))
    return nu * (1 - a * Q(44, 100)) <= a * a * Q(56, 100) * mu


def moved(base):
    """Prices of Move/Entries.lean, each paid by the record that it names."""
    rows = re.findall(r'^  entry "([^"]*)"\]?,?$', text("Move/Entries.lean"), re.M)
    assert len(rows) == text("Move/Entries.lean").count('entry "')
    out, used, own = [], set(), 0
    for row in rows:
        k, d, w, u, *v = map(int, row.split())
        assert len(v) == 14
        lo, hi, logs = v[:4], v[4:8], (v[8:11], v[11:])
        p, q, bw, bu, D, E, g = base[k][0]
        s, r = min(lo[0], hi[0]), min(lo[1], hi[1])
        assert w > 0 and u > 0 and max(lo[0], hi[0], lo[1], hi[1]) < S
        assert carries(Q(p, S), Q(S, bw), Q(s, S), Q(S, w)), (k, "red")
        assert carries(Q(q, S), Q(bu, bw), Q(r, S), Q(u, w)), (k, "blue")
        own += (s, r, bw, bu) == (p, q, w, u)
        for j, (cap, m) in enumerate(((D, S), (E, u))):
            a, l, h = logs[j]
            assert cap * (1 + Q(g, 10**6)) * low(Q(a, S)) >= S
            for z, x in ((lo, l), (hi, h)):
                assert z[j] * low(Q(x, S)) >= S and w * a + m * x <= S * z[2 + j]
        used.add(k)
        out.append((w, u, tuple(lo), tuple(hi)))
    assert used == set(range(len(base)))
    print(len(out), "moved prices from", len(used), "records,", own, "at their own sites")
    return out


def profile():
    """Ordinates in units of 1/(8 10^12) and the coarser polygon above them."""
    F = dict(zip(range(32, HALF + 1), numbers("Heat/Profile.lean", "ordinates : List ℕ :=", "]")))
    caps = numbers("Heat/Cert.lean", "caps : Array ℕ :=", "]")
    first = int(re.search(r"then (\d+) else value j", text("Heat/Cert.lean"))[1])
    assert len(F) == 1569 and len(caps) == 201 and caps[1:4] == [0, 0, 0]
    F[0] = first
    top = {0: caps[0], **{8 * j: caps[j] for j in range(4, 201)}}
    assert 0 < min(F.values()) and max(top.values()) < U
    for j in F:
        l = 0 if j < 32 else min(8 * (j // 8), HALF - 8)
        r = 32 if j < 32 else l + 8
        assert (r - l) * F[j] <= (r - j) * top[l] + (j - l) * top[r]
    # The first segment lies above the tangent to binary entropy at 1/100.
    assert low(Q(first, U)) > Q(100, 99)
    assert check_exact.exp_bounds(Q(100 * F[32], U))[0] > Q(100**100, 99**99)
    return F, top


def hull(top):
    """Vertices of the least concave majorant of the reflected coarse polygon."""
    out = []
    for x, y in sorted({**top, **{3200 - j: v for j, v in top.items()}}.items()):
        while len(out) > 1 and (out[-1][1] - out[-2][1]) * (x - out[-2][0]) <= (
            y - out[-2][1]
        ) * (out[-1][0] - out[-2][0]):
            out.pop()
        out.append((x, y))
    return out


def cover(offers, F, top):
    strips = []
    for k in range(12):
        rows = re.findall(r'^  strip "([^"]*)"\]?,?$', text(f"Heat/Book{k}.lean"), re.M)
        assert len(rows) == text(f"Heat/Book{k}.lean").count('strip "')
        strips += [[list(map(int, p.split())) for p in r.split(",")] for r in rows]
    assert [z[0][0] for z in strips] == list(range(32, HALF))
    knots = hull(top)
    end = knots[-1][1]
    height = lambda i: F[min(i, 3200 - i)]

    @lru_cache(None)
    def support(m, A, t):
        """Least integer b with mU(x) <= xA/t + (1-x)b, in trillionths."""
        assert end * m * t <= U * A
        return max(
            0,
            max(
                ceil(3200 * y * m * t - U * x * A, U * (3200 - x) * t)
                for x, y in knots[:-1]
            ),
        )

    @lru_cache(None)
    def point(k, z):
        w, u, lo, hi = offers[k]
        m, n = 1, 0
        if u:
            m, n = hi[0] + 100 - z, z - lo[0] - 100
            assert min(m, n) >= 0
            g = gcd(m, n)
            m, n = m // g, n // g
        t = m + n
        p, q, A, C = (m * a + n * b for a, b in zip(lo, hi))
        assert t > 0 and p < z * t and (u == 0 or q + z * t < S * t)
        return t, A + support(u, C, t) * t, C + support(S, A, t) * t, S + w + u

    least, corners, used = Q(1), 0, set()
    pieces = 0
    for (i, start, cap), *chain in strips:
        # start lies below 1-exp(-L), where L is the degree restriction of the strip.
        assert 0 <= start < S and (S - start) * low(Q(cap, S)) >= S
        assert 8 * cap + (3200 - i) * F[i] < F[i] + (3200 - i) * F[i + 1]
        d = start
        for k, flip, stop in chain:
            assert flip in (0, 1) and d < stop <= S
            used.add(k)
            for z in (d, stop):
                t, red, blue, weight = point(k, S - z if flip else z)
                for x in (i, i + 1):
                    y = 3200 - x if flip else x
                    right = 3200 * weight * height(y) * t
                    left = U * ((3200 - y) * red + y * blue)
                    assert left < right, (i, k, flip, z, x)
                    # Compare gaps after division by the total weight.
                    gap = (right - left) / right
                    least = min(least, gap)
                    corners += 1
            d = stop
        assert d == S
        pieces += len(chain)
    print(len(strips), "strips,", pieces, "pieces,", corners, "corners,", len(used), "offers used")
    print("least relative gap (rounded for display)", f"{float(least):.3e}")
    return used


def main():
    base = records.read()
    solo, table = singles(), listed()
    print("Single-column certificates", len(solo), flush=True)
    F, top = profile()
    price = moved(base)
    assert len(table) == 1227
    offers = table + solo + price
    used = cover(offers, F, top)
    n = len(table), len(solo)
    print("used:", sum(k < n[0] for k in used), "listed,",
          sum(n[0] <= k < sum(n) for k in used), "single-column,",
          sum(k >= sum(n) for k in used), "moved", flush=True)
    kinds, count, least = [0, 0, 0], 0, Q(1)
    with ProcessPoolExecutor(int(os.environ.get("CHECK_JOBS", "2"))) as pool:
        for kind, k, gap in pool.map(records.verify, base, chunksize=16):
            kinds = [a + b for a, b in zip(kinds, kind)]
            count += k
            least = min(least, gap)
    print(len(base), "records,", sum(r[0][6] == 0 for r in base), "without a version 3 gain")
    print(*kinds, "tests with 0, 1 and 2 budgets,", count, "intervals")
    print("least record margin", f"{float(least):.3e}")
    e = Q(2 * F[HALF], U)
    assert e == Q("1.092101046") and high(e) < Q("2.9805298")
    print("exponent", "1.092101046", "exp in", f"({float(low(e)):.12f}, 2.9805298)")


if __name__ == "__main__":
    main()
