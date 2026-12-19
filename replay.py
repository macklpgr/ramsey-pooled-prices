"""Separate rational replay: parse nested Lean records, use concave hulls, no search."""

from pathlib import Path
from fractions import Fraction as R
from itertools import groupby
from functools import cache
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
root = Path(__file__).resolve().parent
v2 = sys.argv[1:] == ["--v2"]
if sys.argv[1:] and not v2:
    raise SystemExit("Usage: python3 -B replay.py [--v2]")
data = root / "v2" if v2 else root
unit = 10**12


def parse(r):
    return json.loads(
        r.replace("⟨", "[")
        .replace("⟩", "]")
        .replace(".high ", "")
        .replace("]] [", "]],[")
        .replace(".low ", "")
    )


def inputs():
    raw = (root / "upstream/Profile.lean").read_text()
    old = [10100335854] + json.loads(
        "[" + raw.split(":= [", 1)[1].split("]", 1)[0] + "]"
    )
    knots = [0, *range(4, 201)]
    assert len(knots) == len(old)
    new = [
        list(map(int, x.split()))
        for x in (data / "profile.txt").read_text().splitlines()
    ]
    assert [i for i, v in new] == knots
    values = {R(i, 400): R(v, unit) for i, v in new}
    assert all(0 < v < 1 for v in values.values())
    return dict(zip(knots, old)), values


def hull(points):
    h = []
    for x, y in sorted(points):
        while len(h) > 1:
            a, b = h[-2]
            c, d = h[-1]
            if (d - b) * (x - c) > (y - d) * (c - a):
                break
            h.pop()
        h.append((x, y))
    return h


def polygon(nodes):
    pts = list(nodes.items()) + [(1 - x, v) for x, v in nodes.items() if x < R(1, 2)]
    return hull(pts)


old, F = inputs()
oldHull = polygon({R(i, 400): R(v, unit) for i, v in old.items()})
newHull = polygon(F)


def ln(z):
    assert z >= 1
    # 32 terms for the atanh series after reduction to [1,2].
    if z > 2:
        a, b = ln(z / 2)
        c, d = ln(R(2))
        return a + c, b + d
    r = (z - 1) / (z + 1)
    t = sum(2 * r**j / j for j in range(1, 64, 2))
    return t, t + 2 * r**65 / (65 * (1 - r * r))


def lerp(x, y, t):
    return x + t * (y - x)


def height(x):
    i = int(400 * x)
    return lerp(F[R(i, 400)], F[R(i + 1, 400)], 400 * x - i) if i < 200 else F[x]


assert F[0] > ln(R(100, 99))[1]
assert F[R(1, 100)] > (99 * ln(R(100, 99))[1] + ln(R(100))[1]) / 100


def check_original(design, z):
    w, u = design
    p, q, (a, b, c, e) = z
    assert 0 < p < unit and 0 < q < unit and w > 0 and u >= 0
    # Verify existence of both supports in the original Plan type.
    for x, y in oldHull:
        assert y * unit <= lerp(b, a, x) and y * u <= lerp(e, c, x)


table = {}
starts = {}
for path in sorted((root / "upstream").glob("Rows*.lean")):
    for line in path.read_text().splitlines():
        if not line.startswith("def block"):
            continue
        i, red, *lane = parse(line.split(":= ")[1])
        assert i not in table
        starts[i] = R(red[0], unit)
        table[i] = []
        for _, design, z in [red] if len(lane) == 1 else [red, lane[0]]:
            assert design[1] == 0
            check_original(design, z)
            table[i].append((design, z, z))
        if len(lane) > 1:
            for stop, design, x, y in lane[1]:
                check_original(design, x)
                check_original(design, y)
                assert design[1] > 0 and x[0] < y[0] and y[0] + 100 == stop
                assert x[0] + x[1] == y[0] + y[1] == unit - 200
                table[i].append((design, x, y))
assert list(table) == list(range(4, 200))


# Find the contact vertex by binary search on the decreasing tangent intercepts.
def support(m, p):
    def loss(x, y):
        return (m * y - p * x) / (1 - x)

    assert m * newHull[-1][1] <= p
    lo = 0
    r = len(newHull) - 2
    while lo < r:
        j = (lo + r) // 2
        if loss(*newHull[j]) >= loss(*newHull[j + 1]):
            r = j
        else:
            lo = j + 1
    return loss(*newHull[lo])


@cache
def price(i, k, d):
    assert 0 <= k < len(table[i])
    (w, u), (p, q, (a, _, c, _)), (p1, q1, (a1, _, c1, _)) = table[i][k]
    t = R(0) if not u else (unit * d - p - 100) / (p1 - p)
    assert 0 <= t <= 1 and lerp(p, p1, t) < unit * d
    assert not u or lerp(q, q1, t) < unit * (1 - d)
    A = lerp(a, a1, t)
    C = lerp(c, c1, t)
    B = support(unit, A)
    E = support(u, C)
    return (A + E) / (w + unit + u), (C + B) / (w + unit + u)


def validate(left, right, lo, r, i, k, flip):
    assert flip in (0, 1) and 0 <= lo < r <= 1
    for d in (lo, r):
        a, b = price(i, k, 1 - d if flip else d)
        for x in (left, right):
            assert lerp(a, b, 1 - x if flip else x) < height(x)


for i in range(4, 71):
    lo = R(i, 400)
    r = R(i + 1, 400)
    p = R(table[i][0][1][0], unit)
    assert p < starts[i] < 1
    assert F[lo] + (400 - i) * (F[r] - F[lo]) > ln(1 / (1 - starts[i]))[1]
    validate(lo, r, starts[i], 1, i, 0, 0)
records = [
    list(map(int, row.split())) for row in (data / "cover.tsv").read_text().splitlines()
]
last = R(71, 400)
for (x, y), band in groupby(records, lambda a: a[:2]):
    assert R(x, 3200) == last and x < y and x // 8 == (y - 1) // 8
    last = R(y, 3200)
    d = R(0)
    for _, _, i, k, b, t in band:
        validate(R(x, 3200), last, d, R(t, unit), i, k, b)
        d = R(t, unit)
    assert d == 1
assert last == R(1, 2)
rate = 2 * F[last]
lo, hi = (("2.99044057540654", "2.99044057540655") if v2 else
          ("2.99049372826874", "2.99049372826875"))
assert ln(R(lo))[1] < rate < ln(R(hi))[0]
print("Rational replay passed. Old/new upper hull sizes", len(oldHull), len(newHull))
print(f"{lo} < exp({rate}) < {hi}")
