"""Exact arithmetic replay, independent of Lean and numerical search."""

from pathlib import Path
import single
from joint import check_exact, json, inner, low, high, src, S, Q
from functools import lru_cache

if not __debug__:
    raise ValueError("assertions required")
P = Path(__file__).resolve().parent


def lines(f):
    return [tuple(map(int, s.split())) for s in f.read_text().splitlines()]


from windows import grants


def check():
    data = json.load(open(P / "prices.json"))
    assert len(data) == 244
    outer = json.load(open(P / "outer.json"))
    rows = check_exact.source()
    orig = single.originals()
    pairs = {}
    for n, (i, b, c) in enumerate(outer):
        single.replay([i, b, c], orig)
        assert i == (32 + n if n < 536 else 71)
        if n < 536:
            pairs[i] = b
        else:
            rows[i] = [b]
    assert len(pairs) == 536 and len(outer) == 537
    print("Single-column certificates", len(outer), flush=True)
    least = Q(1)
    for k, (sp, j) in enumerate(data):
        try:
            least = min(least, inner(sp, j))
        except Exception:
            print("bad at index", k)
            raise
    grants(data, lines(P / "reductions.tsv"))
    rows[200] = [None, None] + [r for r, z in data]
    print(
        len(data),
        "two-column families",
        12 * len(data),
        "joint inequalities, minimum slack",
        float(least),
        flush=True,
    )
    F = dict(lines(P / "profile.txt"))
    assert set(F) == {0, *range(4, 201)}
    F.update({400 - i: f for i, f in F.items()})
    [(first, target)] = lines(P / "centre.txt")
    assert 1585 <= first < 1600
    H = {i: 8 * f for i, f in lines(P / "fine8.txt")}
    assert set(H) == set(range(32, 569))
    assert H[568] == 8 * F[71]
    for i in range(569, first + 1):
        j, r = divmod(i, 8)
        H[i] = (8 - r) * F[j] + r * F[j + 1]
    H[1600] = 8 * target
    for i in range(first + 1, 1600):
        H[i] = ((1600 - i) * H[first] + (i - first) * H[1600]) // (1600 - first)
    H.update({3200 - i: v for i, v in H.items()})
    H[0] = H[3200] = 8 * F[0]
    assert low(Q(F[0], S)) > Q(100, 99) and check_exact.exp_bounds(Q(100 * F[4], S))[
        0
    ] > Q(100**100, 99**99)
    for k in range(32, 3168):
        j, r = divmod(k, 8)
        assert 0 < H[k] < 8 * S and H[k] <= (8 - r) * F[j] + r * F[j + 1], k

    @lru_cache(None)
    def sup(m, A, h):
        assert A * S >= m * F[400] * h
        return max(
            -((j * A * S - 400 * f * h * m) // ((400 - j) * S * h))
            for j, f in F.items()
            if j < 400
        )

    gaps = []

    def test(x, y, b, fl, l, r):
        d, w, u, p, q, a, B, c, E, *rest = b
        assert 0 <= l < r <= S and w > 0 and u >= 0 and fl in [0, 1]
        for z in (l, r):
            if fl:
                z = S - z
            if rest:
                m, n = d - z, z - p - 100
                assert min(m, n) >= 0 and m + n > 0
                h = m + n
                assert m * p + n * rest[0] < z * h and m * q + n * rest[1] < (S - z) * h
                A = m * a + n * rest[2]
                C = m * c + n * rest[4]
            else:
                assert u == 0 and p < d <= z
                A, C, h = a, c, 1
            b1 = sup(S, A, h)
            e1 = sup(u, C, h)
            assert min(b1, e1) >= 0
            for i in {x, y}:
                j = 3200 - i if fl else i
                slack = H[i] * 3200 * (S + w + u) * h - 8 * S * (
                    (3200 - j) * (A + e1 * h) + j * (C + b1 * h)
                )
                assert slack > 0, (x, y, z, fl, i, b)
                gaps.append(Q(slack, 8 * S * 3200 * (S + w + u) * h))

    for i in range(32, 1600):
        d = pairs[i][0] if i < 568 else 0
        slope = Q(H[i] + (3200 - i) * (H[i + 1] - H[i]), 8 * S)
        assert 0 < slope < 6 and low(slope) * (S - d) > S
        if i < 568:
            test(i, i + 1, pairs[i], 0, d, S)
    prev = 568
    end = S
    strips = 0
    cover = lines(P / "cover.tsv")
    for x, y, i, k, fl, d in cover:
        if end == S:
            assert prev == x < y <= 1600
            left = x
            prev = y
            end = 0
            strips += 1
            # Check each intermediate ordinate even for merged groups.
        assert left == x and prev == y and k >= 0
        b = rows[i][k]
        for j in range(x, y):
            test(j, j + 1, b, fl, end, d)
        end = d
    assert end == S and prev == 1600
    print(
        "536 initial slope strips,",
        strips,
        "pooled groups,",
        len(cover),
        "degree intervals",
    )
    print(len(gaps), "endpoint budgets, least normalized slack", float(min(gaps)))
    exponent = Q(2 * target, S)
    ceil = -((-high(exponent) * 10**6) // 1)
    assert (
        Q("2.98245265321833")
        < low(exponent)
        <= high(exponent)
        < Q("2.98245265321834")
        < Q(ceil, 10**6)
    )
    print(
        "exponent",
        exponent,
        "exp",
        float(high(exponent)),
        "strict upper bound",
        ceil / 10**6,
    )
    assert exponent == Q("1.092746") and ceil == 2982453


if __name__ == "__main__":
    check()
