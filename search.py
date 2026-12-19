"""Search for pooled covers. NumPy, floating point. Writes only to the requested directory.
The exact checkers are independent of this optimizer.
"""

import argparse
import numpy as np
import re
import pathlib
import math

S = 10**12
D = pathlib.Path(__file__).parent / "upstream"


def load():
    profile = list(
        map(
            int,
            re.findall(
                r"\d+", (D / "Profile.lean").read_text().split(":= [")[1].split("]")[0]
            ),
        )
    )
    F = np.array([10100335854] * 4 + profile) / S
    blocks = {}
    for p in sorted(D.glob("Rows*.lean")):
        for row in p.read_text().splitlines():
            if not row.startswith("def block"):
                continue
            i, *a = map(int, re.findall(r"\d+", row.split(":=")[1]))
            blocks[i] = [a[:9]]
            if i >= 72:
                blocks[i].append(a[9:18])
                blocks[i].extend([a[j : j + 15] for j in range(18, len(a), 15)])
    assert len(blocks) == 196 and len(F) == 201
    return F, blocks


F0, blocks = load()


def plans():
    for i, rows in blocks.items():
        for k, row in enumerate(rows):
            d, w, u, p, q, a, b, c, e, *other = row
            if k < 2:
                yield (i, k, d, S, w, u, a, c, a, c)
            else:
                r, t, A, B, C, E = other
                assert d == r + 100 and p + q == S - 200 and r + t == S - 200
                yield (i, k, p + 100, d, w, u, a, c, A, C)


plans0 = np.array(list(plans()))
block_index, K = plans0[:, :2].T
L, H, w, u, a, c, A, C = plans0[:, 2:].T / S
X = np.r_[0, 4:397] / 400
idx = np.rint(np.minimum(X, 1 - X) * 400).astype(int)


def supports(F):
    xx = X[:-1]
    ff = F[idx[:-1]]
    return [
        ((v[:, None] * ff - y[:, None] * xx) / (1 - xx)).max(axis=1)
        for v, y in [(1 + 0 * w, a), (u, c), (1 + 0 * w, A), (u, C)]
    ]


def original(F):
    b, e, B, E = supports(F)
    g = F.copy() * 0
    for i in [block_index, block_index + 1]:
        j = np.where(K == 1, 400 - i, i)
        ratio = j / 400
        val = np.maximum(
            (a + e) * (1 - ratio) + (b + c) * ratio,
            (A + E) * (1 - ratio) + (B + C) * ratio,
        ) / (w + u + 1)
        np.maximum.at(g, i, val)
    return g


def slopefix(f, eps=1e-9):
    f[:5] = F0[:5]
    for i in range(4, 72):
        f[i + 1] = max(
            f[i + 1],
            f[i] + (-math.log(1 - blocks[i][0][0] / S) - f[i]) / (400 - i) + eps,
        )
    return f


def cost(y, x):
    lo, h, p, q, P, Q = y
    return p + (q - p) * x, P + (Q - P) * x


def spans(lo, h, t, r):
    # left and right excess above available
    v = (t > 0) & (r > 0)
    c = lo + (h - lo) * t / np.where(t == r, 1, t - r)
    return np.where(v, 2, np.where(t > 0, c, lo)), np.where(
        v, -1, np.where(r > 0, c, h)
    )


def interval(y, i, f, g, n=19, st=0):
    lo, h = y[:2]
    a0, b0 = cost(y, i / 400)
    a1, b1 = cost(y, (i + 1) / 400)
    a0 -= f
    b0 -= f
    a1 -= g
    b1 -= g
    mask = (np.minimum(a0, b0) < 0.002) & (np.minimum(a1, b1) < 0.002) & (h >= st)
    lo, h, a0, b0, a1, b1 = [z[mask] for z in (lo, h, a0, b0, a1, b1)]
    left, right = -0.002, 0.02
    for j in range(n):
        d = (left + right) * 0.5
        x, z = spans(lo, h, a0 + d, b0 + d)
        u, v = spans(lo, h, a1 + d, b1 + d)
        x = np.maximum(x, u)
        z = np.minimum(z, v)
        good = x <= z
        x = x[good]
        z = z[good]
        order = x.argsort()
        if (
            len(x)
            and z.max() >= 1
            and x.min() <= st
            and np.all(x[order[1:]] <= np.maximum.accumulate(z[order])[:-1] + 1e-14)
        ):
            left = d
        else:
            right = d
    return left


def splitlines(F, n=8):
    xs = np.linspace(0, 1, n + 1)
    ix = np.r_[np.flatnonzero(K >= 2).repeat(n), np.flatnonzero(K < 2)]
    left = np.r_[np.tile(xs[:-1], (K >= 2).sum()), np.zeros((K < 2).sum())]
    right = np.r_[np.tile(xs[1:], (K >= 2).sum()), np.ones((K < 2).sum())]

    def mix(a, b, t):
        return a[ix] + (b[ix] - a[ix]) * t

    def sup(y, u):
        # concave hull
        hull = []
        for x, f in zip(X, F[idx]):
            while len(hull) > 1 and (f - hull[-1][1]) * (hull[-1][0] - hull[-2][0]) >= (
                hull[-1][1] - hull[-2][1]
            ) * (x - hull[-1][0]):
                hull.pop()
            hull.append((x, f))
        xx, ff = np.array(hull).T
        steps = ff[:-1] + np.diff(ff) / np.diff(xx) * (1 - xx[:-1])
        j = np.searchsorted(-steps, -y / np.maximum(u, 1e-40))
        return (u * ff[j] - y * xx[j]) / (1 - xx[j])

    def ends(t):
        r = mix(a, A, t)
        s = mix(c, C, t)
        return (r + sup(s, u[ix])) / (w[ix] + u[ix] + 1), (s + sup(r, 1)) / (
            w[ix] + u[ix] + 1
        )

    lo, hi = ends(left)
    Lo, Hi = ends(right)
    degree_lo, h = mix(L, H, left), mix(L, H, right)
    return (
        np.array(
            [
                np.r_[degree_lo, 1 - h],
                np.r_[h, 1 - degree_lo],
                np.r_[lo, Hi],
                np.r_[hi, Lo],
                np.r_[Lo, hi],
                np.r_[Hi, lo],
            ]
        ),
        ix,
        left,
        right,
    )


def step2(f, n):
    y = splitlines(f, n)[0]
    m = np.array([interval(y, i, f[i], f[i + 1], n=23) for i in range(72, 200)])
    g = slopefix(original(f) + 2.0e-8)
    g[73:] = f[73:] - np.minimum(m, np.r_[m[1:], 1]) + 2.0e-8
    return g, m


def worst(y, x, r, shift, guess, eps=2.0e-9):
    # given endpoints x,r, find smallest f with f(r)=f+shift
    a0, b0 = cost(y, x)
    a1, b1 = cost(y, r)
    a1 -= shift
    b1 -= shift
    lo, h = y[:2]
    cutoff = guess + 0.002
    good = (np.minimum(a0, b0) <= cutoff) & (np.minimum(a1, b1) <= cutoff)
    lo, h, a0, b0, a1, b1 = [z[good] for z in (lo, h, a0, b0, a1, b1)]
    left, right = guess - 0.006, cutoff
    for j in range(24):
        d = (left + right) / 2
        a, b = spans(lo, h, a0 - d, b0 - d)
        u, v = spans(lo, h, a1 - d, b1 - d)
        s = np.maximum(a, u)
        t = np.minimum(b, v)
        mask = s <= t
        s = s[mask]
        t = t[mask]
        order = s.argsort()
        if (
            len(s)
            and t.max() >= 1
            and s.min() <= 0
            and np.all(s[order[1:]] <= np.maximum.accumulate(t[order])[:-1] + 1e-15)
        ):
            right = d
        else:
            left = d
    return right + eps


def step3(f, n=3, div=1):
    y = splitlines(f, n)[0]
    g = slopefix(original(f) + 1.0e-8)
    h = np.array([worst(y, i / 400, i / 400, 0, f[i]) for i in range(71, 201)])
    h[0] = max(h[0], g[71])
    g[71:] = h
    inc = np.zeros_like(g)
    for i in range(71, 200):
        t = (g[i + 1] - g[i]) / div
        change = max(
            worst(y, (i + j / div) / 400, (i + (j + 1) / div) / 400, t, g[i] + j * t)
            - g[i]
            - j * t
            for j in range(div)
        )
        inc[i : i + 2] = np.maximum(inc[i : i + 2], change)
    return g + inc, inc


def candidate(y, ix, first, last, f, g, eps):
    lo, h = y[:2]
    a0, b0 = cost(y, first / 3200)
    a1, b1 = cost(y, last / 3200)
    x, z = spans(lo, h, a0 + eps - f, b0 + eps - f)
    u, v = spans(lo, h, a1 + eps - g, b1 + eps - g)
    s = np.rint(S * np.maximum(x, u)).astype(np.int64)
    t = np.rint(S * np.minimum(z, v)).astype(np.int64)
    ids = np.flatnonzero(t > s)
    ids = ids[s[ids].argsort()]
    start = 0
    hi = 0
    j = 0
    result = []
    while start < S:
        while j < len(ids) and s[ids[j]] <= start:
            e = ids[j]
            if t[e] > hi:
                hi = t[e]
                best = e
            j += 1
        if hi <= start:
            return
        h = ix[best % len(ix)]
        key = (int(block_index[h]), int(K[h]), int(best >= len(ix)))
        if result and result[-1][:3] == key:
            result.pop()
        result.append((*key, int(hi)))
        start = hi
    return result


def generate(f, parts=6, eps=2e-10):
    y, ix, _, _ = splitlines(f, parts)
    results = []

    def cover(i, left, right):
        a = i * 8 + left
        b = i * 8 + right

        def g(j):
            return f[i] + (f[i + 1] - f[i]) * j / 8

        res = candidate(y, ix, a, b, g(left), g(right), eps)
        if res:
            results.append((a, b, res))
        elif right == left + 1:
            raise ValueError((a, b, g(left), g(right)))
        else:
            mid = (left + right) // 2
            cover(i, left, mid)
            cover(i, mid, right)

    for i in range(71, 200):
        cover(i, 0, 8)
    return results


def save(f, results):
    with open(args.out / "profile.txt", "w") as o:
        for i in [0, *range(4, 201)]:
            print(i, round(f[i] * S), file=o)
    with open(args.out / "cover.tsv", "w") as o:
        for a, b, res in results:
            for row in res:
                print(a, b, *row, sep="\t", file=o)
    print(
        "strips",
        len(results),
        "intervals",
        sum(len(res) for a, b, res in results),
        "base",
        np.exp(2 * f[-1]),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=pathlib.Path)
    parser.add_argument("--cover-only", action="store_true")
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    if args.out.resolve() == D.parent.resolve():
        raise SystemExit("Use a separate output directory")
    if args.cover_only:
        f = F0.copy()
        for i, z in np.loadtxt(D.parent / "profile.txt", dtype=int):
            f[i] = z / S
    else:
        f = F0.copy()
        for _ in range(16):
            f, _ = step2(f, 6)
        for n, div, steps in [(4, 2, 12), (6, 8, 13)]:
            for _ in range(steps):
                f, _ = step3(f, n, div)
                print("pieces", div, "base", np.exp(2 * f[-1]), flush=True)
        f[72:] += 2.0e-7
        f = np.rint(f * S) / S
    save(f, generate(f))
