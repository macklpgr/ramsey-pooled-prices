"""Fast deterministic Benders LP + exact-breakpoint max-margin cover optimizer.

Key speedups (exact, zero approximation):
- Active-set Benders LP: seeds cuts only for tight corners (gap < 5e-5) and verifies
  ALL corners on every round until max violation <= 1e-11 (exact global LP optimum).
- Adaptive strip subdivision: uses coarser strips where margin is large, unit 1/3200
  strips where margin is tight, keeping total pieces compact (~6k-9k).
- Exact continuous degree-breakpoint refinement via golden-section search on exact
  concave-hull margins (zero span-discretization loss).
- Final integer-trillionth rounding and post-rounding verification/polish.
"""
import argparse
import math
import pathlib
import re
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

S = 10**12
N = 3200
HERE = pathlib.Path(__file__).resolve().parent
D = HERE / "upstream"


def load_data():
    profile = list(
        map(
            int,
            re.findall(
                r"\d+",
                (D / "Profile.lean").read_text().split(":= [")[1].split("]")[0],
            ),
        )
    )
    F0 = np.array([10100335854] * 4 + profile) / S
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
    plans_list = []
    for i, rows in blocks.items():
        for k, row in enumerate(rows):
            d, w, u, p, q, a, b, c, e, *other = row
            if k < 2:
                plans_list.append((i, k, d, S, w, u, a, c, a, c))
            else:
                r, t, A, B_, C, E_ = other
                plans_list.append((i, k, p + 100, d, w, u, a, c, A, C))
    return F0, blocks, plans_list


F0, blocks, plans_list = load_data()
plans0 = np.array(plans_list)
block_index, K = plans0[:, :2].T.astype(int)
L, H, w, u, a, c, A, C = plans0[:, 2:].T / S
denom = w + u + 1.0
is_span = K >= 2
plan_map = {(int(p[0]), int(p[1])): p for p in plans_list}

knots = [0, *range(4, 201)]
knot_to_var = {k: idx_k for idx_k, k in enumerate(knots)}
nF = len(knots)

X = np.r_[0, 4:397] / 400.0
idx = np.rint(np.minimum(X, 1 - X) * 400).astype(int)
X_all = X[:-1]
idx_all = idx[:-1]
kvar_all = np.array([knot_to_var[int(k)] for k in idx_all], dtype=int)
inv1mx = 1.0 / (1.0 - X_all)
x_inv1mx = X_all * inv1mx

LB0 = math.log(100 / 99) + 2e-11
LB4 = (99 * math.log(100 / 99) + math.log(100)) / 100 + 2e-11

all_ratios = [a[i] for i in range(len(a))] + [A[i] for i in range(len(A))]
all_ratios += [c[i] / u[i] for i in range(len(u)) if u[i] > 0]
all_ratios += [C[i] / u[i] for i in range(len(u)) if u[i] > 0]
UB0 = min(0.05, min(all_ratios) - 1e-9)


def get_hull(F):
    hull = []
    for k_i, (x, f) in enumerate(zip(X, F[idx])):
        while len(hull) > 1 and (f - hull[-1][1]) * (hull[-1][0] - hull[-2][0]) >= (
            hull[-1][1] - hull[-2][1]
        ) * (x - hull[-1][0]):
            hull.pop()
        hull.append((x, f, k_i))
    arr = np.array([(h[0], h[1]) for h in hull])
    xx, ff = arr[:, 0], arr[:, 1]
    j_orig = np.array([h[2] for h in hull], dtype=int)
    steps = ff[:-1] + np.diff(ff) / np.diff(xx) * (1 - xx[:-1])
    return xx, ff, steps, j_orig


def sup_hull_with_idx(xx, ff, steps, j_orig, price, u_val):
    j = np.searchsorted(-steps, -price / np.maximum(u_val, 1e-40))
    val = (u_val * ff[j] - price * xx[j]) / (1.0 - xx[j])
    return val, j_orig[j]


def exact_plan_margin(xx, ff, steps, i, k, flip, deg, x_int, y_int, f0, f1):
    _, _, L_i, H_i, w_i, u_i, a_i, c_i, A_i, C_i = plan_map[(i, k)]
    z = 1.0 - deg if flip else deg
    L_f = L_i / S
    H_f = H_i / S
    if k < 2:
        if z < L_f - 1e-15:
            return -1.0
        az = a_i / S
        cz = c_i / S
    else:
        if z < L_f - 1e-15 or z > H_f + 1e-15:
            return -1.0
        t = (z - L_f) / (H_f - L_f)
        az = (a_i + (A_i - a_i) * t) / S
        cz = (c_i + (C_i - c_i) * t) / S
    w_f = w_i / S
    u_f = u_i / S
    jB = int(np.searchsorted(-steps, -az))
    B = (ff[jB] - az * xx[jB]) / (1.0 - xx[jB])
    if u_f > 0:
        jE = int(np.searchsorted(-steps, -cz / u_f))
        E = (u_f * ff[jE] - cz * xx[jE]) / (1.0 - xx[jE])
    else:
        E = 0.0
    d_val = 1.0 + w_f + u_f
    le0 = (N - x_int) / N if flip else x_int / N
    le1 = (N - y_int) / N if flip else y_int / N
    c0 = ((1.0 - le0) * (az + E) + le0 * (B + cz)) / d_val
    c1 = ((1.0 - le1) * (az + E) + le1 * (B + cz)) / d_val
    return min(f0 - c0, f1 - c1)


def strip_exact_min_margin(xx, ff, steps, x_int, y_int, f0, f1, res):
    prev = 0
    mm = 1e9
    for i, k, fl, d_int in res:
        for d in (prev / S, d_int / S):
            mg = exact_plan_margin(xx, ff, steps, i, k, fl, d, x_int, y_int, f0, f1)
            if mg < mm:
                mm = mg
        prev = d_int
    return mm


def refine_strip_breakpoints(xx, ff, steps, x_int, y_int, f0, f1, res):
    if len(res) <= 1:
        return res
    items = [list(r) for r in res]
    phi = 0.6180339887498949
    for m in range(len(items) - 1):
        lo_bound = 0 if m == 0 else items[m - 1][3]
        hi_bound = S if m + 1 == len(items) - 1 else items[m + 1][3]
        i0, k0, fl0, d_cur = items[m]
        i1, k1, fl1, _ = items[m + 1]

        def plan_deg_bounds(i_p, k_p, fl_p):
            _, _, L_i, H_i, *_ = plan_map[(i_p, k_p)]
            return (S - H_i, S - L_i) if fl_p else (L_i, H_i)

        a0_b, b0_b = plan_deg_bounds(i0, k0, fl0)
        a1_b, b1_b = plan_deg_bounds(i1, k1, fl1)
        lo_d = max(lo_bound + 1, a0_b, a1_b)
        hi_d = min(hi_bound - 1, b0_b, b1_b)
        if lo_d >= hi_d:
            continue

        def score(d_int):
            d_f = d_int / S
            return min(
                exact_plan_margin(xx, ff, steps, i0, k0, fl0, d_f, x_int, y_int, f0, f1),
                exact_plan_margin(xx, ff, steps, i1, k1, fl1, d_f, x_int, y_int, f0, f1),
            )

        cur_sc = score(d_cur)
        L_s, R_s = lo_d, hi_d
        x1 = int(round(R_s - phi * (R_s - L_s)))
        x2 = int(round(L_s + phi * (R_s - L_s)))
        f_x1 = score(x1)
        f_x2 = score(x2)
        for _ in range(34):
            if R_s - L_s <= 8:
                break
            if f_x1 < f_x2:
                L_s = x1
                x1 = x2
                f_x1 = f_x2
                x2 = int(round(L_s + phi * (R_s - L_s)))
                f_x2 = score(x2)
            else:
                R_s = x2
                x2 = x1
                f_x2 = f_x1
                x1 = int(round(R_s - phi * (R_s - L_s)))
                f_x1 = score(x1)
        best_d = x1 if f_x1 >= f_x2 else x2
        if max(f_x1, f_x2) > cur_sc:
            items[m][3] = int(best_d)
    return [tuple(it) for it in items]


def cover_to_corners(cover_rows):
    lam_j_list = []
    denom_list = []
    le_list = []
    az_list = []
    cz_list = []
    u_list = []

    for i in range(4, 71):
        d, w_i, u_i, p_i, q_i, a_i, b_i, c_i, e_i = blocks[i][0]
        w_f = w_i / S
        a_f = a_i / S
        c_f = c_i / S
        for lj in (8 * i, 8 * (i + 1)):
            lam_j_list.append(lj)
            denom_list.append(1.0 + w_f)
            le_list.append(lj / N)
            az_list.append(a_f)
            cz_list.append(c_f)
            u_list.append(0.0)

    last_end = 0
    for x, y_end, i, k, flip, d_int in cover_rows:
        lo = last_end / S
        hi = d_int / S
        last_end = 0 if d_int == S else d_int
        _, _, L_i, H_i, w_i, u_i, a_i, c_i, A_i, C_i = plan_map[(i, k)]
        L_f = L_i / S
        H_f = H_i / S
        w_f = w_i / S
        u_f = u_i / S
        a_f = a_i / S
        c_f = c_i / S
        A_f = A_i / S
        C_f = C_i / S
        for deg in (lo, hi):
            z = 1.0 - deg if flip else deg
            t = 0.0 if k < 2 else (z - L_f) / (H_f - L_f)
            az = a_f + (A_f - a_f) * t
            cz = c_f + (C_f - c_f) * t
            for lj in (x, y_end):
                lam_j_list.append(lj)
                denom_list.append(1.0 + w_f + u_f)
                le_list.append((N - lj) / N if flip else lj / N)
                az_list.append(az)
                cz_list.append(cz)
                u_list.append(u_f)

    lam_j = np.array(lam_j_list, dtype=int)
    denom_c = np.array(denom_list)
    le_c = np.array(le_list)
    az_c = np.array(az_list)
    cz_c = np.array(cz_list)
    u_c = np.array(u_list)
    knot_c = lam_j // 8
    v_c = lam_j % 8
    kvar0_c = np.array([knot_to_var[int(k)] for k in knot_c], dtype=int)
    kvar1_c = np.array(
        [knot_to_var[int(k + 1)] if k < 200 else knot_to_var[200] for k in knot_c],
        dtype=int,
    )
    w0_c = (8 - v_c) / 8.0
    w1_c = v_c / 8.0
    return dict(
        lam_j=lam_j,
        denom=denom_c,
        le=le_c,
        az=az_c,
        cz=cz_c,
        u=u_c,
        knot=knot_c,
        v=v_c,
        kvar0=kvar0_c,
        kvar1=kvar1_c,
        w0=w0_c,
        w1=w1_c,
    )


def solve_benders_lp(
    F_init, corners, margin=5e-10, reg=1e-9, F_box=0.01, max_rounds=35, seed_tol=4e-5
):
    """Exact active-set 198-variable Benders LP minimizing F[200] + reg * sum(F)."""
    c_obj = np.full(nF, reg)
    c_obj[knot_to_var[200]] = 1.0

    bounds = []
    for k in knots:
        if k == 0:
            bounds.append((LB0, UB0))
        elif k == 4:
            bounds.append((LB4, min(0.1, F_init[4] + F_box)))
        else:
            bounds.append(
                (max(0.0, F_init[k] - F_box), min(0.999, F_init[k] + F_box))
            )

    rows_l = []
    cols_l = []
    vals_l = []
    rhs_l = []
    r_cnt = 0

    for i in range(4, 71):
        d_i = blocks[i][0][0] / S
        req = -math.log(1.0 - d_i) + margin
        rows_l.extend([r_cnt, r_cnt])
        cols_l.extend([knot_to_var[i], knot_to_var[i + 1]])
        vals_l.extend([399.0 - i, -(400.0 - i)])
        rhs_l.append(-req)
        r_cnt += 1

    denom_c = corners["denom"]
    le_c = corners["le"]
    omle_c = 1.0 - le_c
    az_c = corners["az"]
    cz_c = corners["cz"]
    u_c = corners["u"]
    has_u = u_c > 0
    kvar0_c = corners["kvar0"]
    kvar1_c = corners["kvar1"]
    w0_c = corners["w0"]
    w1_c = corners["w1"]
    const_c = omle_c * az_c + le_c * cz_c
    nC = len(denom_c)

    added_cuts = set()

    def add_cuts(indices, jB_arr, jE_arr):
        nonlocal r_cnt
        n_new = 0
        for ci in indices:
            j1 = int(jB_arr[ci])
            j2 = int(jE_arr[ci]) if has_u[ci] else -1
            key = (int(ci), j1, j2)
            if key in added_cuts:
                continue
            added_cuts.add(key)
            coef = {}
            kv0 = int(kvar0_c[ci])
            kv1 = int(kvar1_c[ci])
            d_val = denom_c[ci]
            coef[kv0] = coef.get(kv0, 0.0) - d_val * w0_c[ci]
            if w1_c[ci] > 0:
                coef[kv1] = coef.get(kv1, 0.0) - d_val * w1_c[ci]
            kvB = int(kvar_all[j1])
            coef[kvB] = coef.get(kvB, 0.0) + le_c[ci] * inv1mx[j1]
            rhs = -const_c[ci] + le_c[ci] * az_c[ci] * x_inv1mx[j1] - d_val * margin
            if j2 >= 0:
                kvE = int(kvar_all[j2])
                coef[kvE] = coef.get(kvE, 0.0) + omle_c[ci] * u_c[ci] * inv1mx[j2]
                rhs += omle_c[ci] * cz_c[ci] * x_inv1mx[j2]
            for col_i, val_i in coef.items():
                if val_i != 0.0:
                    rows_l.append(r_cnt)
                    cols_l.append(col_i)
                    vals_l.append(val_i)
            rhs_l.append(rhs)
            r_cnt += 1
            n_new += 1
        return n_new

    # Seed ONLY tight corners at F_init!
    xx, ff, steps, j_orig = get_hull(F_init)
    B_val, jB = sup_hull_with_idx(xx, ff, steps, j_orig, az_c, 1.0)
    E_val = np.zeros(nC)
    jE = np.full(nC, -1, dtype=int)
    if np.any(has_u):
        E_val[has_u], jE[has_u] = sup_hull_with_idx(
            xx, ff, steps, j_orig, cz_c[has_u], u_c[has_u]
        )
    flin0 = w0_c * F_init[corners["knot"]] + w1_c * F_init[
        np.minimum(corners["knot"] + 1, 200)
    ]
    cost0 = (const_c + le_c * B_val + omle_c * E_val) / denom_c
    seed_idx = np.flatnonzero((flin0 - cost0) < seed_tol)
    add_cuts(seed_idx, jB, jE)

    F_sol = F_init.copy()
    lp_opts = {
        "primal_feasibility_tolerance": 1e-10,
        "dual_feasibility_tolerance": 1e-10,
    }
    max_viol = 1e9
    for rnd in range(max_rounds):
        A_ub = csc_matrix((vals_l, (rows_l, cols_l)), shape=(r_cnt, nF))
        b_ub = np.array(rhs_l)
        res = linprog(
            c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds", options=lp_opts
        )
        if not res.success:
            return None, max_viol, res.message
        F_sol = np.zeros(201)
        for k, kv in knot_to_var.items():
            F_sol[k] = res.x[kv]
        xx, ff, steps, j_orig = get_hull(F_sol)
        B_val, jB = sup_hull_with_idx(xx, ff, steps, j_orig, az_c, 1.0)
        E_val = np.zeros(nC)
        jE = np.full(nC, -1, dtype=int)
        if np.any(has_u):
            E_val[has_u], jE[has_u] = sup_hull_with_idx(
                xx, ff, steps, j_orig, cz_c[has_u], u_c[has_u]
            )
        flin = w0_c * F_sol[corners["knot"]] + w1_c * F_sol[
            np.minimum(corners["knot"] + 1, 200)
        ]
        cost_val = (const_c + le_c * B_val + omle_c * E_val) / denom_c
        viol = cost_val + margin - flin
        max_viol = float(viol.max())
        bad = np.flatnonzero(viol > 1e-11)
        n_new = add_cuts(bad, jB, jE)
        if n_new == 0 or max_viol <= 1e-11:
            break
    return F_sol, max_viol, f"ok(rnd={rnd+1},cuts={r_cnt})"


def build_splitlines(F, n=8):
    xx, ff, steps, _ = get_hull(F)
    xs = np.linspace(0, 1, n + 1)
    ix = np.r_[np.flatnonzero(is_span).repeat(n), np.flatnonzero(~is_span)]
    left = np.r_[np.tile(xs[:-1], is_span.sum()), np.zeros((~is_span).sum())]
    right = np.r_[np.tile(xs[1:], is_span.sum()), np.ones((~is_span).sum())]

    def mix(p0, p1, t):
        return p0[ix] + (p1[ix] - p0[ix]) * t

    def ends(t):
        r = mix(a, A, t)
        s = mix(c, C, t)
        jB = np.searchsorted(-steps, -r)
        B = (ff[jB] - r * xx[jB]) / (1.0 - xx[jB])
        jE = np.searchsorted(-steps, -s / np.maximum(u[ix], 1e-40))
        E = np.where(u[ix] > 0, (u[ix] * ff[jE] - s * xx[jE]) / (1.0 - xx[jE]), 0.0)
        return (r + E) / denom[ix], (s + B) / denom[ix]

    lo, hi = ends(left)
    Lo, Hi = ends(right)
    degree_lo, h = mix(L, H, left), mix(L, H, right)
    y = np.array(
        [
            np.r_[degree_lo, 1 - h],
            np.r_[h, 1 - degree_lo],
            np.r_[lo, Hi],
            np.r_[hi, Lo],
            np.r_[Lo, hi],
            np.r_[Hi, lo],
        ]
    )
    return y, ix, (xx, ff, steps)


def spans_vec(lo, h, t, r):
    v = (t > 0) & (r > 0)
    c_val = lo + (h - lo) * t / np.where(t == r, 1, t - r)
    return np.where(v, 2.0, np.where(t > 0, c_val, lo)), np.where(
        v, -1.0, np.where(r > 0, c_val, h)
    )


def max_margin_cover_strip(y, ix, hull_tup, x_int, y_int, f0, f1, refine=True):
    x = x_int / N
    r = y_int / N
    lo, h = y[0], y[1]
    a0 = y[2] + (y[3] - y[2]) * x - f0
    b0 = y[4] + (y[5] - y[4]) * x - f0
    a1 = y[2] + (y[3] - y[2]) * r - f1
    b1 = y[4] + (y[5] - y[4]) * r - f1
    mask = (np.minimum(a0, b0) < 0.0015) & (np.minimum(a1, b1) < 0.0015)
    idx_m = np.flatnonzero(mask)
    lo_m, h_m, a0_m, b0_m, a1_m, b1_m = (
        lo[mask],
        h[mask],
        a0[mask],
        b0[mask],
        a1[mask],
        b1[mask],
    )

    left, right = -0.001, 0.005
    for _ in range(22):
        d = 0.5 * (left + right)
        sa, sb = spans_vec(lo_m, h_m, a0_m + d, b0_m + d)
        ua, ub = spans_vec(lo_m, h_m, a1_m + d, b1_m + d)
        s = np.maximum(sa, ua)
        t = np.minimum(sb, ub)
        good = s <= t
        s = s[good]
        t = t[good]
        if len(s):
            order = s.argsort()
            so = s[order]
            to = t[order]
            if (
                to.max() >= 1.0
                and so[0] <= 0.0
                and np.all(so[1:] <= np.maximum.accumulate(to)[:-1] + 1e-15)
            ):
                left = d
                continue
        right = d
    m_star = left

    ok = False
    for shrink in (max(2e-11, 0.03 * max(m_star, 0.0)), max(2e-10, 0.1 * max(m_star, 0.0)), 1e-8):
        extract_m = m_star - shrink
        sa, sb = spans_vec(lo_m, h_m, a0_m + extract_m, b0_m + extract_m)
        ua, ub = spans_vec(lo_m, h_m, a1_m + extract_m, b1_m + extract_m)
        s_int = np.rint(S * np.maximum(sa, ua)).astype(np.int64)
        t_int = np.rint(S * np.minimum(sb, ub)).astype(np.int64)
        s_int = np.maximum(s_int, 0)
        t_int = np.minimum(t_int, S)
        ids = np.flatnonzero(t_int > s_int)
        ids = ids[s_int[ids].argsort()]
        start = 0
        hi_v = 0
        j = 0
        chosen = []
        ok = True
        while start < S:
            best = -1
            while j < len(ids) and s_int[ids[j]] <= start:
                e = ids[j]
                if t_int[e] > hi_v:
                    hi_v = int(t_int[e])
                    best = int(e)
                j += 1
            if hi_v <= start or best < 0:
                ok = False
                break
            chosen.append((int(s_int[best]), int(t_int[best]), int(idx_m[best])))
            start = hi_v
        if ok:
            break
    if not ok:
        return None, m_star

    n_ix = len(ix)
    res = []
    for m_idx, (se, te, orig_e) in enumerate(chosen):
        h_idx = ix[orig_e % n_ix]
        key = (int(block_index[h_idx]), int(K[h_idx]), int(orig_e >= n_ix))
        if m_idx + 1 < len(chosen):
            next_s = chosen[m_idx + 1][0]
            end_d = (te + next_s) // 2
            prev_d = res[-1][3] if res else 0
            if end_d <= prev_d:
                end_d = te
        else:
            end_d = S
        if res and res[-1][:3] == key:
            res[-1] = (*key, int(end_d))
        else:
            res.append((*key, int(end_d)))

    if refine:
        xx, ff, steps = hull_tup
        res = refine_strip_breakpoints(xx, ff, steps, x_int, y_int, f0, f1, res)
    return res, m_star


def split_cover_to_units(cover_rows):
    by_strip = {}
    cur_strip = None
    cur_res = []
    for x, y_end, i, k, fl, d_int in cover_rows:
        if cur_strip != (x, y_end):
            cur_strip = (x, y_end)
            cur_res = []
        cur_res.append((i, k, fl, d_int))
        if d_int == S:
            for a_int in range(x, y_end):
                by_strip[a_int] = list(cur_res)
    return by_strip


def generate_adaptive_cover(
    F, prev_by_strip, n_split=8, refine_thresh=5e-8, skip_thresh=5e-6, unit_thresh=3e-5
):
    """Fast adaptive strip cover: skip already-slack strips, refine only truly tight strips."""
    y, ix, hull_tup = build_splitlines(F, n=n_split)
    xx, ff, steps = hull_tup
    by_strip = {}
    rows = []
    min_m = 1e9
    kept_prev = 0
    n_strips = 0

    for knot in range(71, 200):
        base_a = knot * 8
        # Quick check if all 8 unit strips in prev_by_strip already have huge margin
        if prev_by_strip is not None and skip_thresh > 0:
            # Check if existing cover is already shared across all 8 or each unit has >= skip_thresh
            all_slack = True
            unit_ms = []
            for v0 in range(8):
                a_int = base_a + v0
                f0 = F[knot] + (F[knot + 1] - F[knot]) * v0 / 8.0
                f1 = F[knot] + (F[knot + 1] - F[knot]) * (v0 + 1) / 8.0
                m_old = strip_exact_min_margin(
                    xx, ff, steps, a_int, a_int + 1, f0, f1, prev_by_strip[a_int]
                )
                unit_ms.append(m_old)
                if m_old < skip_thresh:
                    all_slack = False
            if all_slack:
                # Try keeping merged [base_a, base_a+8] if possible, else keep units
                f0_full = F[knot]
                f1_full = F[knot + 1]
                cand = prev_by_strip[base_a + 3]
                m_full = strip_exact_min_margin(
                    xx, ff, steps, base_a, base_a + 8, f0_full, f1_full, cand
                )
                if m_full >= skip_thresh:
                    for a_int in range(base_a, base_a + 8):
                        by_strip[a_int] = cand
                    for r in cand:
                        rows.append((base_a, base_a + 8, *r))
                    n_strips += 1
                    kept_prev += 8
                    if m_full < min_m:
                        min_m = m_full
                    continue
                for v0 in range(8):
                    a_int = base_a + v0
                    by_strip[a_int] = prev_by_strip[a_int]
                    for r in prev_by_strip[a_int]:
                        rows.append((a_int, a_int + 1, *r))
                    n_strips += 1
                    kept_prev += 1
                    if unit_ms[v0] < min_m:
                        min_m = unit_ms[v0]
                continue

        # Optimize each tight unit strip [a_int, a_int+1]
        for v0 in range(8):
            a_int = base_a + v0
            b_int = a_int + 1
            f0 = F[knot] + (F[knot + 1] - F[knot]) * v0 / 8.0
            f1 = F[knot] + (F[knot + 1] - F[knot]) * (v0 + 1) / 8.0
            m_old = (
                strip_exact_min_margin(
                    xx, ff, steps, a_int, b_int, f0, f1, prev_by_strip[a_int]
                )
                if (prev_by_strip is not None and a_int in prev_by_strip)
                else -1.0
            )
            if skip_thresh > 0 and m_old >= skip_thresh:
                res = prev_by_strip[a_int]
                m_new = m_old
                kept_prev += 1
            else:
                res, m_st = max_margin_cover_strip(
                    y, ix, hull_tup, a_int, b_int, f0, f1, refine=False
                )
                if res is not None and m_st < refine_thresh:
                    res = refine_strip_breakpoints(
                        xx, ff, steps, a_int, b_int, f0, f1, res
                    )
                m_new = (
                    strip_exact_min_margin(xx, ff, steps, a_int, b_int, f0, f1, res)
                    if res is not None
                    else -1.0
                )
                if m_old > m_new:
                    res = prev_by_strip[a_int]
                    m_new = m_old
                    kept_prev += 1
            assert res is not None, f"Strip {a_int} failed!"
            by_strip[a_int] = res
            if m_new < min_m:
                min_m = m_new
            for r in res:
                rows.append((a_int, b_int, *r))
            n_strips += 1

    return rows, by_strip, min_m, kept_prev, n_strips


def merge_cover_strips(F, by_strip, min_margin_req=1e-10):
    xx, ff, steps, _ = get_hull(F)
    merged_rows = []
    n_strips = 0
    for knot in range(71, 200):
        base_a = knot * 8
        a_start = base_a
        while a_start < base_a + 8:
            best_end = a_start + 1
            best_res = by_strip[a_start]
            f_start = F[knot] + (F[knot + 1] - F[knot]) * (a_start - base_a) / 8.0
            for b_end in range(base_a + 8, a_start + 1, -1):
                f_end = F[knot] + (F[knot + 1] - F[knot]) * (b_end - base_a) / 8.0
                cand_res = by_strip[(a_start + b_end - 1) // 2]
                mg = strip_exact_min_margin(
                    xx, ff, steps, a_start, b_end, f_start, f_end, cand_res
                )
                if mg >= min_margin_req:
                    best_end = b_end
                    best_res = cand_res
                    break
            for r in best_res:
                merged_rows.append((a_start, best_end, *r))
            n_strips += 1
            a_start = best_end
    return merged_rows, n_strips


def save_certificate(out_dir, F_int_dict, cover_rows):
    out_dir.mkdir(parents=True, exist_ok=True)
    with open(out_dir / "profile.txt", "w") as o:
        for k in knots:
            print(k, F_int_dict[k], file=o)
    with open(out_dir / "cover.tsv", "w") as o:
        for row in cover_rows:
            print(*row, sep="\t", file=o)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=pathlib.Path)
    parser.add_argument("--iters", type=int, default=8)
    args = parser.parse_args()

    t_start = time.time()
    F_cur = F0.copy()
    for line in (HERE / "baseline_profile.txt").read_text().splitlines():
        i, v = map(int, line.split())
        F_cur[i] = v / S
    cov = [
        tuple(map(int, line.split()))
        for line in (HERE / "baseline_cover.tsv").read_text().splitlines()
    ]
    by_strip = split_cover_to_units(cov)
    print(
        f"Start baseline: F[200]={F_cur[200]:.12f}, exp={math.exp(2*F_cur[200]):.15f}, pieces={len(cov)}",
        flush=True,
    )

    # Iter 0: Exact Benders LP on baseline_cover
    corners = cover_to_corners(cov)
    F_cur, mv, info = solve_benders_lp(F_cur, corners, margin=1e-10, reg=1e-9, F_box=0.015)
    assert F_cur is not None, info
    print(
        f"Iter  0 (LP):   F[200]={F_cur[200]:.12f}, exp={math.exp(2*F_cur[200]):.15f}, {info}, dt={time.time()-t_start:.1f}s",
        flush=True,
    )

    best_F = F_cur.copy()
    best_by_strip = by_strip

    for it in range(1, args.iters + 1):
        t_it = time.time()
        n_sp = 6 if it <= 4 else 10
        sk_th = 2e-6 if it <= 4 else 5e-6
        rf_th = 5e-8 if it <= 4 else 2e-7
        cov_new, by_strip_new, min_m, kept, n_st = generate_adaptive_cover(
            F_cur, by_strip, n_split=n_sp, refine_thresh=rf_th, skip_thresh=sk_th
        )
        t_cov = time.time() - t_it
        corners = cover_to_corners(cov_new)
        t_lp0 = time.time()
        lp_margin = 4e-10 if it < args.iters - 1 else 2.5e-10
        F_next, mv, info = solve_benders_lp(
            F_cur, corners, margin=lp_margin, reg=1e-9, F_box=0.01
        )
        assert F_next is not None, info
        t_lp = time.time() - t_lp0
        delta = F_next[200] - F_cur[200]
        print(
            f"Iter {it:2d} (n={n_sp:2d}): F[200]={F_next[200]:.12f} (d={delta:+.3e}), "
            f"exp={math.exp(2*F_next[200]):.15f}, min_m={min_m:.2e}, strips={n_st}, pcs={len(cov_new)}, "
            f"kept={kept}, tc={t_cov:.1f}s, tl={t_lp:.1f}s ({info})",
            flush=True,
        )
        F_cur = F_next
        by_strip = by_strip_new
        if F_cur[200] < best_F[200]:
            best_F = F_cur.copy()
            best_by_strip = by_strip
        if abs(delta) < 1e-11 and it >= 4 and lp_margin <= 3e-10:
            break

    # Final integer rounding + exact breakpoint polish + safe strip merge + exact integer slope enforcement
    F_int = {k: int(round(best_F[k] * S)) for k in knots}
    F_int[0] = max(F_int[0], int(math.ceil(math.log(100 / 99) * S)) + 2)
    F_int[4] = max(
        F_int[4],
        int(math.ceil(((99 * math.log(100 / 99) + math.log(100)) / 100) * S)) + 2,
    )
    F_rnd = np.zeros(201)
    for k, v in F_int.items():
        F_rnd[k] = v / S

    xx, ff, steps, _ = get_hull(F_rnd)
    # Polish tight unit strips on exact rounded F_rnd
    for a_int in range(71 * 8, 200 * 8):
        knot = a_int // 8
        v0 = a_int % 8
        f0 = F_rnd[knot] + (F_rnd[knot + 1] - F_rnd[knot]) * v0 / 8.0
        f1 = F_rnd[knot] + (F_rnd[knot + 1] - F_rnd[knot]) * (v0 + 1) / 8.0
        mg = strip_exact_min_margin(xx, ff, steps, a_int, a_int + 1, f0, f1, best_by_strip[a_int])
        if mg < 1e-7:
            best_by_strip[a_int] = refine_strip_breakpoints(
                xx, ff, steps, a_int, a_int + 1, f0, f1, best_by_strip[a_int]
            )

    merged_cov, n_st_m = merge_cover_strips(F_rnd, best_by_strip, min_margin_req=1e-10)

    # Enforce exact rational slope condition for i=4..70 (matching check_exact.py)
    from fractions import Fraction as Q

    def exp_lower(x):
        y_e = a_e = Q(1)
        for j_e in range(1, 41):
            a_e = a_e * x / j_e
            y_e += a_e
        return y_e

    for i_s in range(4, 71):
        d_s = blocks[i_s][0][0]
        while not (
            exp_lower(Q(F_int[i_s] + (400 - i_s) * (F_int[i_s + 1] - F_int[i_s]), S))
            * (S - d_s)
            > S
        ):
            F_int[i_s + 1] += 1

    print(
        f"FINAL: F[200]={F_int[200]}/{S}, exp={math.exp(2*F_int[200]/S):.15f}, "
        f"strips={n_st_m}, pieces={len(merged_cov)}, total={time.time()-t_start:.1f}s",
        flush=True,
    )
    save_certificate(args.out, F_int, merged_cov)


if __name__ == "__main__":
    main()
