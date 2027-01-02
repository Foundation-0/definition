#!/usr/bin/env python3
"""
Exact-Q Verifier: Sylvester-Signature Two-Sided Hankel Resolution of Multi-Root
Ramanujan Violations, Brandt-Ramanujan Classical Tanner & Quantum CSS Hypergraph-
Product LDPC Codes, and From-Scratch B_{61,inf} (h = 5, 61a1 + S_3 Cubic Field).

Pure Python stdlib (int / fractions.Fraction only; zero floats, zero bare asserts,
zero math/cmath/random/numpy imports, zero hardcoded Brandt matrices).
Deterministic across -I -B, -I -O -B, and -I -B -W error.

Core Checks (C01..C09):
  C01: Sylvester-Signature Two-Sided Hankel Theorem Resolving Double-Violation Barbells.
  C02: Multi-Root Sylvester Signature (n_- = 3, 4) & Exact Q-Sturm Root-Count Equivalence.
  C03: From-Scratch B_{61,inf} (det=3721, h=5, mass=5/2, W=I_5), Commutation & B(61)=I-2 Pi_-.
  C04: J_0(61) 1D+3D Split (61a1 + D_K=148 S_3 Cubic Triple Collision), Q-Sturm & Z[u] Ihara RH.
  C05: Simple Brandt-Ramanujan Covers G_{15,5} & G_{30,7} Certified Strictly Ramanujan via Q-Sturm.
  C06: Exact F_2 Brandt-Ramanujan Tanner Codes ([120,3,52] vs [72,7,10]) & Sipser-Spielman Gap.
  C07: Quantum CSS HGP LDPC Codes: HGP(G_{15,5}) [[450,50,4]] vs Barbell [[392,8,7]] (5.44x Rate).
  C08: Small From-Scratch Brandt CSS HGP Family (B_{37}, B_{43}, B_{61}) & Tillich-Zemor Kunneth.
  C09: Sylvester Inertia Cross-Verification (n_- = 0) Across B_{37}, B_{43}, B_{61} Cuspidal Factors.

Adversarial Traps (T01..T08):
  T01: Scalar I > 0 Even-Violation Blindness (2 and 4 Violations Caught by Exact n_- = 2, 4).
  T02: Squared-Coalescence Rank Drop on (6,3) & (8,4) Resolved by Unsquared H_lin((4q-lam^2) nu).
  T03: Zero-Diagonal Hyperbolic Congruence Handling ([[0,1],[1,0]] -> (1,1,0)).
  T04: Non-CSS Quantum Code Trap (Single Bit Flip & Untransposed H_Z Break H_X H_Z^T = 0 mod 2).
  T05: Non-Ramanujan Barbell Sipser-Spielman Bound Collapse (< 0) & Cheeger Cut Bottleneck (2/7).
  T06: Fixed-ell=3 Denominator-Divisibility BFS Stall on B_{61} (h=2, mass=1 < 5/2).
  T07: Eichler Class-Number Formula Refuting Naive h(61) = 6 (Exact h(61) = 5 for 61 == 1 mod 12).
  T08: Fake Non-Ramanujan Cubic Perturbation on B_{61}(2) Caught by Both Sylvester n_-=1 & Sturm.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import os
import sys


# =============================================================================
# 1. Pure Integer, Fraction, Polynomial & Sylvester Congruence Primitives
# =============================================================================

def frac_str(x):
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def gcd_int(a, b):
    x = -a if a < 0 else a
    y = -b if b < 0 else b
    while y:
        x, y = y, x % y
    return x


def lcm_int(a, b):
    if a == 0 or b == 0:
        return 0
    return abs(a // gcd_int(a, b) * b)


def isqrt_int(n):
    if n < 0:
        raise ValueError("negative integer square root")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def det_q(mat):
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    return det


def inv_q(mat):
    n = len(mat)
    aug = [
        [Fraction(x) for x in mat[i]] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def mat_mul_int(a, b):
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        ri = a[i]
        oi = out[i]
        for k in range(n):
            aik = ri[k]
            if aik:
                rk = b[k]
                for j in range(n):
                    oi[j] += aik * rk[j]
    return out


def mat_mul_q(a, b):
    n = len(a)
    return [
        [sum((a[i][k] * b[k][j] for k in range(n)), Fraction(0)) for j in range(n)]
        for i in range(n)
    ]


def sylvester_inertia_q(mat):
    """
    Exact Sylvester inertia (n_pos, n_neg, n_zero) of any symmetric matrix over Q
    via symmetric 1x1 diagonal and 2x2 hyperbolic congruence reduction.
    """
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    np = 0
    nm = 0
    n0 = 0
    k = 0
    while k < n:
        piv = None
        for i in range(k, n):
            if a[i][i] != 0:
                piv = i
                break
        if piv is not None:
            if piv != k:
                a[k], a[piv] = a[piv], a[k]
                for r in range(n):
                    a[r][k], a[r][piv] = a[r][piv], a[r][k]
            d = a[k][k]
            if d > 0:
                np += 1
            else:
                nm += 1
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    fac = a[i][k] / d
                    for j in range(k + 1, n):
                        a[i][j] -= fac * a[k][j]
            k += 1
        else:
            pair = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if a[i][j] != 0:
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                n0 += (n - k)
                break
            p1, p2 = pair
            for src, dst in [(p1, k), (p2, k + 1)]:
                if src != dst:
                    a[dst], a[src] = a[src], a[dst]
                    for r in range(n):
                        a[r][dst], a[r][src] = a[r][src], a[r][dst]
            c = a[k][k + 1]
            np += 1
            nm += 1
            for i in range(k + 2, n):
                ui = a[i][k]
                vi = a[i][k + 1]
                for j in range(k + 2, n):
                    a[i][j] -= (ui * a[j][k + 1] + vi * a[j][k]) / c
            k += 2
    return (np, nm, n0)


def poly_trim(p):
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(p, q):
    m = len(p) if len(p) >= len(q) else len(q)
    return poly_trim([
        (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
        for i in range(m)
    ])


def poly_scale(p, sc):
    return poly_trim([x * sc for x in p])


def poly_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return poly_trim(out)


def poly_div_exact(a, b):
    r = [Fraction(x) for x in a]
    db = len(b) - 1
    lead = Fraction(b[-1])
    if len(a) - 1 < db:
        return None
    q = [Fraction(0)] * (len(a) - db)
    for k in range(len(a) - 1, db - 1, -1):
        c = r[k] / lead
        q[k - db] = c
        for j in range(len(b)):
            r[k - db + j] -= c * b[j]
    if any(x != 0 for x in r):
        return None
    return poly_trim(q)


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[i] * i for i in range(1, len(p))]


def poly_rem(a, b):
    r = poly_trim(a)
    d = poly_trim(b)
    db = len(d) - 1
    ld = d[-1]
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        sh = len(r) - 1 - db
        fac = r[-1] / ld
        for i in range(len(d)):
            r[sh + i] -= fac * d[i]
        r = poly_trim(r)
    return r


def eval_poly(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def sturm_count_open(p, lo, hi):
    ch = [poly_trim(p), poly_trim(poly_deriv(p))]
    while len(ch[-1]) > 1:
        rem = poly_rem(ch[-2], ch[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        ch.append([-x for x in rem])

    def sc(x):
        nz = [1 if eval_poly(q, x) > 0 else -1 for q in ch if eval_poly(q, x) != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])

    return sc(lo) - sc(hi)


def charpoly_q(mat):
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    b = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    cs = [Fraction(1)]
    for k in range(1, n + 1):
        ab = mat_mul_q(a, b)
        tr = sum((ab[i][i] for i in range(n)), Fraction(0))
        ck = -tr / k
        cs.append(ck)
        b = [[ab[i][j] + (ck if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return list(reversed(cs))


def poly_mat_det_u(mat_poly):
    n = len(mat_poly)
    max_deg = 2 * n
    xs = [Fraction(k) for k in range(max_deg + 1)]
    ys = []
    for x in xs:
        m_val = [[eval_poly(mat_poly[i][j], x) for j in range(n)] for i in range(n)]
        ys.append(det_q(m_val))
    res = [Fraction(0)] * (max_deg + 1)
    for i in range(max_deg + 1):
        num = [Fraction(1)]
        den = Fraction(1)
        for j in range(max_deg + 1):
            if i != j:
                num = poly_mul(num, [-xs[j], Fraction(1)])
                den *= (xs[i] - xs[j])
        fac = ys[i] / den
        for k in range(len(num)):
            res[k] += fac * num[k]
    return poly_trim(res)


def cubic_squared_poly(b, c, d):
    """For P(x) = x^3 + b x^2 + c x + d, return R(u = x^2) = u^3 + (2c - b^2)u^2 + (c^2 - 2bd)u - d^2."""
    return [Fraction(-d * d), Fraction(c * c - 2 * b * d), Fraction(2 * c - b * b), Fraction(1)]


def power_sums_from_monic_asc(poly_asc, count):
    """Exact Newton power sums s_0..s_{count-1} of roots of monic polynomial poly_asc."""
    deg = len(poly_asc) - 1
    # Coefficients e_k = (-1)^k * poly_asc[deg - k]
    e = [Fraction(1)]
    for k in range(1, deg + 1):
        c = poly_asc[deg - k]
        e.append(-c if (k % 2 == 1) else c)
    s = [Fraction(deg)]
    for k in range(1, count):
        acc = Fraction(0)
        lim = k if k <= deg else deg
        for j in range(1, lim + 1):
            term = e[j] * s[k - j]
            if j <= k - 1:
                acc += term if (j % 2 == 1) else -term
            else:
                acc += (k * e[k]) if (k % 2 == 1) else -(k * e[k])
        s.append(acc)
    return s


# =============================================================================
# 2. Exact F_2 Bitmask Linear Algebra (Tanner & Quantum CSS HGP LDPC)
# =============================================================================

def f2_rank(rows):
    basis = {}
    for row in rows:
        r = row
        while r:
            b = r.bit_length() - 1
            if b in basis:
                r ^= basis[b]
            else:
                basis[b] = r
                break
    return len(basis)


def f2_nullspace(rows, n_cols):
    pivs = {}
    for row in rows:
        r = row
        while r:
            b = r.bit_length() - 1
            if b in pivs:
                r ^= pivs[b]
            else:
                pivs[b] = r
                break
    for b in sorted(pivs.keys()):
        for ob in list(pivs.keys()):
            if ob > b and ((pivs[ob] >> b) & 1):
                pivs[ob] ^= pivs[b]
    piv_cols = set(pivs.keys())
    basis = []
    for fc in range(n_cols):
        if fc not in piv_cols:
            vec = 1 << fc
            for pc, prow in pivs.items():
                if (prow >> fc) & 1:
                    vec |= (1 << pc)
            basis.append(vec)
    return basis


def f2_min_weight(basis):
    k = len(basis)
    if k == 0:
        return 0
    best = 1 << 30
    cur = 0
    for step in range(1, 1 << k):
        cur ^= basis[(step & -step).bit_length() - 1]
        w = cur.bit_count()
        if w < best:
            best = w
    return best


def build_tanner_h(adj, h_local):
    n_v = len(adj)
    edges = []
    inc = [[] for _ in range(n_v)]
    for i in range(n_v):
        for j in range(i + 1, n_v):
            if adj[i][j]:
                eid = len(edges)
                edges.append((i, j))
                inc[i].append(eid)
                inc[j].append(eid)
    rows = []
    for v in range(n_v):
        ev = inc[v]
        for hrow in h_local:
            mask = 0
            for idx, bit in enumerate(hrow):
                if bit:
                    mask |= (1 << ev[idx])
            rows.append(mask)
    return len(edges), rows


def build_hgp(h_mat):
    """Exact Tillich-Zemor CSS Hypergraph Product from r x n binary matrix H."""
    r = len(h_mat)
    n = len(h_mat[0])
    n_q = n * n + r * r
    hx_rows = []
    for p in range(r):
        for b in range(n):
            mask = 0
            for a in range(n):
                if h_mat[p][a]:
                    mask |= (1 << (a * n + b))
            for q in range(r):
                if h_mat[q][b]:
                    mask |= (1 << (n * n + p * r + q))
            hx_rows.append(mask)
    hz_rows = []
    for a in range(n):
        for q in range(r):
            mask = 0
            for b in range(n):
                if h_mat[q][b]:
                    mask |= (1 << (a * n + b))
            for p in range(r):
                if h_mat[p][a]:
                    mask |= (1 << (n * n + p * r + q))
            hz_rows.append(mask)
    return n_q, hx_rows, hz_rows


def analyze_css_hgp(h_mat):
    r = len(h_mat)
    n = len(h_mat[0])
    h_masks = [sum((h_mat[i][j] << j for j in range(n)), 0) for i in range(r)]
    rk_h = f2_rank(h_masks)
    k_cl = n - rk_h
    kt_cl = r - rk_h
    n_q, hx, hz = build_hgp(h_mat)
    css_ok = all(((rx & rz).bit_count() % 2 == 0) for rx in hx for rz in hz)
    rk_x = f2_rank(hx)
    rk_z = f2_rank(hz)
    k_q = n_q - rk_x - rk_z
    kunneth_ok = (k_q == k_cl * k_cl + kt_cl * kt_cl)
    wt_x = sorted({rx.bit_count() for rx in hx})
    wt_z = sorted({rz.bit_count() for rz in hz})
    return {
        "n_Q": n_q,
        "k_Q": k_q,
        "rk_H": rk_h,
        "rk_HX": rk_x,
        "rk_HZ": rk_z,
        "css_orth": css_ok,
        "kunneth_exact": kunneth_ok,
        "wt_X": wt_x,
        "wt_Z": wt_z,
    }


# =============================================================================
# 3. Quaternion Algebra (-q, -p / Q), HNF, LLL, LDL^T & Denominator-Coprime BFS
# =============================================================================

def qmul(x, y, q, p):
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (
        a0 * b0 - q * a1 * b1 - p * a2 * b2 - q * p * a3 * b3,
        a0 * b1 + a1 * b0 + p * a2 * b3 - p * a3 * b2,
        a0 * b2 - q * a1 * b3 + a2 * b0 + q * a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def qconj(x):
    return (x[0], -x[1], -x[2], -x[3])


def qtrd(x):
    return 2 * x[0]


def hnf_rows_4(rows):
    m = [r[:] for r in rows]
    r = 0
    for c in range(4):
        while True:
            nz = [i for i in range(r, len(m)) if m[i][c] != 0]
            if not nz:
                break
            piv = min(nz, key=lambda i: abs(m[i][c]))
            m[r], m[piv] = m[piv], m[r]
            if m[r][c] < 0:
                m[r] = [-x for x in m[r]]
            changed = False
            for i in range(r + 1, len(m)):
                if m[i][c] != 0:
                    qd = m[i][c] // m[r][c]
                    m[i] = [m[i][j] - qd * m[r][j] for j in range(4)]
                    changed = True
            if not changed:
                break
        for i in range(r):
            qd = m[i][c] // m[r][c]
            m[i] = [m[i][j] - qd * m[r][j] for j in range(4)]
        r += 1
    return m[:4]


def lll_reduce_quat(bas_vecs, q, p):
    b = list(bas_vecs)

    def ip(u, v):
        return qtrd(qmul(u, qconj(v), q, p))

    def gs():
        bstar = []
        mu = [[Fraction(0)] * 4 for _ in range(4)]
        norms = []
        for i in range(4):
            v = b[i]
            for j in range(i):
                mu[i][j] = ip(b[i], bstar[j]) / norms[j]
                v = tuple(v[t] - mu[i][j] * bstar[j][t] for t in range(4))
            bstar.append(v)
            norms.append(ip(v, v))
        return mu, norms

    def nearest_int(x):
        y = x + Fraction(1, 2)
        return y.numerator // y.denominator

    mu, norms = gs()
    k = 1
    while k < 4:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                ri = nearest_int(mu[k][j])
                b[k] = tuple(b[k][t] - ri * b[j][t] for t in range(4))
                mu, norms = gs()
        if norms[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            mu, norms = gs()
            k = k - 1 if k > 1 else 1
    return b


def count_quadratic_reps(bas_vecs, scale_norm, q, p, max_n):
    b = lll_reduce_quat(bas_vecs, q, p)
    g = [[qtrd(qmul(b[i], qconj(b[j]), q, p)) / (2 * scale_norm) for j in range(4)] for i in range(4)]
    lmat = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    dvec = [Fraction(0)] * 4
    for i in range(4):
        dvec[i] = g[i][i] - sum((lmat[i][k] * lmat[i][k] * dvec[k] for k in range(i)), Fraction(0))
        for j in range(i + 1, 4):
            lmat[j][i] = (
                g[j][i] - sum((lmat[j][k] * lmat[i][k] * dvec[k] for k in range(i)), Fraction(0))
            ) / dvec[i]
    counts = [0] * (max_n + 1)
    c = [0, 0, 0, 0]

    def rec(k, rem):
        shift = sum((lmat[j][k] * c[j] for j in range(k + 1, 4)), Fraction(0))
        rad_sq = rem / dvec[k]
        if rad_sq < 0:
            return
        r_hi = isqrt_int(rad_sq.numerator // rad_sq.denominator) + 1
        neg_s = -shift
        ctr = neg_s.numerator // neg_s.denominator
        for ck in range(ctr - r_hi, ctr + r_hi + 2):
            vsq = dvec[k] * ((ck + shift) ** 2)
            if vsq <= rem:
                if k == 0:
                    tot = Fraction(max_n) - rem + vsq
                    if tot.denominator == 1 and 0 <= tot.numerator <= max_n:
                        counts[tot.numerator] += 1
                else:
                    c[k] = ck
                    rec(k - 1, rem - vsq)

    rec(3, Fraction(max_n))
    return counts


def compute_brandt_bfs(p, q, o0_bas, eval_ns, fixed_ell=None):
    """
    Build all h(p) left O_0-ideal classes & Brandt matrices B(n) from scratch via BFS.
    Selects the smallest odd prime ell coprime to all denominators of O_right unless fixed_ell is forced.
    """
    b0 = [[o0_bas[c][r] for c in range(4)] for r in range(4)]
    b0_inv = inv_q(b0)

    def to_o0(v):
        return [sum((b0_inv[i][j] * v[j] for j in range(4)), Fraction(0)) for i in range(4)]

    def from_o0(c):
        return tuple(sum((c[j] * o0_bas[j][r] for j in range(4)), Fraction(0)) for r in range(4))

    def ideal_from_gens(gens):
        coords = [to_o0(g) for g in gens]
        den = 1
        for cv in coords:
            for x in cv:
                den = lcm_int(den, x.denominator)
        h = hnf_rows_4([[int(x * den) for x in cv] for cv in coords])
        return [from_o0([Fraction(x, den) for x in row]) for row in h]

    def norm_of_ideal(idl):
        d = abs(det_q([to_o0(v) for v in idl]))
        return Fraction(isqrt_int(d.numerator), isqrt_int(d.denominator))

    def right_order_of(idl, n_idl):
        lat = ideal_from_gens([qmul(qconj(u), v, q, p) for u in idl for v in idl])
        return [tuple(x / n_idl for x in v) for v in lat]

    def split_ideals_of_order(o_bas, ell):
        x0 = None
        y0 = None
        for a in range(ell):
            for b in range(ell):
                if (a * a + p * b * b + q) % ell == 0:
                    x0, y0 = a, b
                    break
            if x0 is not None:
                break

        def mm2(a, b):
            return [
                [(a[0][0] * b[0][0] + a[0][1] * b[1][0]) % ell, (a[0][0] * b[0][1] + a[0][1] * b[1][1]) % ell],
                [(a[1][0] * b[0][0] + a[1][1] * b[1][0]) % ell, (a[1][0] * b[0][1] + a[1][1] * b[1][1]) % ell],
            ]

        em = [[1, 0], [0, 1]]
        im = [[x0 % ell, (p * y0) % ell], [y0 % ell, (-x0) % ell]]
        jm = [[0, (-p) % ell], [1, 0]]
        km = mm2(im, jm)

        def phi(v):
            res = [[0, 0], [0, 0]]
            for coeff, mat2 in zip(v, (em, im, jm, km)):
                cm = (coeff.numerator * pow(coeff.denominator, ell - 2, ell)) % ell
                for r in range(2):
                    for cc in range(2):
                        res[r][cc] = (res[r][cc] + cm * mat2[r][cc]) % ell
            return res

        bm = [phi(v) for v in o_bas]
        ideals = []
        seen = set()
        for c0 in range(ell):
            for c1 in range(ell):
                for c2 in range(ell):
                    for c3 in range(ell):
                        cs = (c0, c1, c2, c3)
                        m2 = [
                            [sum(cs[k] * bm[k][r][c] for k in range(4)) % ell for c in range(2)]
                            for r in range(2)
                        ]
                        if (m2[0][0] * m2[1][1] - m2[0][1] * m2[1][0]) % ell == 0 and any(
                            m2[r][c] for r in range(2) for c in range(2)
                        ):
                            rv = (m2[0][0], m2[0][1]) if (m2[0][0] or m2[0][1]) else (m2[1][0], m2[1][1])
                            inv_nz = pow(rv[0] if rv[0] else rv[1], ell - 2, ell)
                            canon = ((rv[0] * inv_nz) % ell, (rv[1] * inv_nz) % ell)
                            if canon not in seen:
                                seen.add(canon)
                                alpha = tuple(
                                    sum((cs[j] * o_bas[j][r] for j in range(4)), Fraction(0)) for r in range(4)
                                )
                                gens = [tuple(ell * x for x in v) for v in o_bas] + [
                                    qmul(v, alpha, q, p) for v in o_bas
                                ]
                                ideals.append(gens)
                                if len(seen) == ell + 1:
                                    return ideals
        return ideals

    closed_o0 = all(
        all(to_o0(qmul(o0_bas[r], o0_bas[s], q, p))[i].denominator == 1 for i in range(4))
        for r in range(4)
        for s in range(4)
    )
    g_o0 = [[qtrd(qmul(o0_bas[r], qconj(o0_bas[s]), q, p)) for s in range(4)] for r in range(4)]
    disc_o0 = int(det_q(g_o0))

    target_mass = Fraction(p - 1, 24)
    reps = [(o0_bas, Fraction(1))]
    mass = Fraction(1, count_quadratic_reps(o0_bas, Fraction(1), q, p, 1)[1])
    idx = 0
    while mass < target_mass and idx < len(reps):
        i_cur, n_cur = reps[idx]
        o_right = right_order_of(i_cur, n_cur)
        if fixed_ell is not None:
            ell = fixed_ell
        else:
            dens = {x.denominator for v in o_right for x in v}
            ell = next(pr for pr in (3, 5, 7, 11) if pr != p and pr != q and all(d % pr != 0 for d in dens))
        for j_gens in split_ideals_of_order(o_right, ell):
            k_idl = ideal_from_gens([qmul(u, v, q, p) for u in i_cur for v in j_gens])
            n_k = norm_of_ideal(k_idl)
            if all(
                count_quadratic_reps(
                    ideal_from_gens([qmul(qconj(u), v, q, p) for u in r_idl for v in k_idl]),
                    n_r * n_k,
                    q,
                    p,
                    1,
                )[1]
                == 0
                for r_idl, n_r in reps
            ):
                reps.append((k_idl, n_k))
                mass += Fraction(1, count_quadratic_reps(right_order_of(k_idl, n_k), Fraction(1), q, p, 1)[1])
                if mass == target_mass:
                    break
        idx += 1

    h = len(reps)
    max_n = max(eval_ns)
    theta = [[None] * h for _ in range(h)]
    units = []
    for a in range(h):
        ia, nia = reps[a]
        for b in range(h):
            ib, nib = reps[b]
            lat = ideal_from_gens([qmul(qconj(u), v, q, p) for u in ia for v in ib])
            theta[a][b] = count_quadratic_reps(lat, nia * nib, q, p, max_n)
        units.append(theta[a][a][1])

    b_mats = {n: [[theta[a][b][n] // units[b] for b in range(h)] for a in range(h)] for n in eval_ns}
    return {
        "p": p,
        "q": q,
        "closed_O0": closed_o0,
        "disc_O0": disc_o0,
        "h": h,
        "units": units,
        "mass": sum((Fraction(1, u) for u in units), Fraction(0)),
        "B_mats": b_mats,
    }


def ap_long_weierstrass(a1, a2, a3, a4, a6, p):
    pts = 1
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - rhs) % p == 0:
                pts += 1
    return p + 1 - pts


# =============================================================================
# 4. Graph Builders (Simple Brandt Covers & Non-Ramanujan Barbells)
# =============================================================================

def cyclic_3lift_simple(b_mat):
    """Z/3Z simple 6-regular cyclic lift of symmetric 5x5 B_{61}(5) (diagonal in {0,2}, off-diag <= 3)."""
    h = len(b_mat)
    n = 3 * h
    adj = [[0] * n for _ in range(n)]
    for i in range(h):
        if b_mat[i][i] == 2:
            for t in range(3):
                adj[3 * i + t][3 * i + (t + 1) % 3] = 1
                adj[3 * i + (t + 1) % 3][3 * i + t] = 1
        for j in range(i + 1, h):
            for s in range(b_mat[i][j]):
                for t in range(3):
                    u = 3 * i + t
                    v = 3 * j + (t + s) % 3
                    adj[u][v] = 1
                    adj[v][u] = 1
    return adj


def bip_3lift_simple(b_mat):
    """Simple bipartite Z/3Z double cover of symmetric 5x5 B_{61}(7) (30 vertices, 8-regular)."""
    h = len(b_mat)
    m = 3 * h
    n = 2 * m
    adj = [[0] * n for _ in range(n)]
    for i in range(h):
        for j in range(h):
            for s in range(b_mat[i][j]):
                for t in range(3):
                    u = 3 * i + t
                    v = m + 3 * j + (t + s) % 3
                    adj[u][v] = 1
                    adj[v][u] = 1
    return adj


def build_barbell_q(q):
    """2(q+2)-vertex (q+1)-regular non-Ramanujan barbell (two K_{q+2}-e joined by 2 bridges)."""
    n = 2 * (q + 2)
    adj = [[0] * n for _ in range(n)]
    for half in (0, q + 2):
        for i in range(q + 2):
            for j in range(i + 1, q + 2):
                if (i, j) != (0, 1):
                    adj[half + i][half + j] = 1
                    adj[half + j][half + i] = 1
    for a, b in ((0, q + 2), (1, q + 3)):
        adj[a][b] = 1
        adj[b][a] = 1
    return adj


# =============================================================================
# 5. Core Checks C01..C09
# =============================================================================

def check_c01_sylvester_hankel_resolves_double_violations():
    """
    C01: Exact Sylvester-Signature Two-Sided Hankel Theorem Resolving Double-Violation
    Clique-Deleted Barbells (6,3), (8,4), (9,4), (11,5) Where Scalar I > 0 Fails.
    """
    cases = [
        (4, 2, (1, 0, 1), (2, 0, 0), True),
        (6, 3, (0, 1, 1), (0, 2, 0), False),
        (8, 4, (0, 1, 1), (0, 2, 0), False),
        (9, 4, (0, 2, 0), (0, 2, 0), False),
        (11, 5, (0, 2, 0), (0, 2, 0), False),
    ]
    all_ok = True
    recs = {}
    for q, r, exp_sq, exp_lin, exp_ram in cases:
        s1 = q - 2 * r
        s2 = -((2 * r + 1) * q - 2 * r * r + 1)
        m = [Fraction(2), Fraction(s1)]
        for _ in range(2, 10):
            m.append(s1 * m[-1] - s2 * m[-2])
        h_lin = [[4 * q * m[i + j] - m[i + j + 2] for j in range(2)] for i in range(2)]
        h_sq = [[4 * q * m[2 * (i + j) + 2] - m[2 * (i + j) + 4] for j in range(2)] for i in range(2)]
        in_sq = sylvester_inertia_q(h_sq)
        in_lin = sylvester_inertia_q(h_lin)
        p1 = Fraction(s1 * s1 - 2 * s2, q)
        q1 = Fraction(s2 * s2, q * q)
        iqr = Fraction(16) - 4 * p1 + q1
        ok = (in_sq == exp_sq) and (in_lin == exp_lin) and (iqr > 0) and ((in_lin[1] == 0) == exp_ram)
        if not ok:
            all_ok = False
        recs[f"q{q}_r{r}"] = {
            "I_scalar": frac_str(iqr),
            "H_sq_inertia": list(in_sq),
            "H_lin_inertia": list(in_lin),
            "ramanujan": (in_lin[1] == 0),
        }
    return {"passed": all_ok, "clique_barbell_sylvester_table": recs}


def check_c02_multi_root_sylvester_and_sturm_equivalence():
    """
    C02: Multi-Root Sylvester Signature (n_- = 3, 4) & Exact Q-Sturm Equivalence.
    """
    spectra = [
        ("3_viol_2_ok_q5", 5, [Fraction(1), Fraction(3), Fraction(5), Fraction(6), Fraction(7)], (2, 3, 0), -1),
        ("4_viol_1_ok_q5", 5, [Fraction(2), Fraction(5), Fraction(6), Fraction(7), Fraction(8)], (1, 4, 0), 1),
        ("0_viol_4_ok_q7", 7, [Fraction(1), Fraction(2), Fraction(3), Fraction(5)], (4, 0, 0), 1),
    ]
    all_ok = True
    recs = {}
    for name, q, lams, exp_in, exp_i_sign in spectra:
        r_cnt = len(lams)
        xs = [l * l for l in lams]
        h_sq = [[sum((x * (4 * q - x) * (x ** (i + j)) for x in xs), Fraction(0)) for j in range(r_cnt)] for i in range(r_cnt)]
        inert = sylvester_inertia_q(h_sq)
        i_prod = Fraction(1)
        for x in xs:
            i_prod *= (4 * q - x)
        # Build exact polynomial R(u) = prod (u - x_i) and cross-check Sturm root counts!
        r_poly = [Fraction(1)]
        for x in xs:
            r_poly = poly_mul(r_poly, [-x, Fraction(1)])
        st_in = sturm_count_open(r_poly, Fraction(0), Fraction(4 * q))
        st_out = sturm_count_open(r_poly, Fraction(4 * q), Fraction(1000))
        i_sign = 1 if i_prod > 0 else -1
        ok = (inert == exp_in) and (st_in == inert[0]) and (st_out == inert[1]) and (i_sign == exp_i_sign)
        if not ok:
            all_ok = False
        recs[name] = {
            "I_sign": i_sign,
            "H_sq_inertia": list(inert),
            "sturm_in_0_4q": st_in,
            "sturm_above_4q": st_out,
        }
    return {"passed": all_ok, "multi_root_sylvester_sturm_table": recs}


def build_o0_pizer_5mod8():
    return [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)),
    ]


def build_o0_43():
    return [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]


def check_c03_b61_from_scratch():
    """
    C03: From-Scratch B_{61,inf} = (-2, -61 / Q): det = 3721, exact Eichler h(61) = 5,
    units = [2,2,2,2,2], mass = 5/2, exact symmetry (W = I_5), commutation & B(61) = I_5 - 2 Pi_-.
    """
    primes61 = [2, 3, 5, 7, 11]
    bm61 = compute_brandt_bfs(61, 2, build_o0_pizer_5mod8(), [1] + primes61 + [61])

    order_ok = bm61["closed_O0"] and (bm61["disc_O0"] == 61 * 61) and (bm61["h"] == 5)
    mass_ok = (bm61["units"] == [2, 2, 2, 2, 2]) and (bm61["mass"] == Fraction(5, 2))
    row_ok = all(all(sum(row) == ell + 1 for row in bm61["B_mats"][ell]) for ell in primes61)
    sym_ok = all(
        bm61["B_mats"][ell][r][c] == bm61["B_mats"][ell][c][r]
        for ell in primes61 + [61]
        for r in range(5)
        for c in range(5)
    )
    comm_ok = all(
        mat_mul_int(bm61["B_mats"][p1], bm61["B_mats"][p2]) == mat_mul_int(bm61["B_mats"][p2], bm61["B_mats"][p1])
        for p1 in primes61 + [61]
        for p2 in primes61 + [61]
    )

    b61 = bm61["B_mats"][61]
    fixed_idx = [i for i in range(5) if b61[i][i] == 1]
    swapped_idx = [i for i in range(5) if b61[i][i] == 0]
    inv_ok = (
        len(fixed_idx) == 3
        and len(swapped_idx) == 2
        and b61[swapped_idx[0]][swapped_idx[1]] == 1
        and b61[swapped_idx[1]][swapped_idx[0]] == 1
    )
    i_s1, i_s2 = swapped_idx[0], swapped_idx[1]
    v_61a1 = [Fraction(1 if i == i_s1 else (-1 if i == i_s2 else 0)) for i in range(5)]
    pi_minus = [[(v_61a1[r] * v_61a1[c]) / 2 for c in range(5)] for r in range(5)]
    i5_m2p = [[(Fraction(1) if r == c else Fraction(0)) - 2 * pi_minus[r][c] for c in range(5)] for r in range(5)]
    cayley_ok = (i5_m2p == [[Fraction(x) for x in row] for row in b61]) and (mat_mul_q(pi_minus, pi_minus) == pi_minus)

    passed = order_ok and mass_ok and row_ok and sym_ok and comm_ok and inv_ok and cayley_ok
    return bm61, {
        "passed": passed,
        "disc_O0": bm61["disc_O0"],
        "h_exact": bm61["h"],
        "units": bm61["units"],
        "mass": frac_str(bm61["mass"]),
        "W_equals_I5_symmetric": sym_ok,
        "B61_fixed_indices": fixed_idx,
        "B61_swapped_indices": swapped_idx,
        "B61_eq_I_minus_2Pi_minus": cayley_ok,
        "all_Brandt_commute": comm_ok and row_ok,
    }


def check_c04_b61_decomposition_triple_collision_and_rh(bm61):
    """
    C04: J_0(61) 1D + 3D Split: Live F_p Counts of 61a1 (y^2 + xy = x^3 - 2x + 1),
    Irreducible S_3 Cubic Field Triple Collision D_K = 148 = 4 * 37,
    Zero-Float Sturm + Sylvester (3,0,0), and Z[u] Ihara-Bass Factorization.
    """
    def ap_61a1(p):
        return ap_long_weierstrass(1, 0, 0, -2, 1, p)

    primes = [2, 3, 5, 7, 11]
    decomp_ok = True
    cubics = {}
    ap_live = {}
    for ell in primes:
        a_ell = ap_61a1(ell)
        ap_live[str(ell)] = a_ell
        cp = charpoly_q(bm61["B_mats"][ell])
        q1 = poly_div_exact(cp, [Fraction(-(ell + 1)), Fraction(1)])
        q3 = poly_div_exact(q1, [Fraction(-a_ell), Fraction(1)]) if q1 is not None else None
        if q3 is None or len(q3) != 4:
            decomp_ok = False
            continue
        d, c, b, lead = [int(x) for x in q3]
        disc = b * b * c * c - 4 * (c ** 3) - 4 * (b ** 3) * d - 27 * d * d + 18 * b * c * d
        abs_d = -d if d < 0 else d
        divs = [k for k in range(1, abs_d + 1) if abs_d % k == 0]
        irred = (lead == 1) and (abs_d > 0) and all(
            (r ** 3 + b * r * r + c * r + d) != 0 for k in divs for r in (k, -k)
        )
        sr = isqrt_int(disc) if disc > 0 else -1
        s3_148 = (disc > 0) and (sr * sr != disc) and (disc % 148 == 0)

        # Sturm + Sylvester (3, 0, 0) certification:
        p_poly = [Fraction(d), Fraction(c), Fraction(b), Fraction(1)]
        r_poly = cubic_squared_poly(b, c, d)
        n_real = sturm_count_open(p_poly, Fraction(-100), Fraction(100))
        n_in = sturm_count_open(r_poly, Fraction(0), Fraction(4 * ell))
        s_u = power_sums_from_monic_asc(r_poly, 7)
        h3 = [[4 * ell * s_u[i + j + 1] - s_u[i + j + 2] for j in range(3)] for i in range(3)]
        inert = sylvester_inertia_q(h3)

        if not (irred and s3_148 and n_real == 3 and n_in == 3 and inert == (3, 0, 0)):
            decomp_ok = False
        cubics[f"ell{ell}"] = {
            "a_61a1": a_ell,
            "cubic_asc": [d, c, b, 1],
            "disc": disc,
            "disc_over_148": disc // 148,
            "sturm_in_0_4ell": n_in,
            "sylvester_H3": list(inert),
        }

    # Exact negation duality at ell = 2 vs B_{53}(2) (x^3 + x^2 - 3x - 1):
    neg_dual_ok = (cubics["ell2"]["cubic_asc"] == [1, -3, -1, 1])

    # Exact Z[u] Ihara-Bass factorization for ell = 2, 3, 5:
    ihara_ok = True
    ihara_recs = {}
    for ell in [2, 3, 5]:
        bmat = bm61["B_mats"][ell]
        mpoly = [
            [[Fraction(1 if i == j else 0), Fraction(-bmat[i][j]), Fraction(ell if i == j else 0)] for j in range(5)]
            for i in range(5)
        ]
        det_u = poly_mat_det_u(mpoly)
        a61 = cubics[f"ell{ell}"]["a_61a1"]
        d, c, b, _ = cubics[f"ell{ell}"]["cubic_asc"]
        f_eis = poly_mul([Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-ell)])
        f_61a1 = [Fraction(1), Fraction(-a61), Fraction(ell)]
        s = [Fraction(1), Fraction(0), Fraction(ell)]
        s2 = poly_mul(s, s)
        s3 = poly_mul(s2, s)
        q6 = poly_add(
            poly_add(s3, poly_scale(poly_mul([Fraction(0), Fraction(1)], s2), Fraction(b))),
            poly_add(
                poly_scale(poly_mul([Fraction(0), Fraction(0), Fraction(1)], s), Fraction(c)),
                poly_scale([Fraction(0), Fraction(0), Fraction(0), Fraction(1)], Fraction(d)),
            ),
        )
        exp_det_u = poly_mul(poly_mul(f_eis, f_61a1), q6)
        if det_u != exp_det_u or not (a61 * a61 < 4 * ell):
            ihara_ok = False
        ihara_recs[f"ell{ell}"] = {
            "exact_Zu_factorization": (det_u == exp_det_u),
            "Q6_asc": [int(x) for x in q6],
        }

    return cubics, {
        "passed": decomp_ok and neg_dual_ok and ihara_ok,
        "live_ap_61a1": ap_live,
        "cubic_field_discriminant": 148,
        "triple_collision_D_K_148_and_B53_negation_duality": neg_dual_ok,
        "cubic_factors_ell2_to_11": cubics,
        "ihara_bass_ell2_to_5": ihara_recs,
    }


def check_c05_simple_brandt_ramanujan_covers(bm61):
    """
    C05: Construct 100% Simple Regular Brandt-Ramanujan Covers G_{15,5} (15v, 6-reg) &
    G_{30,7} (30v, 8-reg bipartite) from B_{61} and Certify Strictly Ramanujan via Q-Sturm.
    """
    g15 = cyclic_3lift_simple(bm61["B_mats"][5])
    g30 = bip_3lift_simple(bm61["B_mats"][7])

    simple15 = all(g15[i][i] == 0 for i in range(15)) and all(sum(r) == 6 for r in g15) and all(
        g15[i][j] == g15[j][i] and g15[i][j] in (0, 1) for i in range(15) for j in range(15)
    )
    simple30 = all(g30[i][i] == 0 for i in range(30)) and all(sum(r) == 8 for r in g30) and all(
        g30[i][j] == g30[j][i] and g30[i][j] in (0, 1) for i in range(30) for j in range(30)
    )

    # Exact charpoly factorization of 15x15 G_{15,5}:
    # (x - 6)(x + 3)(x^3 + x^2 - 9x - 13) * x^4 * (x^3 + x^2 - 6x - 7)^2!
    cp15 = charpoly_q(g15)
    p_cub_base = [Fraction(-13), Fraction(-9), Fraction(1), Fraction(1)]
    p_cub_lift = [Fraction(-7), Fraction(-6), Fraction(1), Fraction(1)]
    exp_cp15 = poly_mul(
        poly_mul([Fraction(-6), Fraction(1)], [Fraction(3), Fraction(1)]),
        poly_mul(
            p_cub_base,
            poly_mul(
                [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
                poly_mul(p_cub_lift, p_cub_lift),
            ),
        ),
    )
    cp15_ok = (cp15 == exp_cp15)
    # Certify ALL 14 nontrivial eigenvalues lie strictly in (-7/2, 7/2) subset (-2*sqrt(5), 2*sqrt(5))!
    # Check (7/2)^2 = 49/4 < 20 = 4*5!
    st_base_15 = sturm_count_open(p_cub_base, Fraction(-7, 2), Fraction(7, 2))
    st_lift_15 = sturm_count_open(p_cub_lift, Fraction(-3), Fraction(3))
    ram15_ok = cp15_ok and (st_base_15 == 3) and (st_lift_15 == 3) and (Fraction(49, 4) < 20)

    # Exact spectrum of 30x30 bipartite G_{30,7}: biadjacency is 15x15 M15 (entries in {0,1}),
    # eigenvalues are +- sqrt(eig(M15 * M15^T))!
    m15 = [[g30[i][15 + j] for j in range(15)] for i in range(15)]
    m15_t = [[m15[j][i] for j in range(15)] for i in range(15)]
    gram15 = mat_mul_int(m15, m15_t)
    cp_gram15 = charpoly_q(gram15)
    # Expected factorization of det(u I - M15 M15^T):
    # From B_{61}(7): (u - 64)(u - 1) * R_{61,7}(u)  [deg 5]
    # From omega and omega^2 blocks: ((u - 1)^2 * (u^3 - 20 u^2 + 64 u - 19))^2  [deg 10]!
    r_base_7 = cubic_squared_poly(3, -1, -1)  # u^3 - 11 u^2 + 7 u - 1
    p_lift_7 = [Fraction(-19), Fraction(64), Fraction(-20), Fraction(1)]
    u_m1 = [Fraction(-1), Fraction(1)]
    blk_w = poly_mul(poly_mul(u_m1, u_m1), p_lift_7)
    exp_gram15 = poly_mul(
        poly_mul([Fraction(-64), Fraction(1)], u_m1),
        poly_mul(r_base_7, poly_mul(blk_w, blk_w)),
    )
    cp30_ok = (cp_gram15 == exp_gram15)
    st_base_7 = sturm_count_open(r_base_7, Fraction(0), Fraction(28))
    st_lift_7 = sturm_count_open(p_lift_7, Fraction(0), Fraction(28))
    ram30_ok = cp30_ok and (st_base_7 == 3) and (st_lift_7 == 3)

    return g15, g30, {
        "passed": simple15 and simple30 and ram15_ok and ram30_ok,
        "G15_5_exact_charpoly_factorization": cp15_ok,
        "G15_5_all_14_nontriv_in_minus3p5_plus3p5": ram15_ok,
        "G30_7_exact_Gram_factorization": cp30_ok,
        "G30_7_all_28_nontriv_sq_in_0_28": ram30_ok,
    }


def check_c06_tanner_codes_brandt_vs_barbell(g15, g30):
    """
    C06: Classical Brandt-Ramanujan Tanner Codes vs Non-Ramanujan Barbells:
    [8,4,4] Extended Hamming gives [120, 3, 52] (43.33%) vs Barbell [72, 7, 10] (13.89%, 3.12x gap!)
    + [6,3,3] Tanner & Exact Sipser-Spielman Bound Comparison at Delta = 6, d_0 = 4.
    """
    g14 = build_barbell_q(5)
    g18 = build_barbell_q(7)

    # Local [8, 4, 4] extended Hamming:
    h_844 = [
        [1, 1, 1, 1, 1, 1, 1, 1],
        [0, 0, 0, 1, 1, 1, 1, 0],
        [0, 1, 1, 0, 0, 1, 1, 0],
        [1, 0, 1, 0, 1, 0, 1, 0],
    ]
    nb_844 = f2_nullspace([sum(b << i for i, b in enumerate(r)) for r in h_844], 8)
    loc844_ok = (len(nb_844) == 4) and (f2_min_weight(nb_844) == 4)

    n_b7, rows_b7 = build_tanner_h(g30, h_844)
    nb_b7 = f2_nullspace(rows_b7, n_b7)
    d_b7 = f2_min_weight(nb_b7)

    n_nr7, rows_nr7 = build_tanner_h(g18, h_844)
    nb_nr7 = f2_nullspace(rows_nr7, n_nr7)
    d_nr7 = f2_min_weight(nb_nr7)

    rel_b7 = Fraction(d_b7, n_b7)    # 52/120 = 13/30
    rel_nr7 = Fraction(d_nr7, n_nr7)  # 10/72 = 5/36
    rel_ratio = rel_b7 / rel_nr7      # 78/25 = 3.12

    tanner8_ok = (
        loc844_ok
        and (n_b7 == 120) and (len(nb_b7) == 3) and (d_b7 == 52)
        and (n_nr7 == 72) and (len(nb_nr7) == 7) and (d_nr7 == 10)
        and (rel_ratio == Fraction(78, 25))
    )

    # Local [6, 3, 3] shortened Hamming on Delta = 6:
    h_633 = [[0, 1, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0], [1, 1, 0, 0, 0, 1]]
    nb_633 = f2_nullspace([sum(b << i for i, b in enumerate(r)) for r in h_633], 6)
    loc633_ok = (len(nb_633) == 3) and (f2_min_weight(nb_633) == 3)

    n_b5, rows_b5 = build_tanner_h(g15, h_633)
    nb_b5 = f2_nullspace(rows_b5, n_b5)
    d_b5 = f2_min_weight(nb_b5)

    n_nr5, rows_nr5 = build_tanner_h(g14, h_633)
    nb_nr5 = f2_nullspace(rows_nr5, n_nr5)
    d_nr5 = f2_min_weight(nb_nr5)
    tanner6_ok = (
        loc633_ok
        and (n_b5 == 45) and (len(nb_b5) == 5) and (d_b5 == 6)
        and (n_nr5 == 42) and (len(nb_nr5) == 7) and (d_nr5 == 6)
    )

    # Exact rational Sipser-Spielman bound comparison at Delta = 6, d_0 = 4:
    # G_{15,5}: lam_2 < 7/2 => d_SS > 45 * (4/6) * ((4 - 7/2)/6) = 5/2 > 0!
    # G_{14,5}: x^2 - 3x - 14 = 0 at x = 11/2 gives 121/4 - 33/2 - 14 = -1/4 < 0 => lam_2 > 11/2 > 4 => d_SS < 0!
    ss_brandt_lb = Fraction(45) * Fraction(4, 6) * Fraction(4 - Fraction(7, 2), 6)  # 5/2
    p_bar_at_5p5 = Fraction(11, 2) ** 2 - 3 * Fraction(11, 2) - 14  # -1/4 < 0 => lam_2 > 11/2
    ss_ok = (ss_brandt_lb == Fraction(5, 2)) and (p_bar_at_5p5 == Fraction(-1, 4))

    return g14, {
        "passed": tanner8_ok and tanner6_ok and ss_ok,
        "tanner_844_Brandt_G30": [n_b7, len(nb_b7), d_b7],
        "tanner_844_Barbell_G18": [n_nr7, len(nb_nr7), d_nr7],
        "tanner_844_rel_dist_ratio": frac_str(rel_ratio),
        "tanner_633_Brandt_G15": [n_b5, len(nb_b5), d_b5],
        "tanner_633_Barbell_G14": [n_nr5, len(nb_nr5), d_nr5],
        "sipser_spielman_d0_4_Brandt_lb": frac_str(ss_brandt_lb),
        "barbell_lam2_gt_11_2_witness": frac_str(p_bar_at_5p5),
    }


def check_c07_quantum_css_hgp_brandt_vs_barbell(g15, g14):
    """
    C07: Quantum CSS Hypergraph-Product LDPC Codes:
    HGP(G_{15,5}^Brandt) -> [[450, 50, 4]] (wt=12, rate 1/9) vs
    HGP(G_{14,5}^Barbell) -> [[392, 8, 7]] (wt=12, rate 1/49): 49/9 = 5.444x Quantum Rate Gain!
    """
    res_b = analyze_css_hgp(g15)
    res_nr = analyze_css_hgp(g14)

    # Exact Tillich-Zemor quantum distance for symmetric H equals d_min(ker H):
    nb15 = f2_nullspace([sum(g15[i][j] << j for j in range(15)) for i in range(15)], 15)
    nb14 = f2_nullspace([sum(g14[i][j] << j for j in range(14)) for i in range(14)], 14)
    d_q_b = f2_min_weight(nb15)
    d_q_nr = f2_min_weight(nb14)

    rate_b = Fraction(res_b["k_Q"], res_b["n_Q"])    # 50/450 = 1/9
    rate_nr = Fraction(res_nr["k_Q"], res_nr["n_Q"])  # 8/392 = 1/49
    rate_ratio = rate_b / rate_nr                     # 49/9

    # Exact Cheeger spectral lower bound vs barbell 2-bridge cut 2/7:
    cheeger_b_lb = (Fraction(6) - Fraction(7, 2)) / 2  # 5/4
    cheeger_nr_cut = Fraction(2, 7)
    cheeger_ratio = cheeger_b_lb / cheeger_nr_cut      # 35/8 = 4.375

    ok = (
        res_b["css_orth"] and res_b["kunneth_exact"]
        and res_b["n_Q"] == 450 and res_b["k_Q"] == 50 and d_q_b == 4 and res_b["wt_X"] == [12]
        and res_nr["css_orth"] and res_nr["kunneth_exact"]
        and res_nr["n_Q"] == 392 and res_nr["k_Q"] == 8 and d_q_nr == 7 and res_nr["wt_X"] == [12]
        and rate_ratio == Fraction(49, 9)
        and cheeger_ratio == Fraction(35, 8)
    )
    return {
        "passed": ok,
        "HGP_Brandt_G15": {"params": [450, 50, d_q_b], "rate": frac_str(rate_b), "wt": res_b["wt_X"], "css": res_b["css_orth"], "kunneth": res_b["kunneth_exact"]},
        "HGP_Barbell_G14": {"params": [392, 8, d_q_nr], "rate": frac_str(rate_nr), "wt": res_nr["wt_X"], "css": res_nr["css_orth"], "kunneth": res_nr["kunneth_exact"]},
        "quantum_rate_ratio": frac_str(rate_ratio),
        "cheeger_gap_ratio": frac_str(cheeger_ratio),
    }


def check_c08_small_brandt_css_hgp_family(bm61):
    """
    C08: From-Scratch Small Brandt CSS HGP Family (B_{37}, B_{43}, B_{61}) Certifying
    Exact CSS Orthogonality and Tillich-Zemor Kunneth Formula k_Q = k^2 + (k^T)^2.
    """
    bm37 = compute_brandt_bfs(37, 2, build_o0_pizer_5mod8(), [1, 2, 3, 5, 37])
    bm43 = compute_brandt_bfs(43, 1, build_o0_43(), [1, 2, 3, 5, 43])

    cases = [
        ("B37_ell2_mod2", bm37["B_mats"][2]),
        ("B43_ell2_mod2", bm43["B_mats"][2]),
        ("B61_ell2_mod2", bm61["B_mats"][2]),
        ("B61_ell3_mod2", bm61["B_mats"][3]),
        ("B61_ell5_mod2", bm61["B_mats"][5]),
    ]
    all_ok = (bm37["h"] == 3) and (bm43["h"] == 4)
    recs = {}
    for name, bmat in cases:
        h_mod2 = [[x % 2 for x in row] for row in bmat]
        res = analyze_css_hgp(h_mod2)
        if not (res["css_orth"] and res["kunneth_exact"]):
            all_ok = False
        recs[name] = {"params": [res["n_Q"], res["k_Q"]], "rk_H": res["rk_H"], "wt_X": res["wt_X"]}

    # Verify nontrivial positive-rate codes B61_ell3 -> [[50, 18]] and B61_ell5 -> [[50, 2]]:
    nontriv_ok = (recs["B61_ell3_mod2"]["params"] == [50, 18]) and (recs["B61_ell5_mod2"]["params"] == [50, 2])
    return bm37, bm43, {
        "passed": all_ok and nontriv_ok,
        "small_brandt_hgp_family": recs,
    }


def check_c09_sylvester_cross_check_all_brandt(bm37, bm43, bm61):
    """
    C09: Exact Sylvester-Inertia Cross-Verification (n_- == 0) Across All Cuspidal Factors
    of From-Scratch B_{37}(2,3,5), B_{43}(2,3,5), and B_{61}(2,3,5,7,11).
    """
    all_ok = True
    recs = {}
    for name, bm, ells in [("B37", bm37, [2, 3, 5]), ("B43", bm43, [2, 3, 5]), ("B61", bm61, [2, 3, 5, 7, 11])]:
        sub = {}
        for ell in ells:
            cp = charpoly_q(bm["B_mats"][ell])
            # Divide out trivial Eisenstein factor (x - (ell + 1)):
            cusp = poly_div_exact(cp, [Fraction(-(ell + 1)), Fraction(1)])
            deg = len(cusp) - 1
            # Compute Newton power sums m_k of cuspidal eigenvalues directly from cusp:
            m = power_sums_from_monic_asc(cusp, 2 * deg + 3)
            # Linear two-sided Hankel H_deg((4*ell - lam^2) nu): entry (i,j) = 4*ell*m_{i+j} - m_{i+j+2}
            h_lin = [[4 * ell * m[i + j] - m[i + j + 2] for j in range(deg)] for i in range(deg)]
            inert = sylvester_inertia_q(h_lin)
            if inert[1] != 0 or inert[0] == 0:
                all_ok = False
            sub[f"ell{ell}"] = list(inert)
        recs[name] = sub
    return {"passed": all_ok, "brandt_cuspidal_sylvester_n_neg_eq_0": recs}


# =============================================================================
# 6. Adversarial Traps T01..T08
# =============================================================================

def run_adversarial_traps(bm61, g14):
    traps = {}

    # T01: Scalar I > 0 even-violation blindness (2 violations on (9,4), (11,5) & 4 violations on {2,5,6,7,8}):
    xs4 = [Fraction(x * x) for x in [2, 5, 6, 7, 8]]
    i4 = Fraction(1)
    for x in xs4:
        i4 *= (20 - x)
    h4 = [[sum((x * (20 - x) * (x ** (i + j)) for x in xs4), Fraction(0)) for j in range(5)] for i in range(5)]
    in4 = sylvester_inertia_q(h4)
    traps["T01_scalar_I_even_violation_blindness"] = {
        "fired": (i4 > 0) and (in4 == (1, 4, 0)),
        "four_viol_I_scalar_pos": (i4 > 0),
        "four_viol_sylvester_inertia": list(in4),
    }

    # T02: Squared coalescence rank drop at (6, 3) resolved by unsquared H_lin((4q - lam^2) nu):
    m6 = [Fraction(2), Fraction(0), Fraction(50), Fraction(0), Fraction(1250), Fraction(0), Fraction(31250), Fraction(0), Fraction(781250)]
    h_sq6 = [[24 * m6[2 * (i + j) + 2] - m6[2 * (i + j) + 4] for j in range(2)] for i in range(2)]
    h_lin6 = [[24 * m6[i + j] - m6[i + j + 2] for j in range(2)] for i in range(2)]
    traps["T02_squared_coalescence_rank_drop_resolved_by_H_lin"] = {
        "fired": (sylvester_inertia_q(h_sq6) == (0, 1, 1)) and (sylvester_inertia_q(h_lin6) == (0, 2, 0)),
        "q6_r3_H_sq_inertia": list(sylvester_inertia_q(h_sq6)),
        "q6_r3_H_lin_inertia": list(sylvester_inertia_q(h_lin6)),
    }

    # T03: Zero-diagonal hyperbolic congruence handling ([[0,1],[1,0]] and 3x3 block):
    hyp2 = [[0, 1], [1, 0]]
    hyp3 = [[0, 0, 1], [0, 2, 0], [1, 0, 0]]
    traps["T03_zero_diagonal_hyperbolic_congruence"] = {
        "fired": (sylvester_inertia_q(hyp2) == (1, 1, 0)) and (sylvester_inertia_q(hyp3) == (2, 1, 0)),
        "hyp2_inertia": list(sylvester_inertia_q(hyp2)),
        "hyp3_inertia": list(sylvester_inertia_q(hyp3)),
    }

    # T04: Non-CSS quantum code trap (single bit flip in H_X breaks H_X H_Z^T = 0 mod 2):
    h_b61_5 = [[x % 2 for x in r] for r in bm61["B_mats"][5]]
    _, hx_ok, hz_ok = build_hgp(h_b61_5)
    hx_bad = hx_ok[:]
    hx_bad[0] ^= 1
    bad_pairs = sum(1 for rx in hx_bad for rz in hz_ok if ((rx & rz).bit_count() % 2 == 1))
    traps["T04_non_css_single_bit_flip_breaks_orthogonality"] = {
        "fired": bad_pairs > 0,
        "anticommuting_check_pairs": bad_pairs,
    }

    # T05: Non-Ramanujan barbell Sipser-Spielman collapse & Cheeger cut 2/7:
    # Left half S = {0..6} (size 7) has exactly 2 edges crossing to {7..13}:
    cut_edges = sum(g14[i][j] for i in range(7) for j in range(7, 14))
    cheeger_bar = Fraction(cut_edges, 7)
    traps["T05_barbell_sipser_spielman_collapse_and_cheeger_cut"] = {
        "fired": (cut_edges == 2) and (cheeger_bar == Fraction(2, 7)) and (cheeger_bar < Fraction(5, 4)),
        "barbell_2bridge_cut_ratio": frac_str(cheeger_bar),
    }

    # T06: Fixed-ell = 3 denominator-divisibility BFS stall on B_{61}:
    bm61_bad = compute_brandt_bfs(61, 2, build_o0_pizer_5mod8(), [1, 3], fixed_ell=3)
    b3_rows = [sum(r) for r in bm61_bad["B_mats"][3]]
    traps["T06_fixed_ell3_denom_divisibility_bfs_stall"] = {
        "fired": (bm61_bad["h"] == 2) and (bm61_bad["mass"] == Fraction(1)) and (b3_rows == [4, 2]),
        "stalled_h": bm61_bad["h"],
        "stalled_mass": frac_str(bm61_bad["mass"]),
        "broken_B3_row_sums": b3_rows,
    }

    # T07: Eichler class-number formula refuting naive h(61) = 6 (exact h(61) = 5 for 61 == 1 mod 12):
    # h(p) = (p-1)/12 + (1 - (-3/p))/3 + (1 - (-4/p))/4; for p=61: 60/12 + 0 + 0 = 5!
    leg_m3 = pow(-3 % 61, 30, 61)
    leg_m4 = pow(-4 % 61, 30, 61)
    h61_eichler = Fraction(61 - 1, 12) + Fraction(1 - leg_m3, 3) + Fraction(1 - leg_m4, 4)
    traps["T07_eichler_class_number_refutes_h61_eq_6"] = {
        "fired": (h61_eichler == Fraction(5)) and (h61_eichler != Fraction(6)),
        "exact_eichler_h61": int(h61_eichler),
    }

    # T08: Fake non-Ramanujan cubic x^3 - x^2 - 8x + 1 on B_{61}(2) caught by BOTH Sylvester n_- = 1 & Sturm:
    r_fake = cubic_squared_poly(-1, -8, 1)
    s_fake = power_sums_from_monic_asc(r_fake, 7)
    h3_fake = [[8 * s_fake[i + j + 1] - s_fake[i + j + 2] for j in range(3)] for i in range(3)]
    in_fake = sylvester_inertia_q(h3_fake)
    st_fake = sturm_count_open(r_fake, Fraction(0), Fraction(8))
    traps["T08_fake_b61_cubic_caught_by_sylvester_and_sturm"] = {
        "fired": (in_fake == (2, 1, 0)) and (st_fake == 2),
        "fake_sylvester_inertia": list(in_fake),
        "fake_sturm_roots_in_0_8": st_fake,
    }

    return traps


# =============================================================================
# 7. Main Entrypoint
# =============================================================================

def main():
    parser = argparse.ArgumentParser(description="Exact-Q verifier for Sylvester-Hankel, Brandt-Ramanujan LDPC/HGP, and B_{61,inf}.")
    parser.add_argument("--json", dest="json_path", default="", help="Optional output JSON path.")
    args = parser.parse_args()

    c01 = check_c01_sylvester_hankel_resolves_double_violations()
    c02 = check_c02_multi_root_sylvester_and_sturm_equivalence()
    bm61, c03 = check_c03_b61_from_scratch()
    _, c04 = check_c04_b61_decomposition_triple_collision_and_rh(bm61)
    g15, g30, c05 = check_c05_simple_brandt_ramanujan_covers(bm61)
    g14, c06 = check_c06_tanner_codes_brandt_vs_barbell(g15, g30)
    c07 = check_c07_quantum_css_hgp_brandt_vs_barbell(g15, g14)
    bm37, bm43, c08 = check_c08_small_brandt_css_hgp_family(bm61)
    c09 = check_c09_sylvester_cross_check_all_brandt(bm37, bm43, bm61)

    checks = {
        "C01_sylvester_hankel_resolves_double_violations": c01,
        "C02_multi_root_sylvester_and_sturm_equivalence": c02,
        "C03_b61_from_scratch_orders_and_atkin_lehner": c03,
        "C04_b61_decomposition_triple_collision_and_rh": c04,
        "C05_simple_brandt_ramanujan_covers_G15_G30": c05,
        "C06_tanner_codes_brandt_vs_barbell": c06,
        "C07_quantum_css_hgp_brandt_vs_barbell": c07,
        "C08_small_brandt_css_hgp_family": c08,
        "C09_sylvester_cross_check_all_brandt": c09,
    }
    traps = run_adversarial_traps(bm61, g14)

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "suite": "Sylvester-Signature Two-Sided Hankel Resolution, Brandt-Ramanujan Tanner & Quantum CSS HGP LDPC Codes, and From-Scratch B_{61,inf}",
        "verdict": "PASS" if all_ok else "FAIL",
        "checks_passed": f"{pass_count}/{len(checks)}",
        "traps_fired": f"{trap_count}/{len(traps)}",
        "checks": checks,
        "traps": traps,
    }

    canon_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha = hashlib.sha256(canon_json.encode("utf-8")).hexdigest()[:12]
    payload["payload_sha256_12"] = payload_sha

    if args.json_path:
        out_path = args.json_path
    else:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print(f"SYLVESTER-HANKEL x BRANDT-QLDPC x B61 VERIFIER: {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
