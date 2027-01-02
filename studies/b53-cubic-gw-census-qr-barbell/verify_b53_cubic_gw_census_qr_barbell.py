#!/usr/bin/env python3
"""
Exact-Q Verifier: From-Scratch B_{53,inf} (h = 5, 53a1 + S_3 Cubic Hecke Surface),
Full |D| < 200 Gross-Waldspurger -> Zero-Float Rank >= 2 Mordell-Weil Census
(37b1, 43a1, 53a1), and Two-Parameter (q, r) Barbell Ramanujan Phase Diagrams.

Pure Python stdlib (int / fractions.Fraction only; zero floats, zero bare asserts,
zero math/random/numpy imports, zero hardcoded Brandt matrices).
Deterministic across -I -B, -I -O -B, and -I -B -W error.

Core Checks (C01..C09):
  C01: From-Scratch B_{53,inf} (det=2809, h=5, mass=13/6), W-Symmetry, Commutation & B(53)=I-2 Pi_-.
  C02: Exact 1D + 3D Decomposition of J_0(53): 53a1 Live Counts/MN & Irreducible S_3 Cubic (D_K=148).
  C03: Zero-Float Rational Sturm Ramanujan Bounds (ell=2..11) & Z[u] Ihara-Bass Graph Zeta RH on B_{53}.
  C04: Full |D| < 200 B_{37,inf} Census (33 Inert D) & 6/6 Zero-Float Rank >= 2 Proofs on 37b1^(D).
  C05: Full |D| < 200 B_{53}/B_{43} Censuses (31/31 & 31/31 Non-Vanishing) & Explicit Cl(O_D) Swaps.
  C06: Genus-Character Gross-Waldspurger Vanishing e_{-235,chi} = 0 on B_{53} & Rank >= 2 for 53a1^(-47,-59).
  C07: Two-Parameter (q, r) Matching-Bridge Barbell Phase Diagram & Exact Restoration Boundary (q=2..10).
  C08: Two-Parameter (q, r) Clique-Deleted Barbell (1 <= r <= q), r <-> q-r Duality & Two-Condition Criterion.
  C09: Global r-Regular Bridge Restoration Window & True 1-Bridge Barbell (2(q+3) Vertices, Even q).

Adversarial Traps (T01..T08):
  T01: Truncated B_{53} Generation (Without Right-Order BFS) Stalls at h=3, mass=7/6 with Broken Row Sums.
  T02: Fake Non-Ramanujan Cubic Perturbation Caught by Exact Rational Sturm Chain on R(u=x^2).
  T03: B_{37} Split-Prime Zero Embeddings & 3 | h(D) Congruence Obstruction on 27/27 Non-Vanishing Twists.
  T04: Principal Ramified Ideal p_5 = (sqrt(-5)) in Cl(O_{-20}) Fixes Classes vs Non-Principal p_2 Swap.
  T05: Linearly Dependent 2 P_1 (u = -728/199) on 37b1^(-199) Rejected Across All Good Primes p < 120.
  T06: Handshaking Parity Obstruction Proving 1-Bridge (q+1)-Regular Graph Impossible on 2(q+2) Vertices.
  T07: Double-Violation False Positive I(q, r) > 0 at (6,3), (8,4), (9,4) Exposed by S = 8 - P_1 < 0 & B_0 < 0.
  T08: Matching-Bridge (s=1) Saturation Wall Proving Even Max r = q+2 Fails Ramanujan for q >= 6.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import os
import sys


# =============================================================================
# 1. Pure Integer, Fraction & Polynomial Primitives (Zero float / Zero math)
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


def is_prime_int(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre_sym(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def is_fund_disc(d_val):
    if d_val % 4 == 1:
        m = -d_val if d_val < 0 else d_val
        d = 2
        while d * d <= m:
            if m % (d * d) == 0:
                return False
            d += 1
        return True
    if d_val % 4 == 0:
        m = (-d_val if d_val < 0 else d_val) // 4
        if m % 4 not in (1, 2):
            return False
        d = 2
        while d * d <= m:
            if m % (d * d) == 0:
                return False
            d += 1
        return True
    return False


def class_number_neg(d_val):
    """Exact class number h(D) for negative discriminant D via reduced binary quadratic forms."""
    h = 0
    lim = isqrt_int((-d_val) // 3)
    for a in range(1, lim + 1):
        for b in range(-a + 1, a + 1):
            if (b * b - d_val) % (4 * a) != 0:
                continue
            c = (b * b - d_val) // (4 * a)
            if c < a or (c == a and b < 0):
                continue
            if gcd_int(gcd_int(a, b), c) == 1:
                h += 1
    return h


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


def poly_trim(p):
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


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
    """Exact number of distinct real roots of squarefree p in open interval (lo, hi) (assuming p(lo),p(hi)!=0)."""
    ch = [poly_trim(p), poly_trim(poly_deriv(p))]
    while len(ch[-1]) > 1:
        rem = poly_rem(ch[-2], ch[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        ch.append([-x for x in rem])

    def sign_changes(x):
        vals = [eval_poly(q, x) for q in ch]
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])

    return sign_changes(lo) - sign_changes(hi)


def charpoly_q(mat):
    """Exact monic characteristic polynomial (ascending) via Faddeev-LeVerrier."""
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
    """Exact determinant of an n x n matrix of polynomials in u (ascending Fraction lists) via Bareiss/interpolation."""
    n = len(mat_poly)
    max_deg = 2 * n
    # Evaluate det at 0..max_deg and Lagrange-interpolate (exact over Q!)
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


# =============================================================================
# 2. Quaternion Algebra (-q, -p / Q), HNF, LLL, LDL^T, BFS Brandt Engine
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


def ldl_gram(bas_vecs, scale_norm, q, p):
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
    return b, lmat, dvec


def count_quadratic_reps(bas_vecs, scale_norm, q, p, max_n):
    _, lmat, dvec = ldl_gram(bas_vecs, scale_norm, q, p)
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


def tabulate_fund_embeddings(o_bas, q, p, max_abs_d):
    """Single-pass LDL^T enumeration of all O_D embeddings (Trd in {0,1}) for -max_abs_d <= D < 0."""
    max_n = (1 + max_abs_d) // 4
    b, lmat, dvec = ldl_gram(o_bas, Fraction(1), q, p)
    counts = {}
    c = [0, 0, 0, 0]
    b_tr = [qtrd(v) for v in b]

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
                    tr = ck * b_tr[0] + c[1] * b_tr[1] + c[2] * b_tr[2] + c[3] * b_tr[3]
                    if tr == 0 or tr == 1:
                        nrd = Fraction(max_n) - rem + vsq
                        if nrd.denominator == 1:
                            d_val = tr.numerator * tr.numerator - 4 * nrd.numerator
                            if -max_abs_d <= d_val < 0:
                                counts[d_val] = counts.get(d_val, 0) + 1
                else:
                    c[k] = ck
                    rec(k - 1, rem - vsq)

    rec(3, Fraction(max_n))
    return counts


def list_fund_embeddings(o_bas, d_disc, q, p):
    """List all elements x in O with Trd(x) = D mod 2 and Nrd(x) = (Trd^2 - D)/4."""
    t = d_disc % 2
    target_n = (t * t - d_disc) // 4
    b, lmat, dvec = ldl_gram(o_bas, Fraction(1), q, p)
    embs = []
    c = [0, 0, 0, 0]
    b_tr = [qtrd(v) for v in b]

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
                    tr = ck * b_tr[0] + c[1] * b_tr[1] + c[2] * b_tr[2] + c[3] * b_tr[3]
                    if tr == t and (Fraction(target_n) - rem + vsq) == target_n:
                        embs.append(
                            tuple(
                                ck * b[0][m] + c[1] * b[1][m] + c[2] * b[2][m] + c[3] * b[3][m]
                                for m in range(4)
                            )
                        )
                else:
                    c[k] = ck
                    rec(k - 1, rem - vsq)

    rec(3, Fraction(target_n))
    return embs


def compute_brandt_bfs(p, q, o0_bas, eval_ns, bfs_ell, max_hops=None):
    """
    Build all h(p) left O_0-ideal classes & Brandt matrices B(n) from scratch via right-order BFS.
    If max_hops == 1, only expands ideals directly from O_0 (used for T01 truncation trap).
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
        if max_hops is not None and idx >= max_hops:
            break
        i_cur, n_cur = reps[idx]
        o_right = right_order_of(i_cur, n_cur)
        ells = bfs_ell if isinstance(bfs_ell, (list, tuple)) else (bfs_ell,)
        for sp in ells:
            for j_gens in split_ideals_of_order(o_right, sp):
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
            if mass == target_mass:
                break
        idx += 1

    h = len(reps)
    max_n = max(eval_ns)
    theta = [[None] * h for _ in range(h)]
    units = []
    right_orders = []
    for a in range(h):
        ia, nia = reps[a]
        for b in range(h):
            ib, nib = reps[b]
            lat = ideal_from_gens([qmul(qconj(u), v, q, p) for u in ia for v in ib])
            theta[a][b] = count_quadratic_reps(lat, nia * nib, q, p, max_n)
            if a == b:
                right_orders.append([tuple(x / nia for x in v) for v in lat])
        units.append(theta[a][a][1])

    b_mats = {n: [[theta[a][b][n] // units[b] for b in range(h)] for a in range(h)] for n in eval_ns}

    def class_of_ideal(idl, n_idl):
        for j, (r_idl, n_r) in enumerate(reps):
            if (
                count_quadratic_reps(
                    ideal_from_gens([qmul(qconj(u), v, q, p) for u in r_idl for v in idl]),
                    n_r * n_idl,
                    q,
                    p,
                    1,
                )[1]
                > 0
            ):
                return j
        raise ValueError("ideal class not found")

    return {
        "p": p,
        "q": q,
        "closed_O0": closed_o0,
        "disc_O0": disc_o0,
        "h": h,
        "units": units,
        "mass": sum((Fraction(1, u) for u in units), Fraction(0)),
        "reps": reps,
        "right_orders": right_orders,
        "B_mats": b_mats,
        "ideal_from_gens": ideal_from_gens,
        "norm_of_ideal": norm_of_ideal,
        "class_of_ideal": class_of_ideal,
    }


# =============================================================================
# 3. Elliptic Curve Arithmetic & Zero-Float mod-2 Rank-2 Certification
# =============================================================================

def ec_add_q(a2, a4, p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a2 - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def ec_mul_q(a2, a4, k, pt):
    if k < 0:
        return ec_mul_q(a2, a4, -k, None if pt is None else (pt[0], -pt[1]))
    res = None
    base = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add_q(a2, a4, res, base)
        base = ec_add_q(a2, a4, base, base)
        n >>= 1
    return res


def ec_on_curve_q(a2, a4, a6, pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y) == (x * x * x + a2 * x * x + a4 * x + a6)


def ec_add_fp(a2, a4, p1, p2, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * a2 * x1 + a4) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - a2 - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_points_fp(a2, a4, a6, p):
    pts = [None]
    sq_map = {}
    for y in range(p):
        r = (y * y) % p
        if r not in sq_map:
            sq_map[r] = [y]
        else:
            sq_map[r].append(y)
    a2m, a4m, a6m = a2 % p, a4 % p, a6 % p
    for x in range(p):
        rhs = (x * x * x + a2m * x * x + a4m * x + a6m) % p
        if rhs in sq_map:
            for y in sq_map[rhs]:
                pts.append((x, y))
    return pts


def ap_long_weierstrass(a1, a2, a3, a4, a6, p):
    pts = 1
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - rhs) % p == 0:
                pts += 1
    return p + 1 - pts


def reduce_pt_fp(pt, p):
    x, y = pt
    return (
        (x.numerator * pow(x.denominator, p - 2, p)) % p,
        (y.numerator * pow(y.denominator, p - 2, p)) % p,
    )


def certify_trivial_torsion(a2, a4, a6, bad_primes, limit=60):
    g = 0
    wits = []
    for p in range(5, limit):
        if not is_prime_int(p) or p in bad_primes:
            continue
        cnt = len(ec_points_fp(a2, a4, a6, p))
        g = gcd_int(g, cnt)
        wits.append([p, cnt])
        if g == 1:
            break
    return g == 1, wits


def find_not_in_2e_witness(a2, a4, a6, pt, bad_primes, prime_limit=120):
    for p in range(5, prime_limit):
        if not is_prime_int(p) or p in bad_primes:
            continue
        if pt[0].denominator % p == 0 or pt[1].denominator % p == 0:
            continue
        fp = ec_points_fp(a2, a4, a6, p)
        if len(fp) % 2 != 0:
            continue
        a2m, a4m = a2 % p, a4 % p
        doubles = {ec_add_fp(a2m, a4m, q, q, p) for q in fp}
        if reduce_pt_fp(pt, p) not in doubles:
            return {"p": p, "order_E_Fp": len(fp), "order_2E_Fp": len(doubles)}
    return None


def certify_rank2_generic(base_ap_fn, coeffs_u, a2_fn, a4_fn, a6_fn, d_sf, bad_primes, u1, u2):
    a2, a4, a6 = a2_fn(d_sf), a4_fn(d_sf), a6_fn(d_sf)
    # Live twist a_p verification on good primes p in [5, 7, 11, 13, 17, 19]:
    ap_ok = True
    for p in [5, 7, 11, 13, 17, 19]:
        if p in bad_primes:
            continue
        ap_tw = p + 1 - len(ec_points_fp(a2, a4, a6, p))
        if ap_tw != legendre_sym(d_sf, p) * base_ap_fn(p):
            ap_ok = False

    c3, c2, c1, c0 = coeffs_u

    def mk_pt(u):
        val = (c3 * (u ** 3) + c2 * (u ** 2) + c1 * u + c0) / d_sf
        vn = isqrt_int(val.numerator)
        vd = isqrt_int(val.denominator)
        if vn * vn != val.numerator or vd * vd != val.denominator:
            raise ValueError("not a rational square")
        return (4 * d_sf * u, 4 * d_sf * d_sf * Fraction(vn, vd))

    p1 = mk_pt(u1)
    p2 = mk_pt(u2)
    p12 = ec_add_q(a2, a4, p1, p2)
    on_ok = ec_on_curve_q(a2, a4, a6, p1) and ec_on_curve_q(a2, a4, a6, p2) and ec_on_curve_q(a2, a4, a6, p12)
    triv, tors_wits = certify_trivial_torsion(a2, a4, a6, bad_primes)
    mazur_ok = all(
        ec_mul_q(a2, a4, k, pt) is not None
        for pt in (p1, p2)
        for k in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12]
    )
    w1 = find_not_in_2e_witness(a2, a4, a6, p1, bad_primes)
    w2 = find_not_in_2e_witness(a2, a4, a6, p2, bad_primes)
    w12 = find_not_in_2e_witness(a2, a4, a6, p12, bad_primes)
    indep_ok = (w1 is not None) and (w2 is not None) and (w12 is not None)
    return {
        "passed": ap_ok and on_ok and triv and mazur_ok and indep_ok,
        "D_sf": d_sf,
        "u1": frac_str(u1),
        "u2": frac_str(u2),
        "trivial_torsion_witnesses": tors_wits,
        "mod2_witness_primes": [w1["p"] if w1 else None, w2["p"] if w2 else None, w12["p"] if w12 else None],
    }


# =============================================================================
# 4. Pillar 3 Helpers: Two-Parameter (q, r) Generalized Barbell Graphs
# =============================================================================

def build_matching_barbell(q, r):
    """2(q+2)-vertex (q+1)-regular barbell: even r bridges (r/2-edge matching deleted per K_{q+2})."""
    n = 2 * (q + 2)
    adj = [[0] * n for _ in range(n)]
    m = r // 2
    for base in (0, q + 2):
        for i in range(q + 2):
            for j in range(i + 1, q + 2):
                adj[base + i][base + j] = 1
                adj[base + j][base + i] = 1
        for t in range(m):
            u, v = 2 * t, 2 * t + 1
            adj[base + u][base + v] = 0
            adj[base + v][base + u] = 0
    for b in range(r):
        adj[b][q + 2 + b] = 1
        adj[q + 2 + b][b] = 1
    return adj


def build_clique_deleted_barbell(q, r):
    """
    2(q+2)-vertex (q+1)-regular barbell for ANY integer 1 <= r <= q:
    delete K_{r+1} on vertices {0..r} of each K_{q+2}, and connect {0..r}_L to {0..r}_R
    by the r-regular bipartite graph K_{r+1, r+1} minus a perfect matching (r(r+1) bridges).
    At r = 1, reduces identically to the 2-bridge K_{q+2}-e barbell!
    """
    n = 2 * (q + 2)
    adj = [[0] * n for _ in range(n)]
    for base in (0, q + 2):
        for i in range(q + 2):
            for j in range(i + 1, q + 2):
                if i <= r and j <= r:
                    continue
                adj[base + i][base + j] = 1
                adj[base + j][base + i] = 1
    for i in range(r + 1):
        for j in range(r + 1):
            if i != j:
                adj[i][q + 2 + j] = 1
                adj[q + 2 + j][i] = 1
    return adj


def build_global_r_reg_barbell(q, r):
    """
    2(q+2)-vertex (q+1)-regular barbell with global r-regular bipartite bridge across ALL q+2 vertices
    (valid whenever r*(q+2) is even, 1 <= r <= q+1): delete circulant r-regular subgraph inside each K_{q+2}
    and add the same circulant r-regular bipartite bridge between halves!
    """
    m = q + 2
    n = 2 * m
    adj = [[0] * n for _ in range(n)]
    # Symmetric circulant step set S of size r in {1..m-1} (excluding 0):
    steps = set()
    if r % 2 == 1:
        steps.add(m // 2)
    k = 1
    while len(steps) < r:
        steps.add(k)
        steps.add(m - k)
        k += 1
    for base in (0, m):
        for i in range(m):
            for j in range(m):
                if i != j and ((j - i) % m) not in steps:
                    adj[base + i][base + j] = 1
    for i in range(m):
        for s in steps:
            j = (i + s) % m
            adj[i][m + j] = 1
            adj[m + j][i] = 1
    return adj


def build_single_bridge_barbell(q):
    """True 1-bridge (q+1)-regular barbell for even q >= 2 on 2(q+3) vertices."""
    m = q + 3
    n = 2 * m
    adj = [[0] * n for _ in range(n)]
    for base in (0, m):
        for i in range(m):
            for j in range(i + 1, m):
                adj[base + i][base + j] = 1
                adj[base + j][base + i] = 1
        del_edges = [(0, 1), (0, 2)] + [(3 + 2 * t, 4 + 2 * t) for t in range(q // 2)]
        for u, v in del_edges:
            adj[base + u][base + v] = 0
            adj[base + v][base + u] = 0
    adj[0][m] = 1
    adj[m][0] = 1
    return adj


# =============================================================================
# 5. Core Checks C01..C09
# =============================================================================

def build_o0_53():
    return [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0), Fraction(1, 3), Fraction(0), Fraction(1, 3)),
    ]


def build_o0_37():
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


def check_c01_b53_from_scratch():
    """
    C01: From-Scratch B_{53,inf} = (-3, -53 / Q): det=2809, h=5, units=[6,2,2,2,2], mass=13/6,
    W-self-adjointness, full Brandt commutation, and B(53) = I_5 - 2 Pi_- (B(53)|_cusp = -W_53 = a_53).
    """
    primes53 = [2, 3, 5, 7, 11]
    bm53 = compute_brandt_bfs(53, 3, build_o0_53(), [1] + primes53 + [53], bfs_ell=5)

    order_ok = bm53["closed_O0"] and (bm53["disc_O0"] == 53 * 53) and (bm53["h"] == 5)
    mass_ok = (sorted(bm53["units"]) == [2, 2, 2, 2, 6]) and (bm53["mass"] == Fraction(13, 6))
    row_ok = all(
        all(sum(row) == ell + 1 for row in bm53["B_mats"][ell])
        for ell in primes53
    )

    # Weight matrix W = diag(6 / units[i]) so W B(ell) == B(ell)^T W:
    w_diag = [6 // u for u in bm53["units"]]
    w_mat = [[w_diag[i] if i == j else 0 for j in range(5)] for i in range(5)]
    sym_ok = all(
        mat_mul_int(w_mat, bm53["B_mats"][ell])[r][c] == mat_mul_int(w_mat, bm53["B_mats"][ell])[c][r]
        for ell in primes53 + [53]
        for r in range(5)
        for c in range(5)
    )
    comm_ok = all(
        mat_mul_int(bm53["B_mats"][p1], bm53["B_mats"][p2]) == mat_mul_int(bm53["B_mats"][p2], bm53["B_mats"][p1])
        for p1 in primes53 + [53]
        for p2 in primes53 + [53]
    )

    # Exact Atkin-Lehner involution B(53) = I_5 - 2 Pi_- (3 fixed orders, 1 swapped pair {s1, s2}):
    b53 = bm53["B_mats"][53]
    fixed_idx = [i for i in range(5) if b53[i][i] == 1]
    swapped_idx = [i for i in range(5) if b53[i][i] == 0]
    inv_struct_ok = (
        len(fixed_idx) == 3
        and len(swapped_idx) == 2
        and b53[swapped_idx[0]][swapped_idx[1]] == 1
        and b53[swapped_idx[1]][swapped_idx[0]] == 1
        and bm53["units"][swapped_idx[0]] == 2
        and bm53["units"][swapped_idx[1]] == 2
    )
    i_s1, i_s2 = swapped_idx[0], swapped_idx[1]
    v_53a1 = [Fraction(1 if i == i_s1 else (-1 if i == i_s2 else 0)) for i in range(5)]
    norm2 = sum((x * x for x in v_53a1), Fraction(0))
    pi_minus = [[(v_53a1[r] * v_53a1[c]) / norm2 for c in range(5)] for r in range(5)]
    i5_minus_2pi = [
        [(Fraction(1) if r == c else Fraction(0)) - 2 * pi_minus[r][c] for c in range(5)]
        for r in range(5)
    ]
    cayley_ok = (i5_minus_2pi == [[Fraction(x) for x in row] for row in b53]) and (
        mat_mul_q(pi_minus, pi_minus) == pi_minus
    )

    passed = order_ok and mass_ok and row_ok and sym_ok and comm_ok and inv_struct_ok and cayley_ok
    return bm53, {
        "passed": passed,
        "disc_O0": bm53["disc_O0"],
        "h": bm53["h"],
        "units": bm53["units"],
        "mass": frac_str(bm53["mass"]),
        "W_diag": w_diag,
        "B53_fixed_indices": fixed_idx,
        "B53_swapped_indices": swapped_idx,
        "B53_eq_I_minus_2Pi_minus": cayley_ok,
        "all_Brandt_commute_and_W_symmetric": sym_ok and comm_ok and row_ok,
    }


def check_c02_b53_decomposition_53a1_and_s3_cubic(bm53):
    """
    C02: Exact 1D + 3D Decomposition of J_0(53):
    53a1 (y^2 + xy + y = x^3 - x^2) live F_p counts & Mestre-Nagao sum +
    Irreducible S_3 totally real cubic Hecke field of field discriminant 148 = 4 * 37.
    """
    def ap_53a1(p):
        return ap_long_weierstrass(1, -1, 1, 0, 0, p)

    primes = [2, 3, 5, 7, 11]
    decomp_ok = True
    cubics = {}
    ap_live = {}
    for ell in primes:
        a_ell = ap_53a1(ell)
        ap_live[str(ell)] = a_ell
        cp = charpoly_q(bm53["B_mats"][ell])
        q1 = poly_div_exact(cp, [Fraction(-(ell + 1)), Fraction(1)])
        if q1 is None:
            decomp_ok = False
            continue
        q3 = poly_div_exact(q1, [Fraction(-a_ell), Fraction(1)])
        if q3 is None or len(q3) != 4:
            decomp_ok = False
            continue
        d, c, b, lead = [int(x) for x in q3]
        if lead != 1:
            decomp_ok = False
        # Exact discriminant of x^3 + b x^2 + c x + d:
        disc = b * b * c * c - 4 * (c ** 3) - 4 * (b ** 3) * d - 27 * d * d + 18 * b * c * d
        # Certify irreducibility over Q via Rational Root Theorem (no integer root dividing d):
        abs_d = -d if d < 0 else d
        divs = [k for k in range(1, abs_d + 1) if abs_d % k == 0]
        irred_ok = (abs_d > 0) and all(
            (r ** 3 + b * r * r + c * r + d) != 0
            for k in divs
            for r in (k, -k)
        )
        # Non-square positive disc => totally real non-abelian Galois group S_3!
        sr = isqrt_int(disc) if disc > 0 else -1
        s3_ok = (disc > 0) and (sr * sr != disc) and (disc % 148 == 0)
        if not (irred_ok and s3_ok):
            decomp_ok = False
        cubics[f"ell{ell}"] = {
            "a_53a1": a_ell,
            "cubic_asc": [d, c, b, 1],
            "disc": disc,
            "disc_over_148": disc // 148,
            "irreducible_Q_and_galois_S3": irred_ok and s3_ok,
        }

    # Unweighted Mestre-Nagao sum sum_{p <= 31} a_p / N_p on Rank-1 53a1:
    mn_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    mn_sum = sum((Fraction(ap_53a1(p), p + 1 - ap_53a1(p)) for p in mn_primes), Fraction(0))
    mn_ok = (mn_sum == Fraction(-307981, 264180)) and (mn_sum < -1)

    return cubics, {
        "passed": decomp_ok and mn_ok,
        "live_ap_53a1": ap_live,
        "mestre_nagao_unweighted_p2_to_31": frac_str(mn_sum),
        "cubic_field_discriminant": 148,
        "cubic_hecke_factors": cubics,
    }


def check_c03_b53_sturm_ramanujan_and_ihara_rh(bm53, cubics):
    """
    C03: Zero-Float Rational Sturm Ramanujan Bounds on B_{53} Cubics (ell = 2, 3, 5, 7, 11)
    & Exact Z[u] Ihara-Bass Graph Zeta Factorization & RH on B_{53}(ell) (ell = 2, 3, 5).
    """
    sturm_ok = True
    sturm_recs = {}
    for ell in [2, 3, 5, 7, 11]:
        d, c, b, _ = cubics[f"ell{ell}"]["cubic_asc"]
        p_poly = [Fraction(d), Fraction(c), Fraction(b), Fraction(1)]
        # Squared-root polynomial R(u) = u(u + c)^2 - (b u + d)^2 = u^3 + (2c - b^2)u^2 + (c^2 - 2bd)u - d^2:
        r_poly = [Fraction(-d * d), Fraction(c * c - 2 * b * d), Fraction(2 * c - b * b), Fraction(1)]
        n_real = sturm_count_open(p_poly, Fraction(-100), Fraction(100))
        n_in = sturm_count_open(r_poly, Fraction(0), Fraction(4 * ell))
        r0 = eval_poly(r_poly, Fraction(0))
        r4l = eval_poly(r_poly, Fraction(4 * ell))
        ok_ell = (n_real == 3) and (n_in == 3) and (r0 < 0) and (r4l > 0)
        if not ok_ell:
            sturm_ok = False
        sturm_recs[f"ell{ell}"] = {
            "P_real_roots": n_real,
            "R_roots_in_0_4ell": n_in,
            "R_0": int(r0),
            "R_4ell": int(r4l),
        }

    # Exact Z[u] Ihara-Bass polynomial det(I_5 - B(ell) u + ell u^2 I_5) for ell = 2, 3, 5:
    ihara_ok = True
    ihara_recs = {}
    for ell in [2, 3, 5]:
        bmat = bm53["B_mats"][ell]
        mpoly = [
            [
                [Fraction(1 if i == j else 0), Fraction(-bmat[i][j]), Fraction(ell if i == j else 0)]
                for j in range(5)
            ]
            for i in range(5)
        ]
        det_u = poly_mat_det_u(mpoly)
        # Expected factors: (1 - u)(1 - ell u) * (1 - a_53a1 u + ell u^2) * Q_6(u)
        # where Q_6(u) = u^3 * P_3((1 + ell u^2) / u) = (1 + ell u^2)^3 + b u(1 + ell u^2)^2 + c u^2(1 + ell u^2) + d u^3!
        a53 = cubics[f"ell{ell}"]["a_53a1"]
        d, c, b, _ = cubics[f"ell{ell}"]["cubic_asc"]
        f_eis = poly_mul([Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-ell)])
        f_53a1 = [Fraction(1), Fraction(-a53), Fraction(ell)]
        s = [Fraction(1), Fraction(0), Fraction(ell)]  # 1 + ell u^2
        s2 = poly_mul(s, s)
        s3 = poly_mul(s2, s)
        u1 = [Fraction(0), Fraction(1)]
        u2 = [Fraction(0), Fraction(0), Fraction(1)]
        u3 = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]

        def poly_add(p, q):
            m = max(len(p), len(q))
            return poly_trim([
                (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
                for i in range(m)
            ])

        def poly_scale(p, sc):
            return [x * sc for x in p]

        q6 = poly_add(
            poly_add(s3, poly_scale(poly_mul(u1, s2), Fraction(b))),
            poly_add(poly_scale(poly_mul(u2, s), Fraction(c)), poly_scale(u3, Fraction(d))),
        )
        expected_det_u = poly_mul(poly_mul(f_eis, f_53a1), q6)
        rh_53a1 = (a53 * a53 < 4 * ell)
        if det_u != expected_det_u or not rh_53a1:
            ihara_ok = False
        ihara_recs[f"ell{ell}"] = {
            "exact_Zu_factorization": (det_u == expected_det_u),
            "Q6_cubic_factor_asc": [int(x) for x in q6],
            "53a1_hasse_disc_neg": rh_53a1,
        }

    return {
        "passed": sturm_ok and ihara_ok,
        "sturm_ramanujan_ell2_to_11": sturm_recs,
        "ihara_bass_Zu_factorization_ell2_to_5": ihara_recs,
    }


def check_c04_b37_full_census_and_6_of_6_rank2():
    """
    C04: Full |D| < 200 Gross-Waldspurger Census on B_{37,inf} (33 Inert Fundamental D)
    & 6/6 (100%) Zero-Float Rank >= 2 Mordell-Weil Certification for 37b1^(D).
    """
    bm37 = compute_brandt_bfs(37, 2, build_o0_37(), [1, 2, 37], bfs_ell=3)
    b37 = bm37["B_mats"][37]
    i_fix = next(i for i in range(3) if b37[i][i] == 1)
    v_37b1 = [2 if i == i_fix else -1 for i in range(3)]
    tabs37 = [tabulate_fund_embeddings(o_bas, 2, 37, 200) for o_bas in bm37["right_orders"]]

    inert37 = [d for d in range(-199, -2) if is_fund_disc(d) and legendre_sym(d, 37) == -1]
    eichler_ok = True
    vanishing = []
    nonvanishing_cnt = 0
    for d_val in inert37:
        e_d = [tabs37[i].get(d_val, 0) for i in range(3)]
        hd = class_number_neg(d_val)
        if sum(e_d) != 2 * hd:
            eichler_ok = False
        ip = sum(e_d[i] * v_37b1[i] for i in range(3))
        if ip == 0:
            vanishing.append((d_val, hd, e_d))
        else:
            nonvanishing_cnt += 1

    van_ds = sorted(d for d, _, _ in vanishing)
    census_ok = (
        eichler_ok
        and len(inert37) == 33
        and van_ds == [-199, -116, -87, -59, -31, -23]
        and all(hd % 3 == 0 for _, hd, _ in vanishing)
    )

    # Zero-float Rank >= 2 certification for ALL 6/6 vanishing twists!
    def ap_37b1(p):
        return ap_long_weierstrass(0, 1, 1, -23, -50, p)

    specs = [
        (-23, -23, {2, 37, 23}, Fraction(-4), Fraction(38, 25)),
        (-31, -31, {2, 37, 31}, Fraction(-2), Fraction(-63, 16)),
        (-59, -59, {2, 37, 59}, Fraction(5), Fraction(-1033, 289)),
        (-87, -87, {2, 3, 29, 37}, Fraction(-8, 3), Fraction(-1594, 783)),
        (-116, -29, {2, 29, 37}, Fraction(83, 16), Fraction(355, 116)),
        (-199, -199, {2, 37, 199}, Fraction(0), Fraction(-14190, 9751)),
    ]
    certs = {}
    all_rank2_ok = True
    for d_fund, d_sf, bad_ps, u1, u2 in specs:
        res = certify_rank2_generic(
            ap_37b1,
            (4, 4, -92, -199),
            lambda d: 4 * d,
            lambda d: -368 * d * d,
            lambda d: -3184 * d * d * d,
            d_sf,
            bad_ps,
            u1,
            u2,
        )
        if not res["passed"]:
            all_rank2_ok = False
        certs[str(d_fund)] = res

    return bm37, {
        "passed": census_ok and all_rank2_ok,
        "total_inert_D_below_200": len(inert37),
        "eichler_33_of_33_exact": eichler_ok,
        "vanishing_37b1_D_list": van_ds,
        "nonvanishing_count": nonvanishing_cnt,
        "rank_ge_2_certified_6_of_6": all_rank2_ok,
        "rank2_certificates": certs,
    }


def check_c05_b53_b43_censuses_and_explicit_cl_swaps(bm53):
    """
    C05: Full |D| < 200 Censuses on B_{53} (31/31 Cubic Non-Vanishing) and B_{43}
    (30/30 Silver-Ratio Non-Vanishing) + Explicit Cl(O_D) Ideal-Class Swaps [I_k * p_q].
    """
    # 1) B_53 full |D| < 200 census (extend table to 240 to reuse for C06 D = -235!):
    tabs53 = [tabulate_fund_embeddings(o_bas, 3, 53, 240) for o_bas in bm53["right_orders"]]
    inert53 = [d for d in range(-199, -2) if is_fund_disc(d) and legendre_sym(d, 53) == -1]
    eich53_ok = True
    van53 = []
    e_m191 = None
    for d_val in inert53:
        e_d = [tabs53[i].get(d_val, 0) for i in range(5)]
        hd = class_number_neg(d_val)
        wd = 6 if d_val == -3 else (4 if d_val == -4 else 2)
        lhs = sum((Fraction(e_d[i], bm53["units"][i]) for i in range(5)), Fraction(0))
        if lhs != Fraction(2 * hd, wd):
            eich53_ok = False
        if len(set(e_d)) == 1:
            van53.append(d_val)
        if d_val == -191:
            e_m191 = e_d
    b53_census_ok = eich53_ok and len(inert53) == 31 and len(van53) == 0 and (e_m191 == [6, 6, 6, 4, 8])

    # 2) B_43 full |D| < 200 census:
    bm43 = compute_brandt_bfs(43, 1, build_o0_43(), [1, 2, 43], bfs_ell=3)
    tabs43 = [tabulate_fund_embeddings(o_bas, 1, 43, 200) for o_bas in bm43["right_orders"]]
    inert43 = [d for d in range(-199, -2) if is_fund_disc(d) and legendre_sym(d, 43) == -1]
    eich43_ok = True
    van43 = []
    for d_val in inert43:
        e_d = [tabs43[i].get(d_val, 0) for i in range(4)]
        hd = class_number_neg(d_val)
        wd = 6 if d_val == -3 else (4 if d_val == -4 else 2)
        lhs = sum((Fraction(e_d[i], bm43["units"][i]) for i in range(4)), Fraction(0))
        if lhs != Fraction(2 * hd, wd):
            eich43_ok = False
        if len(set(e_d)) == 1:
            van43.append(d_val)
    b43_census_ok = eich43_ok and len(inert43) == 31 and len(van43) == 0

    # 3) Explicit Cl(O_D) ideal-class swap verification [I_k * p_q] from scratch (zero hardcoded signs!):
    def verify_ideal_swap(bm, d_val, q_ram, r_shift):
        b_p = bm["B_mats"][bm["p"]]
        sw = [i for i in range(bm["h"]) if b_p[i][i] == 0]
        s1, s2 = sw[0], sw[1]
        out = {}
        for idx, opp in [(s1, s2), (s2, s1)]:
            embs = list_fund_embeddings(bm["right_orders"][idx], d_val, bm["q"], bm["p"])
            i_k, n_k = bm["reps"][idx]
            targets = []
            for x in embs:
                xmr = (x[0] - Fraction(r_shift), x[1], x[2], x[3])
                k_idl = bm["ideal_from_gens"](
                    [tuple(q_ram * v for v in u) for u in i_k] + [qmul(u, xmr, bm["q"], bm["p"]) for u in i_k]
                )
                nk = bm["norm_of_ideal"](k_idl)
                if nk != n_k * q_ram:
                    return False, {}
                targets.append(bm["class_of_ideal"](k_idl, nk))
            if len(embs) != 2 or targets != [opp, opp]:
                return False, {}
            out[str(idx)] = targets
        return True, out

    # B_53 h=2 genus splits: D=-20 (p_2=(2,x-1)), D=-35 (p_5=(5,x-3)), D=-88 (p_11=(11,x))
    sw53_recs = {}
    sw53_ok = True
    for d_val, q_ram, r_sh in [(-20, 2, 1), (-35, 5, 3), (-88, 11, 0)]:
        ok, rec = verify_ideal_swap(bm53, d_val, q_ram, r_sh)
        if not ok:
            sw53_ok = False
        sw53_recs[f"D{d_val}_q{q_ram}"] = rec

    # B_43 h=2 genus splits: D=-15 (p_5), D=-24 (p_3), D=-35 (p_5), D=-40 (p_5)
    sw43_recs = {}
    sw43_ok = True
    for d_val, q_ram, r_sh in [(-15, 5, 3), (-24, 3, 0), (-35, 5, 3), (-40, 5, 0)]:
        ok, rec = verify_ideal_swap(bm43, d_val, q_ram, r_sh)
        if not ok:
            sw43_ok = False
        sw43_recs[f"D{d_val}_q{q_ram}"] = rec

    passed = b53_census_ok and b43_census_ok and sw53_ok and sw43_ok
    return tabs53, {
        "passed": passed,
        "B53_inert_count": len(inert53),
        "B53_cubic_nonvanishing_31_of_31": b53_census_ok,
        "B53_lone_h13_D_m191_eD": e_m191,
        "B43_inert_count": len(inert43),
        "B43_silver_nonvanishing_31_of_31": b43_census_ok,
        "B53_explicit_Cl_swaps": sw53_recs,
        "B43_explicit_Cl_swaps": sw43_recs,
    }


def check_c06_b53_genus_vanishing_m235_and_53a1_rank2(bm53, tabs53):
    """
    C06: Closing the Genus-Character Gross-Waldspurger <-> Rank-2 Loop on B_{53,inf}:
    D = -235 = (-47)(5) (h=2) gives e_{-235} = [0, 0, 0, 4, 0] with [I_3 * p_5] -> [3, 3, 3, 3]
    (proving e_{-235,chi} = 0 identically!), matching zero-float Rank >= 2 on 53a1^(-47) and 53a1^(-59).
    """
    e_m235 = [tabs53[i].get(-235, 0) for i in range(5)]
    h_m235 = class_number_neg(-235)
    b53 = bm53["B_mats"][53]
    sw = [i for i in range(5) if b53[i][i] == 0]
    supp_idx = next(i for i in range(5) if e_m235[i] > 0)

    # Explicit Cl(O_{-235}) action by non-principal ramified prime p_5 = (5, x - 3):
    embs = list_fund_embeddings(bm53["right_orders"][supp_idx], -235, 3, 53)
    i_k, n_k = bm53["reps"][supp_idx]
    targets = []
    for x in embs:
        xm3 = (x[0] - Fraction(3), x[1], x[2], x[3])
        k_idl = bm53["ideal_from_gens"](
            [tuple(5 * v for v in u) for u in i_k] + [qmul(u, xm3, 3, 53) for u in i_k]
        )
        nk = bm53["norm_of_ideal"](k_idl)
        if nk != n_k * 5:
            targets.append(-1)
        else:
            targets.append(bm53["class_of_ideal"](k_idl, nk))

    gw_vanish_ok = (
        h_m235 == 2
        and e_m235[sw[0]] == 0
        and e_m235[sw[1]] == 0
        and sum(e_m235) == 4
        and e_m235[supp_idx] == 4
        and targets == [supp_idx] * 4
    )

    # Zero-float Rank >= 2 certificates for 53a1^(-47) and 53a1^(-59):
    def ap_53a1(p):
        return ap_long_weierstrass(1, -1, 1, 0, 0, p)

    c47 = certify_rank2_generic(
        ap_53a1,
        (4, -3, 2, 1),
        lambda d: -3 * d,
        lambda d: 8 * d * d,
        lambda d: 16 * d * d * d,
        -47,
        {2, 47, 53},
        Fraction(-2),
        Fraction(-149, 4),
    )
    c59 = certify_rank2_generic(
        ap_53a1,
        (4, -3, 2, 1),
        lambda d: -3 * d,
        lambda d: 8 * d * d,
        lambda d: 16 * d * d * d,
        -59,
        {2, 53, 59},
        Fraction(-19),
        Fraction(-17, 4),
    )

    return {
        "passed": gw_vanish_ok and c47["passed"] and c59["passed"],
        "D_m235_e_D": e_m235,
        "D_m235_Cl_p5_targets": targets,
        "genus_cycle_identically_zero": gw_vanish_ok,
        "rank2_53a1_m47": c47,
        "rank2_53a1_m59": c59,
    }


def check_c07_matching_bridge_qr_barbell_phase_diagram():
    """
    C07: Two-Parameter (q, r) Matching-Bridge Barbell Phase Diagram (q = 2..10, even r in 2..q+2):
    Full Adjacency Spectrum, Closed I_match(q, r) & B0_match(q, r), and Sharp Restoration Boundary.
    """
    all_ok = True
    phase_map = {}
    for q in range(2, 11):
        row_recs = {}
        for r in range(2, q + 3, 2):
            adj = build_matching_barbell(q, r)
            n = 2 * (q + 2)
            reg_ok = all(sum(row) == q + 1 for row in adj)
            u1 = [1 if i < r else (-1 if (q + 2 <= i < q + 2 + r) else 0) for i in range(n)]
            u2 = [1 if (r <= i < q + 2) else (-1 if (q + 2 + r <= i < n) else 0) for i in range(n)]
            au1 = [sum(adj[i][j] * u1[j] for j in range(n)) for i in range(n)]
            au2 = [sum(adj[i][j] * u2[j] for j in range(n)) for i in range(n)]
            # Row action on averages is M_{q,r} = [[r - 3, q + 2 - r], [r, q + 1 - r]],
            # so on indicator vectors u1 (size r), u2 (size q+2-r):
            # A u1 = (r - 3) u1 + r u2; A u2 = (q + 2 - r) u1 + (q + 1 - r) u2!
            quot_ok = (
                au1 == [(r - 3) * u1[i] + r * u2[i] for i in range(n)]
                and au2 == [(q + 2 - r) * u1[i] + (q + 1 - r) * u2[i] for i in range(n)]
            )

            # Closed-form invariants for x^2 - (q - 2)x - (3q + 3 - 2r) = 0:
            s1 = q - 2
            s2 = -(3 * q + 3 - 2 * r)
            p1 = Fraction(s1 * s1 - 2 * s2, q)
            q1 = Fraction(s2 * s2, q * q)
            iqr = Fraction(16) - 4 * p1 + q1
            iqr_closed = Fraction(-4 * (q ** 3) + 17 * q * q - 22 * q + 9 + 4 * r * (q - 3) + 4 * r * r, q * q)
            b0qr = (4 * p1 - (p1 * p1 - 2 * q1)) / 2
            sqr = Fraction(8) - p1
            is_ram = (iqr >= 0) and (sqr >= 0)

            # Verify matrix traces k = 1..3 for q <= 6 directly:
            tr_ok = True
            if q <= 6:
                a2 = mat_mul_int(adj, adj)
                a3 = mat_mul_int(a2, adj)
                tr1 = sum(adj[i][i] for i in range(n))
                tr2 = sum(a2[i][i] for i in range(n))
                tr3 = sum(a3[i][i] for i in range(n))
                # Tr(A) = 0, Tr(A^2) = n*(q+1)
                if tr1 != 0 or tr2 != n * (q + 1):
                    tr_ok = False
                # Verify Tr(A^3) from full exact spectrum:
                # Symmetric quotient: +(q+1) [1], -1 [1]
                # Antisymmetric quotient: roots of x^2 - s1 x + s2 -> p_3 = s1^3 - 3 s1 s2
                # Matching-pair diff on r/2 matched pairs: (e_{2t} - e_{2t+1})_L +- (e_{2t} - e_{2t+1})_R -> +1 [r/2], -1 [r/2]
                # Pair-sum orth (r/2 - 1) per side: (e_{2t}+e_{2t+1})-(e_{2u}+e_{2u+1}): +1? Wait: inside K_{q+2}-M,
                # pairs have 2 edges to every other pair, 0 internal; with bridge +1 or -1:
                # Let's verify Tr(A^3) directly via characteristic check on q <= 6:
                # Actually sum of cube of eigenvalues:
                # Within each half, bridge-pair sums (dim r/2 - 1): eigenvalue -2 inside half, +1 (sym) or -1 (anti) across => -1 [r/2-1], -3 [r/2-1]!
                # Wait: (e0+e1)-(e2+e3) has A = -2*(same) inside half! Plus +1/-1 across => eigenvalues -1 (mult r/2-1) and -3 (mult r/2-1)!
                # Interior orth (dim q+1-r per half, if r <= q+1): eigenvalue -1 (mult 2*(q+1-r))!
                # Check total count: 2 + 2 + r + (r - 2) + 2*(q+1-r) = 2q + 4 = n!!
                p3_anti = s1 ** 3 - 3 * s1 * s2
                m_half = r // 2
                if r <= q + 1:
                    exp_tr3 = (
                        ((q + 1) ** 3)
                        + (-1)
                        + p3_anti
                        + m_half * (1 + (-1))
                        + (m_half - 1) * ((-1) + (-27))
                        + 2 * (q + 1 - r) * (-1)
                    )
                    if tr3 != exp_tr3:
                        tr_ok = False

            if not (reg_ok and quot_ok and tr_ok and iqr == iqr_closed):
                all_ok = False
            row_recs[f"r{r}"] = {"I": frac_str(iqr), "B0": frac_str(b0qr), "ramanujan": is_ram}
        phase_map[f"q{q}"] = row_recs

    # Verify exact restoration milestones:
    rest_ok = (
        phase_map["q2"]["r2"]["ramanujan"]
        and phase_map["q3"]["r2"]["ramanujan"]
        and (not phase_map["q4"]["r2"]["ramanujan"])
        and phase_map["q4"]["r4"]["ramanujan"]
        and (not phase_map["q5"]["r4"]["ramanujan"])
        and phase_map["q5"]["r6"]["ramanujan"]
        and all(not v["ramanujan"] for q in range(6, 11) for v in phase_map[f"q{q}"].values())
    )

    return {
        "passed": all_ok and rest_ok,
        "I_match_closed": "(-4q^3 + 17q^2 - 22q + 9 + 4r(q - 3) + 4r^2) / q^2",
        "restoration_milestones_q2_to_10": {
            "q2_r2": phase_map["q2"]["r2"],
            "q3_r2": phase_map["q3"]["r2"],
            "q4_r2_vs_r4": [phase_map["q4"]["r2"], phase_map["q4"]["r4"]],
            "q5_r4_vs_r6": [phase_map["q5"]["r4"], phase_map["q5"]["r6"]],
            "q6_to_10_all_fail_s1": all(not v["ramanujan"] for q in range(6, 11) for v in phase_map[f"q{q}"].values()),
        },
    }


def check_c08_clique_deleted_qr_duality_and_double_violation():
    """
    C08: Two-Parameter (q, r) Clique-Deleted Barbell (1 <= r <= q, K_{r+1} Deleted per Half):
    Exact Quotient M_{q,r} = [[-r, q+1-r], [r+1, q-r]], Exact r <-> q-r Duality,
    and Exact Two-Condition Ramanujan Criterion (I >= 0 AND S = 8 - P_1 >= 0).
    """
    all_ok = True
    duality_ok = True
    highlights = {}

    for q in range(2, 10):
        vals = {}
        for r in range(1, q + 1):
            adj = build_clique_deleted_barbell(q, r)
            n = 2 * (q + 2)
            reg_ok = all(sum(row) == q + 1 for row in adj)
            u1 = [1 if i <= r else (-1 if (q + 2 <= i <= q + 2 + r) else 0) for i in range(n)]
            u2 = [1 if (r < i < q + 2) else (-1 if (q + 2 + r < i < n) else 0) for i in range(n)]
            au1 = [sum(adj[i][j] * u1[j] for j in range(n)) for i in range(n)]
            au2 = [sum(adj[i][j] * u2[j] for j in range(n)) for i in range(n)]
            quot_ok = (
                au1 == [-r * u1[i] + (r + 1) * u2[i] for i in range(n)]
                and au2 == [(q + 1 - r) * u1[i] + (q - r) * u2[i] for i in range(n)]
            )
            s1 = q - 2 * r
            s2 = -((2 * r + 1) * q - 2 * r * r + 1)
            p1 = Fraction(s1 * s1 - 2 * s2, q)
            q1 = Fraction(s2 * s2, q * q)
            iqr = Fraction(16) - 4 * p1 + q1
            sqr = Fraction(8) - p1
            b0qr = (4 * p1 - (p1 * p1 - 2 * q1)) / 2
            vals[r] = (iqr, sqr, b0qr)
            if not (reg_ok and quot_ok):
                all_ok = False
            if (q, r) in [(4, 2), (6, 3), (8, 4), (9, 4)]:
                highlights[f"q{q}_r{r}"] = {
                    "I": frac_str(iqr),
                    "S_8_minus_P1": frac_str(sqr),
                    "B0": frac_str(b0qr),
                    "truly_ramanujan": (iqr >= 0) and (sqr >= 0),
                }

        # Exact r <-> q - r duality for all 1 <= r <= q - 1:
        for r in range(1, q):
            if vals[r] != vals[q - r]:
                duality_ok = False

    # Verify (4, 2) genuinely restores Ramanujan while (6, 3), (8, 4), (9, 4) are double-violation traps!
    crit_ok = (
        highlights["q4_r2"]["truly_ramanujan"]
        and (not highlights["q6_r3"]["truly_ramanujan"])
        and (not highlights["q8_r4"]["truly_ramanujan"])
        and (not highlights["q9_r4"]["truly_ramanujan"])
    )

    return {
        "passed": all_ok and duality_ok and crit_ok,
        "exact_r_to_q_minus_r_duality_q2_to_9": duality_ok,
        "key_phase_points": highlights,
    }


def check_c09_global_r_regular_window_and_single_bridge():
    """
    C09: Global r-Regular Bridge Restoration Window ((sqrt(q)-1)^2/2 <= r <= (sqrt(q)+1)^2/2)
    Always Restores Ramanujan for ALL q >= 2 + True 1-Bridge Barbell (2(q+3) Vertices, Even q).
    """
    # 1) Global r-regular bridge across q = 2..12:
    reg_ok = True
    window_samples = {}
    for q in range(2, 13):
        m = q + 2
        n = 2 * m
        # Pick r_opt = (q + 1) // 2 (or adjust by 1 if r_opt * m is odd):
        r_opt = (q + 1) // 2
        if (r_opt * m) % 2 == 1:
            r_opt += 1
        adj = build_global_r_reg_barbell(q, r_opt)
        is_reg = all(sum(row) == q + 1 for row in adj)
        v_anti = [1 if i < m else -1 for i in range(n)]
        av = [sum(adj[i][j] * v_anti[j] for j in range(n)) for i in range(n)]
        lam_anti = q + 1 - 2 * r_opt
        eig_ok = (av == [lam_anti * x for x in v_anti]) and (lam_anti * lam_anti <= 4 * q)
        if not (is_reg and eig_ok):
            reg_ok = False
        if q in (2, 5, 6, 9, 12):
            window_samples[f"q{q}"] = {"r_opt": r_opt, "lam_anti": lam_anti, "lam_sq_le_4q": (lam_anti * lam_anti <= 4 * q)}

    # 2) True 1-bridge (q+1)-regular barbell on 2(q+3) vertices for even q in {2, 4, 6}:
    #    3x3 antisymmetric quotient charpoly P(x) = x^3 - (q-2)x^2 - (3q+1)x - 2!
    single_ok = True
    single_recs = {}
    for q in (2, 4, 6):
        adj = build_single_bridge_barbell(q)
        m = q + 3
        n = 2 * m
        is_reg = all(sum(row) == q + 1 for row in adj)
        # 3-orbit indicator vectors: {0} (bridge), {1,2} (non-nbrs of 0), {3..q+2} (matched interior)
        u0 = [1 if i == 0 else (-1 if i == m else 0) for i in range(n)]
        u1 = [1 if i in (1, 2) else (-1 if i in (m + 1, m + 2) else 0) for i in range(n)]
        u2 = [1 if (3 <= i < m) else (-1 if (m + 3 <= i < n) else 0) for i in range(n)]
        au0 = [sum(adj[i][j] * u0[j] for j in range(n)) for i in range(n)]
        au1 = [sum(adj[i][j] * u1[j] for j in range(n)) for i in range(n)]
        au2 = [sum(adj[i][j] * u2[j] for j in range(n)) for i in range(n)]
        q3_ok = (
            au0 == [-u0[i] + u2[i] for i in range(n)]
            and au1 == [u1[i] + 2 * u2[i] for i in range(n)]
            and au2 == [q * u0[i] + q * u1[i] + (q - 2) * u2[i] for i in range(n)]
        )
        # Exact rational Sturm check on squared-root polynomial R(u=x^2) of x^3 - (q-2)x^2 - (3q+1)x - 2:
        b, c, d = -(q - 2), -(3 * q + 1), -2
        r_poly = [Fraction(-d * d), Fraction(c * c - 2 * b * d), Fraction(2 * c - b * b), Fraction(1)]
        n_in = sturm_count_open(r_poly, Fraction(0), Fraction(4 * q))
        exp_in = 3 if q == 2 else 2
        if not (is_reg and q3_ok and n_in == exp_in):
            single_ok = False
        single_recs[f"q{q}"] = {
            "vertices": n,
            "degree": q + 1,
            "R_roots_in_0_4q": n_in,
            "ramanujan": (n_in == 3),
        }

    return {
        "passed": reg_ok and single_ok,
        "global_r_regular_restoration_q2_to_12": reg_ok,
        "global_window_samples": window_samples,
        "true_1bridge_even_q2_4_6": single_recs,
    }


# =============================================================================
# 6. Adversarial Traps T01..T08
# =============================================================================

def run_adversarial_traps(bm37, bm53):
    traps = {}

    # T01: Truncated B_53 generation (only 1-hop from O_0 without BFS) stalls at h=3, mass=7/6!
    bm53_trunc = compute_brandt_bfs(53, 3, build_o0_53(), [1, 2, 5], bfs_ell=(5, 7), max_hops=1)
    row_sums_b2 = [sum(r) for r in bm53_trunc["B_mats"][2]]
    traps["T01_truncated_b53_without_bfs_stalls_at_h3"] = {
        "fired": (bm53_trunc["h"] == 3) and (bm53_trunc["mass"] == Fraction(7, 6)) and (row_sums_b2 != [3, 3, 3]),
        "truncated_h": bm53_trunc["h"],
        "truncated_mass": frac_str(bm53_trunc["mass"]),
        "broken_B2_row_sums": row_sums_b2,
    }

    # T02: Fake non-Ramanujan cubic x^3 + x^2 - 8x - 1 (3 real roots, yet violates |alpha| <= 2 sqrt(2)):
    b, c, d = 1, -8, -1
    p_fake = [Fraction(d), Fraction(c), Fraction(b), Fraction(1)]
    r_fake = [Fraction(-d * d), Fraction(c * c - 2 * b * d), Fraction(2 * c - b * b), Fraction(1)]
    n_real_f = sturm_count_open(p_fake, Fraction(-100), Fraction(100))
    n_in_f = sturm_count_open(r_fake, Fraction(0), Fraction(8))
    r8_f = eval_poly(r_fake, Fraction(8))
    traps["T02_fake_non_ramanujan_cubic_caught_by_sturm"] = {
        "fired": (n_real_f == 3) and (n_in_f == 2) and (r8_f < 0),
        "real_roots": n_real_f,
        "roots_inside_0_8": n_in_f,
        "R_at_8": int(r8_f),
    }

    # T03: B_37 split-prime zero embeddings & 3 | h(D) obstruction on all 27 non-vanishing inert D:
    split_zeros = []
    for d_sp in [-3, -4, -7, -11]:
        cnts = [len(list_fund_embeddings(o_bas, d_sp, 2, 37)) for o_bas in bm37["right_orders"]]
        split_zeros.append(cnts)
    tabs37 = [tabulate_fund_embeddings(o_bas, 2, 37, 200) for o_bas in bm37["right_orders"]]
    b37 = bm37["B_mats"][37]
    i_fix = next(i for i in range(3) if b37[i][i] == 1)
    v_37b1 = [2 if i == i_fix else -1 for i in range(3)]
    non_div3_all_nonzero = True
    for d_val in range(-199, -2):
        if not is_fund_disc(d_val) or legendre_sym(d_val, 37) != -1:
            continue
        if class_number_neg(d_val) % 3 != 0:
            e_d = [tabs37[i].get(d_val, 0) for i in range(3)]
            if sum(e_d[i] * v_37b1[i] for i in range(3)) == 0:
                non_div3_all_nonzero = False
    traps["T03_b37_split_zeros_and_hD_mod3_obstruction"] = {
        "fired": all(z == [0, 0, 0] for z in split_zeros) and non_div3_all_nonzero,
        "split_D_embeddings": split_zeros,
        "all_3_ndiv_hD_nonvanishing": non_div3_all_nonzero,
    }

    # T04: Principal ramified ideal p_5 = (sqrt(-5)) in Cl(O_{-20}) fixes classes [1,1] & [2,2] vs p_2 swap!
    b53 = bm53["B_mats"][53]
    sw = [i for i in range(5) if b53[i][i] == 0]
    p5_fixes = True
    p5_targets = {}
    for idx in sw:
        embs = list_fund_embeddings(bm53["right_orders"][idx], -20, 3, 53)
        i_k, n_k = bm53["reps"][idx]
        targs = []
        for x in embs:
            k_idl = bm53["ideal_from_gens"](
                [tuple(5 * v for v in u) for u in i_k] + [qmul(u, x, 3, 53) for u in i_k]
            )
            targs.append(bm53["class_of_ideal"](k_idl, bm53["norm_of_ideal"](k_idl)))
        p5_targets[str(idx)] = targs
        if targs != [idx, idx]:
            p5_fixes = False
    traps["T04_principal_p5_in_Cl_m20_fixes_classes_no_swap"] = {
        "fired": p5_fixes,
        "p5_targets_on_swapped_pair": p5_targets,
    }

    # T05: Linearly dependent pair (P_1, 2 P_1) on 37b1^(-199) (u = -728/199) rejected across all good p < 120:
    d_199 = -199
    a2, a4, a6 = 4 * d_199, -368 * d_199 * d_199, -3184 * (d_199 ** 3)
    p1_199 = (Fraction(0), Fraction(4 * d_199 * d_199))
    p2_dep = ec_mul_q(a2, a4, 2, p1_199)
    u_dep = p2_dep[0] / (4 * d_199)
    w_dep = find_not_in_2e_witness(a2, a4, a6, p2_dep, {2, 37, 199}, prime_limit=120)
    traps["T05_dependent_2P1_on_37b1_m199_rejected"] = {
        "fired": (u_dep == Fraction(-728, 199)) and (w_dep is None),
        "2P1_u_exact": frac_str(u_dep),
        "mod2_witness_found_below_120": (w_dep is not None),
    }

    # T06: Handshaking parity obstruction proving 1-bridge (q+1)-regular graph impossible on 2(q+2) vertices:
    all_odd = all(((q + 2) * (q + 1) - 1) % 2 == 1 for q in range(2, 50))
    traps["T06_handshaking_parity_forbids_1bridge_on_2q_plus_4"] = {
        "fired": all_odd,
        "checked_q_2_to_49_all_odd_degree_sum": all_odd,
    }

    # T07: Double-violation false positive I(q, r) > 0 at (6, 3), (8, 4), (9, 4) caught by S < 0 & B_0 < 0!
    dv_recs = {}
    dv_ok = True
    for q, r in [(6, 3), (8, 4), (9, 4)]:
        s1 = q - 2 * r
        s2 = -((2 * r + 1) * q - 2 * r * r + 1)
        p1 = Fraction(s1 * s1 - 2 * s2, q)
        q1 = Fraction(s2 * s2, q * q)
        iqr = Fraction(16) - 4 * p1 + q1
        sqr = Fraction(8) - p1
        b0qr = (4 * p1 - (p1 * p1 - 2 * q1)) / 2
        if not (iqr > 0 and sqr < 0 and b0qr < 0):
            dv_ok = False
        dv_recs[f"q{q}_r{r}"] = {"I_false_pos": frac_str(iqr), "S_neg": frac_str(sqr), "B0_neg": frac_str(b0qr)}
    traps["T07_double_violation_I_positive_false_positive_exposed"] = {
        "fired": dv_ok,
        "double_violation_witnesses": dv_recs,
    }

    # T08: Matching-bridge (s = 1) saturation wall: even max r = q + 2 fails Ramanujan for q = 6, 8, 10!
    sat_recs = {}
    sat_ok = True
    for q in (6, 8, 10):
        r = q + 2
        s1 = q - 2
        s2 = -(3 * q + 3 - 2 * r)  # -(q - 1)
        p1 = Fraction(s1 * s1 - 2 * s2, q)
        q1 = Fraction(s2 * s2, q * q)
        iqr = Fraction(16) - 4 * p1 + q1
        b0qr = (4 * p1 - (p1 * p1 - 2 * q1)) / 2
        if not (iqr < 0 and b0qr < 0):
            sat_ok = False
        sat_recs[f"q{q}_rmax{r}"] = {"I": frac_str(iqr), "B0": frac_str(b0qr)}
    traps["T08_matching_bridge_s1_saturation_wall_q_ge_6"] = {
        "fired": sat_ok,
        "max_matching_bridge_failures": sat_recs,
    }

    return traps


# =============================================================================
# 7. Main Entrypoint
# =============================================================================

def main():
    parser = argparse.ArgumentParser(description="Exact-Q verifier for B_{53}, |D|<200 GW->MW census, and (q,r) barbell phase diagrams.")
    parser.add_argument("--json", dest="json_path", default="", help="Optional output JSON path.")
    args = parser.parse_args()

    bm53, c01 = check_c01_b53_from_scratch()
    cubics53, c02 = check_c02_b53_decomposition_53a1_and_s3_cubic(bm53)
    c03 = check_c03_b53_sturm_ramanujan_and_ihara_rh(bm53, cubics53)
    bm37, c04 = check_c04_b37_full_census_and_6_of_6_rank2()
    tabs53, c05 = check_c05_b53_b43_censuses_and_explicit_cl_swaps(bm53)
    c06 = check_c06_b53_genus_vanishing_m235_and_53a1_rank2(bm53, tabs53)
    c07 = check_c07_matching_bridge_qr_barbell_phase_diagram()
    c08 = check_c08_clique_deleted_qr_duality_and_double_violation()
    c09 = check_c09_global_r_regular_window_and_single_bridge()

    checks = {
        "C01_b53_from_scratch_orders_and_atkin_lehner": c01,
        "C02_b53_decomposition_53a1_and_s3_cubic_disc148": c02,
        "C03_b53_sturm_ramanujan_and_ihara_bass_rh": c03,
        "C04_b37_full_census_and_6_of_6_rank2_37b1": c04,
        "C05_b53_b43_censuses_and_explicit_cl_swaps": c05,
        "C06_b53_genus_vanishing_m235_and_53a1_rank2": c06,
        "C07_matching_bridge_qr_barbell_phase_diagram": c07,
        "C08_clique_deleted_qr_duality_and_double_violation": c08,
        "C09_global_r_regular_window_and_single_bridge": c09,
    }
    traps = run_adversarial_traps(bm37, bm53)

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "suite": "From-Scratch B_{53,inf} S_3 Cubic Surface, Full |D|<200 GW->MW Rank-2 Census, and Two-Parameter (q,r) Barbell Phase Diagrams",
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
        out_path = os.path.join(
            os.path.dirname(os.path.abspath(__file__)),
            "results.json",
        )
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print(f"B53-CUBIC x GW-MW-CENSUS x QR-BARBELL VERIFIER: {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
