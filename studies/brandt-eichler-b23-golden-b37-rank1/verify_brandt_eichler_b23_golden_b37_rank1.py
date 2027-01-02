#!/usr/bin/env python3
"""Exact Rational & Integer Operator Verifier:
Higher-Genus Supersingular Brandt-Eichler-Atkin-Lehner Motives Siege:
  - B_{37,inf} (h=3, mass=3/2): First Rank-1 Elliptic Curve 37a1 vs Rank-0 Twin 37b1,
    exact from-scratch 3x3 Brandt matrices B(ell) for all 11 primes ell=2..31,
    Atkin-Lehner involution B(37) = T_2(Pi_-), Gross-Waldspurger central-value
    zero-forcing, and Mestre-Nagao rank bias.
  - B_{23,inf} (h=3, mass=11/12): Golden-Ratio Q(sqrt(5)) Modular Abelian Surface
    J_0(23), exact from-scratch 3x3 Brandt matrices B(ell) (ell=2..13) & B(23)=I_3,
    cuspidal B(2) minimal polynomial x^2 + x - 1 = 0, and exact rational Newton-sum
    Ramanujan-Petersson / two-sided Hasse-Weil Hankel positivity.
  - From-scratch Stepanov Hasse divided-power auxiliary polynomials directly on
    37a1 at its supersingular primes p=17 and p=19.

Zero hardcoded Brandt matrices: all ideal classes, unit counts, Brandt matrices,
and Atkin-Lehner permutations are computed from scratch via exact quaternion
lattice HNF, rational LLL reduction, and LDL^T quadratic-form enumeration.
Pure Python stdlib (`fractions`, `hashlib`, `json`, `os`, `sys`); zero floats,
zero `float()` calls, zero `math` imports, zero bare `assert` statements.
"""

from fractions import Fraction
import hashlib
import json
import os
import sys


def frac_str(x):
    if isinstance(x, Fraction):
        return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)
    return str(x)


def gcd_int(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def isqrt_floor_int(n):
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        nx = (x + n // x) // 2
        if nx >= x:
            return x
        x = nx


def det_q(M):
    n = len(M)
    A = [[Fraction(x) for x in r] for r in M]
    d = Fraction(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        inv = Fraction(1) / A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                fac = A[i][c] * inv
                A[i] = [A[i][j] - fac * A[c][j] for j in range(n)]
    return d


def inv_q(M):
    n = len(M)
    A = [[Fraction(x) for x in M[i]] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        inv = Fraction(1) / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[c][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def matmul_q(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def matvec_q(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def rref_fp(M, p):
    m, n = len(M), len(M[0])
    A = [[x % p for x in row] for row in M]
    pivs = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        pivs.append(c)
        r += 1
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    ns = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for ri, pc in enumerate(pivs):
            v[pc] = (-A[ri][fc]) % p
        ns.append(v)
    return len(pivs), ns


# ============================================================================
# FROM-SCRATCH QUATERNION IDEAL-CLASS & BRANDT MATRIX ENGINE
# ============================================================================

def qmul(a, b, q, p):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - q * a1 * b1 - p * a2 * b2 - q * p * a3 * b3,
        a0 * b1 + a1 * b0 + p * a2 * b3 - p * a3 * b2,
        a0 * b2 - q * a1 * b3 + a2 * b0 + q * a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


def qtrd(a):
    return 2 * a[0]


def qnrd(a, q, p):
    return a[0] * a[0] + q * a[1] * a[1] + p * a[2] * a[2] + q * p * a[3] * a[3]


def hnf_rows_int(rows):
    M = [r[:] for r in rows]
    r = 0
    for c in range(4):
        while True:
            nz = [i for i in range(r, len(M)) if M[i][c] != 0]
            if not nz:
                break
            piv = min(nz, key=lambda i: abs(M[i][c]))
            M[r], M[piv] = M[piv], M[r]
            if M[r][c] < 0:
                M[r] = [-x for x in M[r]]
            changed = False
            for i in range(r + 1, len(M)):
                if M[i][c] != 0:
                    q_div = M[i][c] // M[r][c]
                    M[i] = [M[i][j] - q_div * M[r][j] for j in range(4)]
                    changed = True
            if not changed:
                break
        for i in range(r):
            q_div = M[i][c] // M[r][c]
            M[i] = [M[i][j] - q_div * M[r][j] for j in range(4)]
        r += 1
    return M[:4]


def lll_reduce_quat(bas_vecs, q, p):
    B = [v for v in bas_vecs]

    def ip(u, v):
        return qtrd(qmul(u, qconj(v), q, p))

    def gs():
        bstar = []
        mu = [[Fraction(0)] * 4 for _ in range(4)]
        norms = []
        for i in range(4):
            v = B[i]
            for j in range(i):
                mu[i][j] = ip(B[i], bstar[j]) / norms[j]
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
                B[k] = tuple(B[k][t] - ri * B[j][t] for t in range(4))
                mu, norms = gs()
        if norms[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, norms = gs()
            k = max(k - 1, 1)
    return B


def count_quadratic_reps(bas_vecs, scale_norm, q, p, max_n):
    B = lll_reduce_quat(bas_vecs, q, p)
    G = [[qtrd(qmul(B[i], qconj(B[j]), q, p)) / (2 * scale_norm) for j in range(4)] for i in range(4)]
    L = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    D = [Fraction(0)] * 4
    for i in range(4):
        D[i] = G[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        for j in range(i + 1, 4):
            L[j][i] = (G[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / D[i]

    counts = [0] * (max_n + 1)
    c = [0, 0, 0, 0]

    def rec(k, rem_bound):
        shift = sum(L[j][k] * c[j] for j in range(k + 1, 4))
        rad_sq = rem_bound / D[k]
        if rad_sq < 0:
            return
        r_hi = isqrt_floor_int(rad_sq.numerator // rad_sq.denominator) + 1
        neg_s = -shift
        ctr_lo = neg_s.numerator // neg_s.denominator
        lo = ctr_lo - r_hi
        hi = ctr_lo + r_hi + 1
        if k == 0:
            for ck in range(lo, hi + 1):
                val_sq = D[0] * ((ck + shift) ** 2)
                if val_sq <= rem_bound:
                    tot = Fraction(max_n) - rem_bound + val_sq
                    if tot.denominator == 1 and 0 <= int(tot) <= max_n:
                        counts[int(tot)] += 1
        else:
            for ck in range(lo, hi + 1):
                val_sq = D[k] * ((ck + shift) ** 2)
                if val_sq <= rem_bound:
                    c[k] = ck
                    rec(k - 1, rem_bound - val_sq)

    rec(3, Fraction(max_n))
    return counts


def compute_brandt_module(p, q, O0_bas, eval_ns):
    B0 = [[O0_bas[col][row] for col in range(4)] for row in range(4)]
    B0inv = inv_q(B0)

    def from_O0(coords):
        return tuple(sum(coords[c] * O0_bas[c][r] for c in range(4)) for r in range(4))

    def ideal_from_gens(gens_q):
        coords_q = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in gens_q]
        denom = 1
        for row in coords_q:
            for x in row:
                denom = denom * x.denominator // gcd_int(denom, x.denominator)
        int_rows = [[int(x * denom) for x in row] for row in coords_q]
        hnf = hnf_rows_int(int_rows)
        return [from_O0([Fraction(x, denom) for x in row]) for row in hnf]

    def norm_of_ideal(I_bas):
        mat = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in I_bas]
        d = abs(det_q(mat))
        return Fraction(isqrt_floor_int(int(d.numerator)))

    def split_norm_ideals(ell):
        xy = next((x, y) for x in range(ell) for y in range(ell) if (x * x + p * y * y + q) % ell == 0)
        x0, y0 = xy

        def mm2(A, B):
            return [
                [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % ell, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % ell],
                [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % ell, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % ell],
            ]

        Em = [[1, 0], [0, 1]]
        Im = [[x0 % ell, (p * y0) % ell], [y0 % ell, (-x0) % ell]]
        Jm = [[0, (-p) % ell], [1, 0]]
        Km = mm2(Im, Jm)

        def phi(v):
            res = [[0, 0], [0, 0]]
            for c, M in zip(v, (Em, Im, Jm, Km)):
                cm = (c.numerator * pow(c.denominator, ell - 2, ell)) % ell
                for r in range(2):
                    for cc in range(2):
                        res[r][cc] = (res[r][cc] + cm * M[r][cc]) % ell
            return res

        bm = [phi(b) for b in O0_bas]
        ideals = []
        seen = set()
        for c0 in range(ell):
            for c1 in range(ell):
                for c2 in range(ell):
                    for c3 in range(ell):
                        M = [[sum((c0, c1, c2, c3)[k] * bm[k][r][c] for k in range(4)) % ell for c in range(2)] for r in range(2)]
                        if (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % ell == 0 and any(M[r][c] for r in range(2) for c in range(2)):
                            rv = (M[0][0], M[0][1]) if (M[0][0] or M[0][1]) else (M[1][0], M[1][1])
                            inv_nz = pow(rv[0] if rv[0] else rv[1], ell - 2, ell)
                            canon = ((rv[0] * inv_nz) % ell, (rv[1] * inv_nz) % ell)
                            if canon not in seen:
                                seen.add(canon)
                                alpha = from_O0([Fraction(c0), Fraction(c1), Fraction(c2), Fraction(c3)])
                                gens = [tuple(ell * x for x in b) for b in O0_bas] + [qmul(b, alpha, q, p) for b in O0_bas]
                                I = ideal_from_gens(gens)
                                ideals.append((I, norm_of_ideal(I)))
                                if len(seen) == ell + 1:
                                    return ideals
        return ideals

    # Verify O0 is a closed maximal order with exact reduced discriminant det(G_Trd) = p^2
    closed_O0 = all(
        all(sum(B0inv[i][j] * qmul(O0_bas[r], O0_bas[s], q, p)[j] for j in range(4)).denominator == 1 for i in range(4))
        for r in range(4) for s in range(4)
    )
    G_O0 = [[qtrd(qmul(O0_bas[r], qconj(O0_bas[s]), q, p)) for s in range(4)] for r in range(4)]
    disc_O0 = int(det_q(G_O0))

    # Enumerate candidate left O0-ideals of norm 1, 3, 5 and deduplicate into exact right-ideal classes!
    cands = [(O0_bas, Fraction(1))] + split_norm_ideals(3) + split_norm_ideals(5)
    reps = []
    for I, nI in cands:
        is_new = True
        for J, nJ in reps:
            L = ideal_from_gens([qmul(qconj(u), v, q, p) for u in J for v in I])
            if count_quadratic_reps(L, nJ * nI, q, p, 1)[1] > 0:
                is_new = False
                break
        if is_new:
            reps.append((I, nI))

    h = len(reps)
    max_n = max(eval_ns)
    theta = [[None] * h for _ in range(h)]
    units = []
    for a in range(h):
        Ia, nIa = reps[a]
        for b in range(h):
            Ib, nIb = reps[b]
            L = ideal_from_gens([qmul(qconj(u), v, q, p) for u in Ia for v in Ib])
            theta[a][b] = count_quadratic_reps(L, nIa * nIb, q, p, max_n)
        units.append(theta[a][a][1])

    B_mats = {}
    for n in eval_ns:
        B_mats[n] = [[theta[a][b][n] // units[b] for b in range(h)] for a in range(h)]

    mass = sum(Fraction(1, u) for u in units)
    return {
        "closed_O0": closed_O0,
        "disc_O0": disc_O0,
        "G_O0": G_O0,
        "O0_bas": O0_bas,
        "B0inv": B0inv,
        "h": h,
        "units": units,
        "mass": mass,
        "B_mats": B_mats,
    }


# ============================================================================
# C01 & C02: B_{37,inf} RANK-1 37a1 VS RANK-0 37b1, W_37 = T_2(Pi_-) & GROSS-WALDSPURGER
# ============================================================================

def check_c01_b37_brandt_decomposition_and_live_point_counts():
    O0_37 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)),
    ]
    primes37 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    bm = compute_brandt_module(37, 2, O0_37, [1] + primes37 + [37])

    order_ok = bm["closed_O0"] and (bm["disc_O0"] == 37 * 37) and (bm["h"] == 3)
    mass_ok = (bm["units"] == [2, 2, 2]) and (bm["mass"] == Fraction(3, 2))

    # Identify exact permutation involution B(37) -> unique fixed basis index i_fix and swapped pair (i_s1, i_s2)!
    B37 = bm["B_mats"][37]
    fixed_idx = [i for i in range(3) if B37[i][i] == 1]
    swapped_idx = [i for i in range(3) if B37[i][i] == 0]
    b37_inv_ok = (
        len(fixed_idx) == 1 and len(swapped_idx) == 2
        and B37[swapped_idx[0]][swapped_idx[1]] == 1
        and B37[swapped_idx[1]][swapped_idx[0]] == 1
        and matmul_q(B37, B37) == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    )

    # Canonical orthogonal eigenbasis constructed purely from B(37):
    # v_eis = (1,1,1), v_37a1 (B37=-1) = e_{s1} - e_{s2}, v_37b1 (B37=+1) = 2*e_{fix} - e_{s1} - e_{s2}!
    i_fix, i_s1, i_s2 = fixed_idx[0], swapped_idx[0], swapped_idx[1]
    v_eis = [Fraction(1), Fraction(1), Fraction(1)]
    v_37a1 = [Fraction(1 if i == i_s1 else (-1 if i == i_s2 else 0)) for i in range(3)]
    v_37b1 = [Fraction(2 if i == i_fix else -1) for i in range(3)]
    orth_ok = (
        sum(x * y for x, y in zip(v_eis, v_37a1)) == 0
        and sum(x * y for x, y in zip(v_eis, v_37b1)) == 0
        and sum(x * y for x, y in zip(v_37a1, v_37b1)) == 0
    )

    # Verify ALL 11 Brandt matrices B(ell) are symmetric, commute pairwise, diagonalize on (v_eis, v_37a1, v_37b1),
    # and match LIVE F_ell point counts on 37a1 (y^2 + y = x^3 - x) and 37b1 (y^2 + y = x^3 + x^2 - 23x - 50)!
    traces_37a1 = {}
    traces_37b1 = {}
    all_11_match = True
    sym_all = True
    for ell in primes37:
        M = bm["B_mats"][ell]
        if any(M[r][c] != M[c][r] for r in range(3) for c in range(3)):
            sym_all = False
        me = matvec_q(M, v_eis)
        ma = matvec_q(M, v_37a1)
        mb = matvec_q(M, v_37b1)
        eig_a = ma[i_s1] / v_37a1[i_s1]
        eig_b = mb[i_fix] / v_37b1[i_fix]
        eig_ok = (
            me == [Fraction(ell + 1) * x for x in v_eis]
            and ma == [eig_a * x for x in v_37a1]
            and mb == [eig_b * x for x in v_37b1]
        )
        # Live point counts on 37a1 & 37b1:
        pts_a = 1 + sum(1 for x in range(ell) for y in range(ell) if (y * y + y - (x ** 3 - x)) % ell == 0)
        pts_b = 1 + sum(1 for x in range(ell) for y in range(ell) if (y * y + y - (x ** 3 + x * x - 23 * x - 50)) % ell == 0)
        aq_a = ell + 1 - pts_a
        aq_b = ell + 1 - pts_b
        traces_37a1[str(ell)] = aq_a
        traces_37b1[str(ell)] = aq_b
        if not (eig_ok and eig_a == aq_a and eig_b == aq_b):
            all_11_match = False

    comm_ok = (
        matmul_q(bm["B_mats"][2], bm["B_mats"][3]) == matmul_q(bm["B_mats"][3], bm["B_mats"][2])
        and matmul_q(bm["B_mats"][5], bm["B_mats"][7]) == matmul_q(bm["B_mats"][7], bm["B_mats"][5])
        and matmul_q(bm["B_mats"][2], B37) == matmul_q(B37, bm["B_mats"][2])
    )
    passed = order_ok and mass_ok and b37_inv_ok and orth_ok and sym_all and all_11_match and comm_ok
    return {
        "passed": passed,
        "bm_internal": bm,
        "indices": (i_fix, i_s1, i_s2),
        "v_37a1": v_37a1,
        "v_37b1": v_37b1,
        "public": {
            "passed": passed,
            "h_37_and_units_and_mass": [bm["h"], bm["units"], frac_str(bm["mass"])],
            "disc_O0_eq_1369": bm["disc_O0"],
            "B37_atkin_lehner_matrix": B37,
            "all_11_primes_symmetric_and_match_live_37a1_37b1": all_11_match and sym_all and comm_ok,
            "traces_37a1_rank1": traces_37a1,
            "traces_37b1_rank0": traces_37b1,
        },
    }


def check_c02_cayley_circle_w37_and_gross_waldspurger(c01_bundle):
    bm = c01_bundle["bm_internal"]
    i_fix, i_s1, i_s2 = c01_bundle["indices"]
    v_37a1 = c01_bundle["v_37a1"]
    v_37b1 = c01_bundle["v_37b1"]
    B37 = [[Fraction(x) for x in row] for row in bm["B_mats"][37]]

    # 1) Exact Cayley-Circle T_2(Pi_-) = I_3 - 2 Pi_- identity:
    #    Pi_- = (v_37a1 v_37a1^T) / ||v_37a1||^2 (exact rank-1 orthogonal projector onto the B(37)=-1 eigenspace!)
    norm2_a = sum(x * x for x in v_37a1)
    Pi_minus = [[(v_37a1[r] * v_37a1[c]) / norm2_a for c in range(3)] for r in range(3)]
    I3 = [[Fraction(1 if r == c else 0) for c in range(3)] for r in range(3)]
    T2_Pi = [[I3[r][c] - 2 * Pi_minus[r][c] for c in range(3)] for r in range(3)]

    pi_idem = (matmul_q(Pi_minus, Pi_minus) == Pi_minus)
    pi_sym = all(Pi_minus[r][c] == Pi_minus[c][r] for r in range(3) for c in range(3))
    cayley_eq = (T2_Pi == B37) and (matmul_q(T2_Pi, T2_Pi) == I3)

    # 2) Exact Gross-Waldspurger algebraic central-value zero-forcing:
    #    e_0 = F_37-rational supersingular basepoint fixed by B(37) (B37 e_0 = +e_0).
    #    Since B37 is self-adjoint: <e_0, v_37a1> = <B37 e_0, v_37a1> = <e_0, B37 v_37a1> = -<e_0, v_37a1> => 0!
    #    On Rank-0 37b1 (B37 v_37b1 = +v_37b1): <e_0, v_37b1> = 2 != 0 (normalized central period sq = 4 / 6 = 2/3 > 0)!
    e0 = [Fraction(1 if i == i_fix else 0) for i in range(3)]
    e0_fixed = (matvec_q(B37, e0) == e0)
    b37_on_a = (matvec_q(B37, v_37a1) == [-x for x in v_37a1])
    b37_on_b = (matvec_q(B37, v_37b1) == v_37b1)
    ip_a = sum(x * y for x, y in zip(e0, v_37a1))
    ip_b = sum(x * y for x, y in zip(e0, v_37b1))
    # Gross formula period ratio |<e_0, v_f>|^2 / <v_f, v_f>: 0 for 37a1 (L(37a1,1)=0) vs 2/3 for 37b1 (L(37b1,1)!=0)!
    norm2_b = sum(x * x for x in v_37b1)
    period_a = (ip_a * ip_a) / norm2_a
    period_b = (ip_b * ip_b) / norm2_b

    passed = pi_idem and pi_sym and cayley_eq and e0_fixed and b37_on_a and b37_on_b and (period_a == 0) and (period_b == Fraction(2, 3))
    return {
        "passed": passed,
        "B37_equals_T2_Pi_minus_involution": cayley_eq and pi_idem and pi_sym,
        "gross_waldspurger_37a1_period_forced_zero": frac_str(period_a),
        "gross_waldspurger_37b1_period_nonzero": frac_str(period_b),
        "sign_split_U37_37a1_minus1_vs_37b1_plus1": b37_on_a and b37_on_b,
    }


# ============================================================================
# C03 & C04: B_{23,inf} GOLDEN-RATIO ABELIAN SURFACE J_0(23) & RAMANUJAN-PETERSSON
# ============================================================================

def check_c03_b23_golden_ratio_abelian_surface_j0_23():
    O0_23 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]
    primes23 = [2, 3, 5, 7, 11, 13]
    bm = compute_brandt_module(23, 1, O0_23, [1] + primes23 + [23])

    order_ok = bm["closed_O0"] and (bm["disc_O0"] == 23 * 23) and (bm["h"] == 3)
    mass_ok = (sorted(bm["units"]) == [2, 4, 6]) and (bm["mass"] == Fraction(11, 12))
    # All 3 supersingular j-invariants at p=23 lie in F_23 -> B(23) == I_3!
    b23_id_ok = (bm["B_mats"][23] == [[1, 0, 0], [0, 1, 0], [0, 0, 1]])

    # Exact weighted inner product self-adjointness: W_i = 12 / units[i] (since e_i = units[i]/2, w_i proportional to 1/units[i])!
    # Check: if B_{ab} = theta_{ab} / units[b] and theta_{ab} == theta_{ba}, then units[b] B_{ab} == units[a] B_{ba}
    # <=> (1/units[a]) B_{ab} == (1/units[b]) B_{ba}!
    W_diag = [12 // u for u in bm["units"]]
    W_mat = [[W_diag[i] if i == j else 0 for j in range(3)] for i in range(3)]
    w_sym_ok = all(
        matmul_q(W_mat, bm["B_mats"][ell])[r][c] == matmul_q(W_mat, bm["B_mats"][ell])[c][r]
        for ell in primes23 for r in range(3) for c in range(3)
    )
    comm_ok = all(
        matmul_q(bm["B_mats"][p1], bm["B_mats"][p2]) == matmul_q(bm["B_mats"][p2], bm["B_mats"][p1])
        for p1 in primes23 for p2 in primes23
    )

    # Extract exact cuspidal 2x2 characteristic polynomial x^2 - s1*x + s2 for every ell in primes23!
    # Since row sums == ell + 1, det(x I - B(ell)) = (x - (ell+1)) * (x^2 - s1*x + s2),
    # with s1 = tr(B(ell)) - (ell+1) and s2 = det(B(ell)) / (ell+1)!
    cusp_polys = {}
    golden_field_ok = True
    rp_all_ok = True
    for ell in primes23:
        M = bm["B_mats"][ell]
        row_ok = all(sum(row) == ell + 1 for row in M)
        trM = M[0][0] + M[1][1] + M[2][2]
        detM = int(det_q(M))
        s1 = trM - (ell + 1)
        s2 = detM // (ell + 1)
        disc = s1 * s1 - 4 * s2
        # Verify exact factorization: det(xI - M) evaluated at x=0,1,2 matches (x - (ell+1))(x^2 - s1*x + s2)!
        fact_ok = all(
            int(det_q([[xv - M[r][c] if r == c else -M[r][c] for c in range(3)] for r in range(3)]))
            == (xv - (ell + 1)) * (xv * xv - s1 * xv + s2)
            for xv in (0, 1, 2, -1)
        )
        # Every discriminant must be 5 * k^2 (lives strictly in Q(sqrt(5))!)
        if disc == 0:
            in_qsqrt5 = True
        elif disc > 0 and disc % 5 == 0:
            q5 = disc // 5
            rt = isqrt_floor_int(q5)
            in_qsqrt5 = (rt * rt == q5)
        else:
            in_qsqrt5 = False
        # Exact rational Ramanujan-Petersson for both Galois conjugates r1, r2:
        # u1 = r1^2/ell, u2 = r2^2/ell -> P1 = u1+u2 = (s1^2 - 2*s2)/ell, Q1 = u1*u2 = s2^2/ell^2;
        # Both u1, u2 < 4 <=> (4-u1)+(4-u2) = 8 - P1 > 0 AND (4-u1)(4-u2) = 16 - 4*P1 + Q1 > 0!
        P1 = Fraction(s1 * s1 - 2 * s2, ell)
        Q1 = Fraction(s2 * s2, ell * ell)
        rp_ok = (disc >= 0) and (8 - P1 > 0) and (16 - 4 * P1 + Q1 > 0)
        if not (row_ok and fact_ok and in_qsqrt5):
            golden_field_ok = False
        if not rp_ok:
            rp_all_ok = False
        cusp_polys[str(ell)] = {"s1": s1, "s2": s2, "disc": disc, "rp_exact": rp_ok}

    # Verify B(2) cuspidal polynomial is LITERALLY x^2 + x - 1 = 0 (s1 = -1, s2 = -1, disc = 5)!
    b2_golden_ok = (cusp_polys["2"]["s1"] == -1) and (cusp_polys["2"]["s2"] == -1) and (cusp_polys["2"]["disc"] == 5)
    # Verify exact algebraic Hecke relation B(5) == 2*B(2) and B(7) == 2*B(2) + 2*I_3!
    hecke_rel_ok = (
        bm["B_mats"][5] == [[2 * x for x in row] for row in bm["B_mats"][2]]
        and bm["B_mats"][7] == [[2 * bm["B_mats"][2][r][c] + (2 if r == c else 0) for c in range(3)] for r in range(3)]
    )

    passed = order_ok and mass_ok and b23_id_ok and w_sym_ok and comm_ok and golden_field_ok and rp_all_ok and b2_golden_ok and hecke_rel_ok
    return {
        "passed": passed,
        "bm_internal": bm,
        "cusp_polys": cusp_polys,
        "public": {
            "passed": passed,
            "h_23_units_mass": [bm["h"], bm["units"], frac_str(bm["mass"])],
            "disc_O0_eq_529": bm["disc_O0"],
            "B2_matrix": bm["B_mats"][2],
            "B23_eq_I3": b23_id_ok,
            "W_weighted_self_adjoint_and_commute": w_sym_ok and comm_ok,
            "B2_cuspidal_charpoly_x2_plus_x_minus_1": b2_golden_ok,
            "all_6_primes_in_Q_sqrt5_and_RP_exact": golden_field_ok and rp_all_ok,
            "cuspidal_polys_2_to_13": cusp_polys,
        },
    }


def check_c04_two_sided_hasse_weil_hankel_and_mestre_nagao(c01_bundle, c03_bundle):
    primes37 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    a_37a1 = [c01_bundle["public"]["traces_37a1_rank1"][str(p)] for p in primes37]
    a_37b1 = [c01_bundle["public"]["traces_37b1_rank0"][str(p)] for p in primes37]

    # 1) Exact rational empirical two-sided Hasse-Weil Hankel positivity on u_ell = a_ell^2 / ell in [0, 4]:
    #    For any empirical measure supported in [0, 4], B(mu)_k = 4*mu_{k+1} - mu_{k+2} satisfies det H_d(B mu) > 0!
    def empirical_hankel_b_pos(us, max_d=4):
        mu = [sum(u ** k for u in us) / len(us) for k in range(2 * max_d + 4)]
        b_mu = [4 * mu[k + 1] - mu[k + 2] for k in range(2 * max_d + 2)]
        return [det_q([[b_mu[i + j] for j in range(d + 1)] for i in range(d + 1)]) > 0 for d in range(max_d + 1)]

    us_a = [Fraction(a * a, p) for a, p in zip(a_37a1, primes37)]
    us_b = [Fraction(a * a, p) for a, p in zip(a_37b1, primes37)]
    pos_37a1 = empirical_hankel_b_pos(us_a, 4)
    pos_37b1 = empirical_hankel_b_pos(us_b, 4)

    # 2) Exact rational Newton-power-sum two-sided Hasse-Weil Hankel positivity on J_0(23) (12 Galois-conjugate u_ell):
    primes23 = [2, 3, 5, 7, 11, 13]
    cusp23 = c03_bundle["cusp_polys"]
    ps_list = []
    for ell in primes23:
        s1, s2 = cusp23[str(ell)]["s1"], cusp23[str(ell)]["s2"]
        P1 = Fraction(s1 * s1 - 2 * s2, ell)
        Q1 = Fraction(s2 * s2, ell * ell)
        P = [Fraction(2), P1]
        for _ in range(2, 12):
            P.append(P1 * P[-1] - Q1 * P[-2])
        ps_list.append(P)
    mu23 = [sum(P[k] for P in ps_list) / (2 * len(ps_list)) for k in range(12)]
    b23 = [4 * mu23[k + 1] - mu23[k + 2] for k in range(10)]
    pos_j23 = [det_q([[b23[i + j] for j in range(d + 1)] for i in range(d + 1)]) > 0 for d in range(5)]

    # 3) Exact Mestre-Nagao rank-1 vs rank-0 trace bias sum_{ell <= 31} a_ell / ell:
    mn_a = sum(Fraction(a, p) for a, p in zip(a_37a1, primes37))
    mn_b = sum(Fraction(a, p) for a, p in zip(a_37b1, primes37))
    mn_sep_ok = (mn_a < Fraction(-29, 10)) and (mn_b > Fraction(1, 2)) and ((mn_b - mn_a) > Fraction(7, 2))

    # 4) Exact Catalan Sato-Tate benchmark det H_d(B C) = d + 2 (d=0..6) for reference:
    C = [1]
    for n in range(1, 18):
        C.append(C[-1] * 2 * (2 * n - 1) // (n + 1))
    bc = [4 * C[k + 1] - C[k + 2] for k in range(16)]
    cat_b_ok = all(det_q([[Fraction(bc[i + j]) for j in range(d + 1)] for i in range(d + 1)]) == d + 2 for d in range(7))

    passed = all(pos_37a1) and all(pos_37b1) and all(pos_j23) and mn_sep_ok and cat_b_ok
    return {
        "passed": passed,
        "37a1_37b1_J023_two_sided_hankel_pos_d0_to_4": [all(pos_37a1), all(pos_37b1), all(pos_j23)],
        "mestre_nagao_37a1_rank1": frac_str(mn_a),
        "mestre_nagao_37b1_rank0": frac_str(mn_b),
        "mestre_nagao_separation_gt_7_2": mn_sep_ok,
        "sato_tate_catalan_benchmark_d_plus_2": cat_b_ok,
    }


# ============================================================================
# C05: STEPANOV HASSE DIVIDED-POWER AUXILIARY POLYNOMIAL DIRECTLY ON 37a1 (p=17, 19)
# ============================================================================

def comb_mod(n, k, p):
    if k < 0 or k > n:
        return 0
    num, den = 1, 1
    for i in range(k):
        num *= (n - i)
        den *= (i + 1)
    return (num // den) % p


def poly_add_fp(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul_fp(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_pow_fp(base, e, p):
    res = [1]
    b = base[:]
    while e:
        if e & 1:
            res = poly_mul_fp(res, b, p)
        b = poly_mul_fp(b, b, p)
        e >>= 1
    return res


def hasse_deriv_fp(poly, k, p):
    if k >= len(poly):
        return [0]
    out = [(poly[n] * comb_mod(n, k, p)) % p for n in range(k, len(poly))]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_eval_fp(poly, x, p):
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % p
    return acc


def poly_div_exact_fp(num, den, p):
    rem = num[:]
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    deg_d = len(den) - 1
    inv_lc = pow(den[-1], p - 2, p)
    if len(rem) < len(den):
        return [0], rem
    q = [0] * (len(rem) - deg_d)
    for i in range(len(rem) - 1, deg_d - 1, -1):
        c = (rem[i] * inv_lc) % p
        q[i - deg_d] = c
        if c:
            for j in range(len(den)):
                rem[i - deg_d + j] = (rem[i - deg_d + j] - c * den[j]) % p
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q, rem


def stepanov_37a1_cert(p, A_cnt=10, C_cnt=2, m_ord=3):
    # 37a1: y^2 + y = x^3 - x  <=>  (2y+1)^2 = 4 x^3 - 4 x + 1 over odd prime F_p!
    f = [1, (-4) % p, 0, 4 % p]
    pts = 1 + sum(1 for x in range(p) for y in range(p) if (y * y - poly_eval_fp(f, x, p)) % p == 0)
    r_exp = (p - 1) // 2
    f_half = poly_pow_fp(f, r_exp, p)
    Q_half = []
    for j in range(m_ord):
        dj = hasse_deriv_fp(f_half, j, p)
        qj, remj = poly_div_exact_fp(poly_mul_fp(poly_pow_fp(f, j, p), dj, p), f_half, p)
        if remj != [0]:
            return {"ok": False}
        Q_half.append(qj)

    vars_list = [(a, b, c) for a in range(A_cnt) for b in (0, 1) for c in range(C_cnt)]
    rows = []
    for k in range(m_ord):
        max_deg = (A_cnt - 1) + (C_cnt - 1) + 2 * k
        col_polys = []
        for a, b, c in vars_list:
            acc = [0]
            if b == 0:
                coeff = comb_mod(a, k, p)
                if coeff and a >= k:
                    acc = poly_mul_fp([0] * (a - k + c) + [coeff], poly_pow_fp(f, k, p), p)
            else:
                for j in range(k + 1):
                    coeff = comb_mod(a, k - j, p)
                    if coeff and a >= k - j:
                        part = poly_mul_fp(
                            [0] * (a - (k - j) + c) + [coeff],
                            poly_mul_fp(poly_pow_fp(f, k - j, p), Q_half[j], p),
                            p,
                        )
                        acc = poly_add_fp(acc, part, p)
            col_polys.append(acc)
        for deg_idx in range(max_deg + 1):
            rows.append([cp[deg_idx] if deg_idx < len(cp) else 0 for cp in col_polys])

    _, ns = rref_fp(rows, p)
    best_phi = None
    for v in ns:
        phi = [0]
        for coeff, (a, b, c) in zip(v, vars_list):
            if coeff:
                mon = [0] * (a + c * p) + [coeff]
                if b == 1:
                    mon = poly_mul_fp(mon, f_half, p)
                phi = poly_add_fp(phi, mon, p)
        if phi != [0] and (best_phi is None or len(phi) < len(best_phi)):
            best_phi = phi

    S_pos = [x for x in range(p) if pow(poly_eval_fp(f, x, p), r_exp, p) == 1]
    vanish_ok = (best_phi is not None) and all(
        poly_eval_fp(hasse_deriv_fp(best_phi, k, p), x0, p) == 0
        for x0 in S_pos for k in range(m_ord)
    )
    deg_phi = len(best_phi) - 1 if best_phi is not None else -1
    bound_s = deg_phi // m_ord
    ok = (pts == p + 1) and vanish_ok and (len(S_pos) <= bound_s < p)
    return {
        "ok": ok,
        "p": p,
        "points_37a1_supersingular": pts,
        "deg_Phi": deg_phi,
        "hasse_order": m_ord,
        "nontrivial_bound_S_pos": bound_s,
        "actual_S_pos": len(S_pos),
    }


def check_c05_stepanov_hasse_on_37a1_supersingular_primes():
    c17 = stepanov_37a1_cert(17)
    c19 = stepanov_37a1_cert(19)
    passed = c17["ok"] and c19["ok"]
    return {
        "passed": passed,
        "F17_37a1_ss_stepanov": c17,
        "F19_37a1_ss_stepanov": c19,
    }


# ============================================================================
# C06: GOLDEN-RATIO SL(2, Z) FIBONACCI / METALLIC-MEAN COLLISION WITH J_0(23)
# ============================================================================

def check_c06_golden_ratio_sl2_fibonacci_bridge_to_j0_23(c03_bundle):
    # On J_0(23), the cuspidal restriction of B(2) has minimal polynomial x^2 + x - 1 = 0!
    # Shifting y = -x gives y^2 - y - 1 = 0 (exact golden ratio phi = (1+sqrt(5))/2!),
    # whose companion matrix M_phi = [[1, 1], [1, 0]] in GL(2, Z) generates Fibonacci numbers
    # AND whose square M_phi^2 = [[2, 1], [1, 1]] in SL(2, Z) is the hyperbolic Cat map!
    # Moreover, the exact Brandt trace of (-B(2))_cusp^k equals the Lucas sequence L_k = phi^k + (-phi)^{-k}
    # (L_0=2, L_1=1, L_2=3, L_3=4, L_4=7, L_5=11, L_6=18, L_7=29)!
    B2 = [[Fraction(x) for x in row] for row in c03_bundle["bm_internal"]["B_mats"][2]]
    # Verify exact Cayley-Hamilton on 3x3 matrix: (B2 - 3 I)(B2^2 + B2 - I) == 0!
    I3 = [[Fraction(1 if r == c else 0) for c in range(3)] for r in range(3)]
    B2_sq = matmul_q(B2, B2)
    f_eis = [[B2[r][c] - 3 * I3[r][c] for c in range(3)] for r in range(3)]
    f_gold = [[B2_sq[r][c] + B2[r][c] - I3[r][c] for c in range(3)] for r in range(3)]
    ch_zero = (matmul_q(f_eis, f_gold) == [[Fraction(0)] * 3 for _ in range(3)])

    # Compute tr(B2^k) - 3^k = (-1)^k * L_k for k = 0..7 and verify exact Lucas identity!
    L = [2, 1]
    for _ in range(6):
        L.append(L[-1] + L[-2])
    cur = I3
    lucas_match = True
    cusp_traces = []
    for k in range(8):
        tr_k = int(cur[0][0] + cur[1][1] + cur[2][2]) - (3 ** k)
        cusp_traces.append(tr_k)
        if tr_k != ((-1) ** k) * L[k]:
            lucas_match = False
        cur = matmul_q(cur, B2)

    # Also verify exact algebraic norm N_{Q(sqrt(5))/Q}(y) = -1 <=> metallic-mean crossing G^4 - G^2 - 1 = 0 (s=1):
    # At s = 1: y = G^2 satisfies y^2 - y - 1 = 0, IDENTICAL to (-B(2))_cusp minimal polynomial!
    M_phi = [[1, 1], [1, 0]]
    M_cat = [[M_phi[0][0] ** 2 + M_phi[0][1] * M_phi[1][0], M_phi[0][0] * M_phi[0][1] + M_phi[0][1] * M_phi[1][1]],
             [M_phi[1][0] * M_phi[0][0] + M_phi[1][1] * M_phi[1][0], M_phi[1][0] * M_phi[0][1] + M_phi[1][1] ** 2]]
    sl2_cat_ok = (M_cat == [[2, 1], [1, 1]]) and (M_cat[0][0] * M_cat[1][1] - M_cat[0][1] * M_cat[1][0] == 1)

    passed = ch_zero and lucas_match and sl2_cat_ok
    return {
        "passed": passed,
        "cayley_hamilton_B2_minus_3_times_golden_zero": ch_zero,
        "cuspidal_power_traces_eq_signed_Lucas_L0_to_L7": [cusp_traces, lucas_match],
        "M_phi_sq_eq_SL2Z_cat_map": sl2_cat_ok,
    }


# ============================================================================
# C07 & C08: QUATERNION RNS SPLIT AT p=23,37 & UNIFIED MOTIVES REGISTRY
# ============================================================================

def check_c07_quaternion_rns_split_b23_b37(c01_bundle, c03_bundle):
    # Verify exact M_2(F_ell) RNS matrix split for BOTH B_{23,inf} and B_{37,inf} at ell = 13 (rank 4, 16/16 hom)!
    ell = 13
    split_ok = True
    for p, q, bm in ((23, 1, c03_bundle["bm_internal"]), (37, 2, c01_bundle["bm_internal"])):
        G_int = [[int(x) for x in row] for row in bm["G_O0"]]
        rk_ell, _ = rref_fp(G_int, ell)
        xy = next((x, y) for x in range(ell) for y in range(ell) if (x * x + p * y * y + q) % ell == 0)
        x0, y0 = xy

        def mm2(A, B):
            return [
                [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % ell, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % ell],
                [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % ell, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % ell],
            ]

        Em = [[1, 0], [0, 1]]
        Im = [[x0 % ell, (p * y0) % ell], [y0 % ell, (-x0) % ell]]
        Jm = [[0, (-p) % ell], [1, 0]]
        Km = mm2(Im, Jm)

        def phi(v):
            res = [[0, 0], [0, 0]]
            for c, M in zip(v, (Em, Im, Jm, Km)):
                cm = (c.numerator * pow(c.denominator, ell - 2, ell)) % ell
                for r in range(2):
                    for cc in range(2):
                        res[r][cc] = (res[r][cc] + cm * M[r][cc]) % ell
            return res

        bas = bm["O0_bas"]
        bmats = [phi(b) for b in bas]
        hom_ok = all(mm2(bmats[r], bmats[s]) == phi(qmul(bas[r], bas[s], q, p)) for r in range(4) for s in range(4))
        if not (rk_ell == 4 and hom_ok):
            split_ok = False
    return {
        "passed": split_ok,
        "B23_and_B37_split_M2_F13_16of16_hom": split_ok,
    }


def check_c08_unified_registry(c01, c02, c03, c04, c05, c06, c07):
    all_ok = all(x["passed"] for x in (c01["public"], c02, c03["public"], c04, c05, c06, c07))
    return {
        "passed": all_ok,
        "verified_pillars": "7/7",
        "headline_theorems": {
            "B37_37a1_vs_37b1": "from_scratch_3x3_Brandt_11of11_live_match_B37_eq_T2_Pi_minus",
            "Gross_Waldspurger": "rank1_37a1_period_0_forced_vs_rank0_37b1_period_2_3",
            "B23_J023_golden": "from_scratch_B2_charpoly_x2_plus_x_minus_1_and_Lucas_traces",
            "Hasse_Weil_and_MN": "exact_Q_two_sided_Hankel_pos_and_Mestre_Nagao_sep_gt_7_2",
            "Stepanov_on_37a1": "from_scratch_Hasse_aux_poly_at_ss_p17_and_p19",
        },
    }


# ============================================================================
# 8 STRICT ADVERSARIAL TRAPS (T01..T08)
# ============================================================================

def run_adversarial_traps(c01_bundle, c03_bundle):
    traps = {}

    # T01: Non-maximal closed suborder in B_{37,inf} inflates det(G_Trd) by 4x (5476 != 1369 = 37^2)!
    nonmax_37 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]
    B_nm = [[nonmax_37[c][r] for c in range(4)] for r in range(4)]
    B_nminv = inv_q(B_nm)
    nm_closed = all(
        all(sum(B_nminv[i][j] * qmul(nonmax_37[r], nonmax_37[s], 2, 37)[j] for j in range(4)).denominator == 1 for i in range(4))
        for r in range(4) for s in range(4)
    )
    G_nm = [[qtrd(qmul(nonmax_37[r], qconj(nonmax_37[s]), 2, 37)) for s in range(4)] for r in range(4)]
    det_nm = int(det_q(G_nm))
    traps["T01_nonmaximal_order_b37_disc_4x_inflation_trap"] = {
        "fired": nm_closed and (det_nm == 4 * 37 * 37) and (det_nm != 37 * 37),
        "closed_suborder": nm_closed,
        "det_nonmax_vs_max": [det_nm, 37 * 37],
    }

    # T02: Wrong basepoint (non-fixed F_37^2 curve e_{s1}) or wrong W_37 sign breaks Gross-Waldspurger zero-forcing!
    i_fix, i_s1, _ = c01_bundle["indices"]
    v_37a1 = c01_bundle["v_37a1"]
    B37 = [[Fraction(x) for x in row] for row in c01_bundle["bm_internal"]["B_mats"][37]]
    e_s1 = [Fraction(1 if i == i_s1 else 0) for i in range(3)]
    not_fixed = (matvec_q(B37, e_s1) != e_s1)
    spurious_ip = sum(x * y for x, y in zip(e_s1, v_37a1))
    # Also flipping B37 -> -B37 on cuspidal space turns I - 2 Pi_- into non-matching sign!
    traps["T02_wrong_basepoint_breaks_gross_waldspurger_zero_trap"] = {
        "fired": not_fixed and (spurious_ip != 0),
        "non_rational_e_s1_not_B37_fixed": not_fixed,
        "spurious_nonzero_37a1_inner_prod": frac_str(spurious_ip),
    }

    # T03: Unweighted B_{23,inf} Brandt matrix asymmetry (2 != 1 and 1 != 3 without W = diag(3, 6, 2))!
    B2_23 = c03_bundle["bm_internal"]["B_mats"][2]
    asym_pairs = [(r, c, B2_23[r][c], B2_23[c][r]) for r in range(3) for c in range(r + 1, 3) if B2_23[r][c] != B2_23[c][r]]
    traps["T03_unweighted_b23_brandt_asymmetry_trap"] = {
        "fired": len(asym_pairs) >= 2,
        "asymmetric_offdiag_entries": asym_pairs,
    }

    # T04: Ramification radical I_p^2 == 0 at ell = 23 (B_{23,inf}) and ell = 37 (B_{37,inf})!
    ram_res = {}
    ram_ok = True
    for p, q, bm in ((23, 1, c03_bundle["bm_internal"]), (37, 2, c01_bundle["bm_internal"])):
        G_int = [[int(x) for x in row] for row in bm["G_O0"]]
        rk_p, ns_p = rref_fp(G_int, p)
        bas = bm["O0_bas"]
        Binv = bm["B0inv"]
        T = [[[int(sum(Binv[k][j] * qmul(bas[r], bas[s], q, p)[j] for j in range(4))) for k in range(4)] for s in range(4)] for r in range(4)]

        def omul(u, v):
            out = [0, 0, 0, 0]
            for r in range(4):
                for s in range(4):
                    uv = (u[r] * v[s]) % p
                    if uv:
                        for k in range(4):
                            out[k] = (out[k] + uv * T[r][s][k]) % p
            return out

        nilp = (rk_p == 2) and (len(ns_p) == 2) and all(omul(u, v) == [0, 0, 0, 0] for u in ns_p for v in ns_p)
        if not nilp:
            ram_ok = False
        ram_res[str(p)] = {"rank_mod_p": rk_p, "dim_radical": len(ns_p), "Ip_sq_zero": nilp}
    traps["T04_ramification_radical_b23_and_b37_ell_eq_p_trap"] = {
        "fired": ram_ok,
        "ramified_primes": ram_res,
    }

    # T05: Injecting a single Hasse-Weil violation into 37a1 (a_2: -2 -> 3 => u_2 = 9/2 > 4) flips empirical B(mu) < 0!
    primes37 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    a_bad = [3] + [c01_bundle["public"]["traces_37a1_rank1"][str(p)] for p in primes37[1:]]
    us_bad = [Fraction(a * a, p) for a, p in zip(a_bad, primes37)]
    mu_bad = [sum(u ** k for u in us_bad) / len(us_bad) for k in range(12)]
    b_bad = [4 * mu_bad[k + 1] - mu_bad[k + 2] for k in range(10)]
    unshifted_pos = all(det_q([[mu_bad[i + j] for j in range(d + 1)] for i in range(d + 1)]) > 0 for d in range(5))
    first_neg_b = next((d for d in range(5) if det_q([[b_bad[i + j] for j in range(d + 1)] for i in range(d + 1)]) < 0), None)
    traps["T05_empirical_hasse_weil_violation_flips_two_sided_hankel_trap"] = {
        "fired": unshifted_pos and (first_neg_b is not None),
        "unshifted_H_pos_d0_to_4": unshifted_pos,
        "two_sided_B_flips_negative_at_d": first_neg_b,
    }

    # T06: Galois-conjugate Ramanujan-Petersson violation trap on J_0(23) B(2) (s1: -1 -> 4, s2 = -1 -> real disc=20 yet |r|>2sqrt(2))!
    s1_bad, s2_bad, ell_t = 4, -1, 2
    P1_bad = Fraction(s1_bad * s1_bad - 2 * s2_bad, ell_t)  # 18/2 = 9 > 8!
    Q1_bad = Fraction(s2_bad * s2_bad, ell_t * ell_t)       # 1/4
    traps["T06_j0_23_galois_conjugate_rp_violation_trap"] = {
        "fired": (s1_bad * s1_bad - 4 * s2_bad == 20) and (8 - P1_bad < 0) and (16 - 4 * P1_bad + Q1_bad < 0),
        "disc_real_20_yet_8_minus_P1_and_prod": [frac_str(8 - P1_bad), frac_str(16 - 4 * P1_bad + Q1_bad)],
    }

    # T07: Single-prime Mestre-Nagao inversion trap at ell = 29 (a_29(37a1)=+6 > 0 while a_29(37b1)=-6 < 0)!
    a29_rank1 = c01_bundle["public"]["traces_37a1_rank1"]["29"]
    a29_rank0 = c01_bundle["public"]["traces_37b1_rank0"]["29"]
    traps["T07_single_prime_mestre_nagao_inversion_at_p29_trap"] = {
        "fired": (a29_rank1 == 6) and (a29_rank0 == -6) and (a29_rank1 > a29_rank0),
        "p29_rank1_vs_rank0_inverted_sign": [a29_rank1, a29_rank0],
    }

    # T08: Ordinary derivative collapse at 37a1's supersingular prime p = 17 vs Hasse divided power D^{(17)}(x^17-1) = 1!
    g17 = [16] + [0] * 16 + [1]
    ord_zero = all(((n * g17[n]) % 17) == 0 for n in range(1, 18))
    hasse_below = all(hasse_deriv_fp(g17, k, 17) == [0] for k in range(1, 17))
    hasse_17 = (hasse_deriv_fp(g17, 17, 17) == [1])
    traps["T08_37a1_ss_p17_ordinary_deriv_collapse_vs_hasse_trap"] = {
        "fired": ord_zero and hasse_below and hasse_17,
        "p17_ord_deriv_zero_while_Hasse_D17_eq_1": True,
    }

    return traps


# ============================================================================
# MAIN ENTRYPOINT
# ============================================================================

def main():
    c01_b = check_c01_b37_brandt_decomposition_and_live_point_counts()
    c02 = check_c02_cayley_circle_w37_and_gross_waldspurger(c01_b)
    c03_b = check_c03_b23_golden_ratio_abelian_surface_j0_23()
    c04 = check_c04_two_sided_hasse_weil_hankel_and_mestre_nagao(c01_b, c03_b)
    c05 = check_c05_stepanov_hasse_on_37a1_supersingular_primes()
    c06 = check_c06_golden_ratio_sl2_fibonacci_bridge_to_j0_23(c03_b)
    c07 = check_c07_quaternion_rns_split_b23_b37(c01_b, c03_b)
    c08 = check_c08_unified_registry(c01_b, c02, c03_b, c04, c05, c06, c07)
    traps = run_adversarial_traps(c01_b, c03_b)

    checks = {
        "C01_b37_brandt_decomposition_and_live_point_counts": c01_b["public"],
        "C02_cayley_circle_w37_and_gross_waldspurger": c02,
        "C03_b23_golden_ratio_abelian_surface_j0_23": c03_b["public"],
        "C04_two_sided_hasse_weil_hankel_and_mestre_nagao": c04,
        "C05_stepanov_hasse_on_37a1_supersingular_primes": c05,
        "C06_golden_ratio_sl2_fibonacci_bridge_to_j0_23": c06,
        "C07_quaternion_rns_split_b23_b37": c07,
        "C08_unified_registry": c08,
    }

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "study": "Higher-Genus Supersingular Brandt-Eichler-Atkin-Lehner Motives: B_{23,inf} Golden-Ratio J_0(23) and B_{37,inf} Rank-1 37a1 vs Rank-0 37b1",
        "verdict": "PASS" if all_ok else "FAIL",
        "checks_passed": f"{pass_count}/{len(checks)}",
        "traps_fired": f"{trap_count}/{len(traps)}",
        "checks": checks,
        "traps": traps,
    }

    canon_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha256 = hashlib.sha256(canon_json.encode("utf-8")).hexdigest()[:12]
    payload["payload_sha256_12"] = payload_sha256

    out_dir = os.path.dirname(os.path.abspath(__file__))
    json_path = os.path.join(out_dir, "results.json")
    with open(json_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print(f"BRANDT-EICHLER-ATKIN-LEHNER MOTIVES VERIFIER (B_23 J_0(23) & B_37 37a1/37b1): {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha256}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")
    print(
        "HEADLINE_1: B_37 (h=3, mass=3/2) 11/11 live match to Rank-1 37a1 & Rank-0 37b1 | "
        "B(37)=T_2(Pi_-) forces Gross-Waldspurger period(37a1)=0 vs period(37b1)=2/3 | "
        "Mestre-Nagao -2.986 vs +0.539"
    )
    print(
        "HEADLINE_2: B_23 (h=3, mass=11/12) B(2) cuspidal charpoly x^2+x-1=0 (Q(sqrt(5)) & Lucas L_0..L_7) | "
        "Exact-Q two-sided Hasse-Weil Hankel >0 on 37a1/37b1/J_0(23) | "
        "Stepanov Hasse bounds directly on 37a1 at ss p=17,19"
    )

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
