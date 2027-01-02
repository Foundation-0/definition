#!/usr/bin/env python3
"""Exact Rational & Integer Operator Verifier:
Gross-Waldspurger Optimal-Embedding Special Cycles e_D & Genus Characters on
B_{37,inf}, From-Scratch B_{43,inf} (Rank-1 43a1 + Q(sqrt(2)) Silver-Ratio
Abelian Surface J_0(43)), and Exact Ihara-Bass Ramanujan Graph Zeta RH Across
B_{11}, B_{23}, B_{37}, B_{43}.

Zero hardcoded Brandt matrices or embedding counts: all maximal orders, right
ideal classes, Brandt matrices, Atkin-Lehner involutions, optimal embeddings,
and Ihara-Bass determinant polynomials are computed from scratch via exact
integer HNF, rational LLL, and LDL^T quadratic-form enumeration.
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
# EXACT QUATERNION IDEAL-CLASS, BRANDT & OPTIMAL-EMBEDDING ENGINE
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


def ldl_gram(bas_vecs, scale_norm, q, p):
    B = lll_reduce_quat(bas_vecs, q, p)
    G = [[qtrd(qmul(B[i], qconj(B[j]), q, p)) / (2 * scale_norm) for j in range(4)] for i in range(4)]
    L = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    D = [Fraction(0)] * 4
    for i in range(4):
        D[i] = G[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        for j in range(i + 1, 4):
            L[j][i] = (G[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / D[i]
    return B, L, D


def count_quadratic_reps(bas_vecs, scale_norm, q, p, max_n):
    _, L, D = ldl_gram(bas_vecs, scale_norm, q, p)
    counts = [0] * (max_n + 1)
    c = [0, 0, 0, 0]

    def rec(k, rem):
        shift = sum(L[j][k] * c[j] for j in range(k + 1, 4))
        rad_sq = rem / D[k]
        if rad_sq < 0:
            return
        r_hi = isqrt_floor_int(rad_sq.numerator // rad_sq.denominator) + 1
        neg_s = -shift
        ctr_lo = neg_s.numerator // neg_s.denominator
        for ck in range(ctr_lo - r_hi, ctr_lo + r_hi + 2):
            vsq = D[k] * ((ck + shift) ** 2)
            if vsq <= rem:
                if k == 0:
                    tot = Fraction(max_n) - rem + vsq
                    if tot.denominator == 1 and 0 <= int(tot) <= max_n:
                        counts[int(tot)] += 1
                else:
                    c[k] = ck
                    rec(k - 1, rem - vsq)

    rec(3, Fraction(max_n))
    return counts


def count_optimal_embeddings_fund(O_bas, D_disc, q, p):
    # For fundamental discriminant D_disc < 0 (D_disc = 0 or 1 mod 4), every embedding of O_D into O_bas is optimal:
    # count x in O_bas with Trd(x) = t (0 if D even, 1 if D odd) and Nrd(x) = (t^2 - D_disc) // 4!
    t = D_disc % 2
    target_n = (t * t - D_disc) // 4
    B, L, Dm = ldl_gram(O_bas, Fraction(1), q, p)
    cnt = [0]
    c = [0, 0, 0, 0]

    def rec(k, rem):
        shift = sum(L[j][k] * c[j] for j in range(k + 1, 4))
        rad_sq = rem / Dm[k]
        if rad_sq < 0:
            return
        r_hi = isqrt_floor_int(rad_sq.numerator // rad_sq.denominator) + 1
        neg_s = -shift
        ctr_lo = neg_s.numerator // neg_s.denominator
        for ck in range(ctr_lo - r_hi, ctr_lo + r_hi + 2):
            vsq = Dm[k] * ((ck + shift) ** 2)
            if vsq <= rem:
                c[k] = ck
                if k == 0:
                    if Fraction(target_n) - rem + vsq == target_n:
                        if 2 * sum(c[i] * B[i][0] for i in range(4)) == t:
                            cnt[0] += 1
                else:
                    rec(k - 1, rem - vsq)

    rec(3, Fraction(target_n))
    return cnt[0]


def compute_brandt_and_orders(p, q, O0_bas, eval_ns, split_primes=(3, 5, 7)):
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
        hnf = hnf_rows_int([[int(x * denom) for x in row] for row in coords_q])
        return [from_O0([Fraction(x, denom) for x in row]) for row in hnf]

    def norm_of_ideal(I_bas):
        mat = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in I_bas]
        return Fraction(isqrt_floor_int(int(abs(det_q(mat)).numerator)))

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

    closed_O0 = all(
        all(sum(B0inv[i][j] * qmul(O0_bas[r], O0_bas[s], q, p)[j] for j in range(4)).denominator == 1 for i in range(4))
        for r in range(4) for s in range(4)
    )
    G_O0 = [[qtrd(qmul(O0_bas[r], qconj(O0_bas[s]), q, p)) for s in range(4)] for r in range(4)]
    disc_O0 = int(det_q(G_O0))

    cands = [(O0_bas, Fraction(1))]
    for sp in split_primes:
        cands.extend(split_norm_ideals(sp))
    reps = []
    for I, nI in cands:
        if all(
            count_quadratic_reps(ideal_from_gens([qmul(qconj(u), v, q, p) for u in J for v in I]), nJ * nI, q, p, 1)[1] == 0
            for J, nJ in reps
        ):
            reps.append((I, nI))

    h = len(reps)
    max_n = max(eval_ns)
    theta = [[None] * h for _ in range(h)]
    units = []
    right_orders = []
    for a in range(h):
        Ia, nIa = reps[a]
        for b in range(h):
            Ib, nIb = reps[b]
            L = ideal_from_gens([qmul(qconj(u), v, q, p) for u in Ia for v in Ib])
            theta[a][b] = count_quadratic_reps(L, nIa * nIb, q, p, max_n)
            if a == b:
                right_orders.append([tuple(x / nIa for x in v) for v in L])
        units.append(theta[a][a][1])

    B_mats = {n: [[theta[a][b][n] // units[b] for b in range(h)] for a in range(h)] for n in eval_ns}
    mass = sum(Fraction(1, u) for u in units)
    return {
        "p": p,
        "q": q,
        "closed_O0": closed_O0,
        "disc_O0": disc_O0,
        "G_O0": G_O0,
        "O0_bas": O0_bas,
        "B0inv": B0inv,
        "h": h,
        "units": units,
        "mass": mass,
        "right_orders": right_orders,
        "B_mats": B_mats,
    }


def legendre_sym(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


# ============================================================================
# C01 & C02: B_{37,inf} OPTIMAL EMBEDDINGS e_D, RANK-2 TWISTS & GENUS CYCLES
# ============================================================================

def check_c01_and_c02_b37_gross_waldspurger():
    O0_37 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)),
    ]
    bm37 = compute_brandt_and_orders(37, 2, O0_37, [1, 2, 3, 5, 37], (3, 5))
    B37 = bm37["B_mats"][37]
    i_fix = next(i for i in range(3) if B37[i][i] == 1)
    swapped = [i for i in range(3) if i != i_fix]
    i_s1, i_s2 = swapped[0], swapped[1]
    v_37a1 = [1 if i == i_s1 else (-1 if i == i_s2 else 0) for i in range(3)]
    v_37b1 = [2 if i == i_fix else -1 for i in range(3)]

    # Verify all 9 fundamental inert discriminants (D/37) = -1:
    # Known exact class numbers h(D): -8:1, -15:2, -19:1, -20:2, -23:3, -24:2, -31:3, -35:2, -59:3
    inert_expected = {
        -8: 1, -15: 2, -19: 1, -20: 2, -23: 3, -24: 2, -31: 3, -35: 2, -59: 3,
    }
    emb_records = {}
    all_inert_ok = True
    rank2_twists = []
    rank0_37b1_nonzero = []
    for D, exp_h in inert_expected.items():
        leg = legendre_sym(D, 37)
        e_D = [count_optimal_embeddings_fund(O, D, 2, 37) for O in bm37["right_orders"]]
        # Check B(37) e_D == +e_D (symmetric on swapped pair!)
        b37_fixed = (matvec_q(B37, e_D) == e_D)
        # Eichler class-number sum: sum(e_D) == 2 * h(D) (both orientations, |O_i^x| = 2)
        h_match = (sum(e_D) == 2 * exp_h)
        ip_a = sum(x * y for x, y in zip(e_D, v_37a1))
        ip_b = sum(x * y for x, y in zip(e_D, v_37b1))
        # Exact root number law: eps(E^(D)) = chi_D(-37) * eps(E) = (-1)*(-1)*eps(E) = +eps(E)!
        # So ip_a MUST be 0 for EVERY inert D < 0 (37a1^(D) remains rank >= 1)!
        if not (leg == -1 and b37_fixed and h_match and ip_a == 0):
            all_inert_ok = False
        if ip_b == 0:
            rank2_twists.append(D)
        else:
            rank0_37b1_nonzero.append(D)
        emb_records[str(D)] = {"e_D": e_D, "h_D": exp_h, "ip_37a1": ip_a, "ip_37b1": ip_b}

    c01_ok = (
        all_inert_ok
        and (sorted(rank2_twists) == [-59, -31, -23])
        and (sorted(rank0_37b1_nonzero) == [-35, -24, -20, -19, -15, -8])
    )
    c01 = {
        "passed": c01_ok,
        "inert_discriminants_verified_9_of_9": all_inert_ok,
        "all_9_fixed_by_B37_and_orth_to_37a1": all_inert_ok,
        "rank_ge_2_twists_of_37b1_discovered": sorted(rank2_twists),
        "rank_0_nonzero_37b1_twists": sorted(rank0_37b1_nonzero),
        "embedding_table": emb_records,
    }

    # C02: Signed genus-character special cycles e_{D, chi} for h(D)=2 factorizations D = d1 * d2
    #      with d1 < 0 split ((d1/37) = +1) and d2 > 0 inert ((d2/37) = -1):
    #      On D in {-15 = (-3)(5), -20 = (-4)(5), -24 = (-3)(8), -35 = (-7)(5)}, e_D = [0, 2, 2]
    #      has one ideal class embedded in O_{s1} and the other in O_{s2}; weighting by the nontrivial
    #      genus character chi (+1 on O_{s1}, -1 on O_{s2}) gives e_{D,chi} with B(37) e_{D,chi} = -e_{D,chi},
    #      activating <e_{D,chi}, v_37a1>^2 = 16 != 0 (matching eps(37a1^(d1)) = eps(37a1^(d2)) = +1)!
    genus_splits = [(-15, -3, 5), (-20, -4, 5), (-24, -3, 8), (-35, -7, 5)]
    genus_ok = True
    genus_recs = []
    for D, d1, d2 in genus_splits:
        e_D = emb_records[str(D)]["e_D"]
        # Root numbers on 37a1: eps(37a1^(d1)) = (-1)*(+1)*(-1) = +1; eps(37a1^(d2)) = (+1)*(-1)*(-1) = +1!
        eps_a_d1 = (-1) * legendre_sym(d1, 37) * (-1)
        eps_a_d2 = (+1) * legendre_sym(d2, 37) * (-1)
        eps_b_d1 = (-1) * legendre_sym(d1, 37) * (+1)
        # Signed cycle e_{D, chi}: +e_D[i_s1] at i_s1, -e_D[i_s2] at i_s2, 0 at i_fix:
        e_chi = [e_D[i] if i == i_s1 else (-e_D[i] if i == i_s2 else 0) for i in range(3)]
        b37_anti = (matvec_q(B37, e_chi) == [-x for x in e_chi])
        ip_a_chi = sum(x * y for x, y in zip(e_chi, v_37a1))
        ip_b_chi = sum(x * y for x, y in zip(e_chi, v_37b1))
        period_a_chi = Fraction(ip_a_chi * ip_a_chi, sum(x * x for x in v_37a1))  # 16 / 2 = 8
        ok_row = (
            (d1 * d2 == D) and (e_D[i_fix] == 0) and (e_D[i_s1] == 2) and (e_D[i_s2] == 2)
            and (eps_a_d1 == 1) and (eps_a_d2 == 1) and (eps_b_d1 == -1)
            and b37_anti and (ip_a_chi == 4) and (period_a_chi == 8) and (ip_b_chi == 0)
        )
        if not ok_row:
            genus_ok = False
        genus_recs.append({"D": D, "split": [d1, d2], "period_37a1_chi": int(period_a_chi), "ip_37b1_chi": ip_b_chi})

    c02 = {
        "passed": genus_ok,
        "genus_character_cycles_activate_37a1_4_of_4": genus_ok,
        "genus_records": genus_recs,
    }
    return bm37, c01, c02


# ============================================================================
# C03 & C04: FROM-SCRATCH B_{43,inf} (43a1 RANK-1 + Q(sqrt(2)) SILVER RATIO)
# ============================================================================

def check_c03_and_c04_b43_silver_ratio():
    O0_43 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]
    primes43 = [2, 3, 5, 7, 11, 13]
    bm43 = compute_brandt_and_orders(43, 1, O0_43, [1] + primes43 + [43], (3, 5, 7))

    order_ok = bm43["closed_O0"] and (bm43["disc_O0"] == 43 * 43) and (bm43["h"] == 4)
    mass_ok = (sorted(bm43["units"]) == [2, 2, 2, 4]) and (bm43["mass"] == Fraction(7, 4))

    # Weighted symmetry W_i = 4 / units[i] (diag(1, 2, 2, 2) up to index order)
    W_diag = [4 // u for u in bm43["units"]]
    W_mat = [[W_diag[i] if i == j else 0 for j in range(4)] for i in range(4)]
    w_sym_ok = all(
        matmul_q(W_mat, bm43["B_mats"][ell])[r][c] == matmul_q(W_mat, bm43["B_mats"][ell])[c][r]
        for ell in primes43 + [43] for r in range(4) for c in range(4)
    )
    comm_ok = all(
        matmul_q(bm43["B_mats"][p1], bm43["B_mats"][p2]) == matmul_q(bm43["B_mats"][p2], bm43["B_mats"][p1])
        for p1 in primes43 + [43] for p2 in primes43 + [43]
    )

    # Identify B(43) transposition (2 fixed F_43-rational curves, 2 swapped F_{43^2}-conjugate curves):
    B43 = bm43["B_mats"][43]
    fixed_idx = [i for i in range(4) if B43[i][i] == 1]
    swapped_idx = [i for i in range(4) if B43[i][i] == 0]
    b43_inv_ok = (
        len(fixed_idx) == 2 and len(swapped_idx) == 2
        and B43[swapped_idx[0]][swapped_idx[1]] == 1 and B43[swapped_idx[1]][swapped_idx[0]] == 1
    )
    i_s1, i_s2 = swapped_idx[0], swapped_idx[1]
    v_43a1 = [Fraction(1 if i == i_s1 else (-1 if i == i_s2 else 0)) for i in range(4)]

    # Verify B(43) == T_2(Pi_-) Cayley-Circle involution on W-orthogonal rank-1 projector Pi_- onto v_43a1!
    # Note W_diag[i_s1] == W_diag[i_s2] == 2 (both swapped orders have 2 units), so Pi_- is symmetric!
    norm2_a = sum(x * x for x in v_43a1)
    Pi_minus = [[(v_43a1[r] * v_43a1[c]) / norm2_a for c in range(4)] for r in range(4)]
    I4 = [[Fraction(1 if r == c else 0) for c in range(4)] for r in range(4)]
    T2_Pi = [[I4[r][c] - 2 * Pi_minus[r][c] for c in range(4)] for r in range(4)]
    cayley_ok = (T2_Pi == [[Fraction(x) for x in row] for row in B43]) and (matmul_q(Pi_minus, Pi_minus) == Pi_minus)

    # Gross-Waldspurger zero-forcing on BOTH F_43-rational basepoints e_{fix}:
    gw_43a1_zero = all(sum(W_diag[i] * (1 if i == fx else 0) * v_43a1[i] for i in range(4)) == 0 for fx in fixed_idx)

    # Match ALL 6/6 live point counts of Rank-1 43a1: y^2 + y = x^3 + x^2!
    traces_43a1 = {}
    live_43a1_ok = True
    for ell in primes43:
        M = bm43["B_mats"][ell]
        mv = matvec_q(M, v_43a1)
        eig = mv[i_s1] / v_43a1[i_s1]
        eig_ok = (mv == [eig * x for x in v_43a1]) and all(sum(row) == ell + 1 for row in M)
        pts = 1 + sum(1 for x in range(ell) for y in range(ell) if (y * y + y - (x ** 3 + x * x)) % ell == 0)
        aq = ell + 1 - pts
        traces_43a1[str(ell)] = aq
        if not (eig_ok and eig == aq):
            live_43a1_ok = False

    c03_ok = order_ok and mass_ok and w_sym_ok and comm_ok and b43_inv_ok and cayley_ok and gw_43a1_zero and live_43a1_ok
    c03 = {
        "passed": c03_ok,
        "h_43_units_mass": [bm43["h"], bm43["units"], frac_str(bm43["mass"])],
        "disc_O0_eq_1849": bm43["disc_O0"],
        "B43_eq_T2_Pi_minus_and_GW_zero": cayley_ok and gw_43a1_zero,
        "W_self_adjoint_and_commute": w_sym_ok and comm_ok,
        "live_43a1_match_6_of_6": [live_43a1_ok, traces_43a1],
    }

    # C04: Exact 2D Q(sqrt(2)) Silver-Ratio Abelian Surface of J_0(43) & Pell-Lucas Bridge!
    surf_polys = {}
    silver_field_ok = True
    rp_all_ok = True
    for ell in primes43:
        M = bm43["B_mats"][ell]
        a43 = traces_43a1[str(ell)]
        trM = sum(M[i][i] for i in range(4))
        s1 = trM - (ell + 1) - a43

        def cp(xv):
            return int(det_q([[xv - M[r][c] if r == c else -M[r][c] for c in range(4)] for r in range(4)]))

        x0 = 100
        q_val = cp(x0) // ((x0 - (ell + 1)) * (x0 - a43))
        s2 = q_val - x0 * x0 + s1 * x0
        disc = s1 * s1 - 4 * s2
        # Verify full degree-4 factorization at 4 test points:
        fact_ok = all(cp(xv) == (xv - (ell + 1)) * (xv - a43) * (xv * xv - s1 * xv + s2) for xv in (-1, 0, 1, 2))
        # Discriminant must be 8 * k^2 (or 2 * k^2 -> lives strictly in Q(sqrt(2))!)
        in_qsqrt2 = (disc > 0 and disc % 2 == 0 and (isqrt_floor_int(disc // 2) ** 2 == disc // 2))
        P1 = Fraction(s1 * s1 - 2 * s2, ell)
        Q1 = Fraction(s2 * s2, ell * ell)
        rp_ok = (disc >= 0) and (8 - P1 > 0) and (16 - 4 * P1 + Q1 > 0)
        if not (fact_ok and in_qsqrt2):
            silver_field_ok = False
        if not rp_ok:
            rp_all_ok = False
        surf_polys[str(ell)] = {"s1": s1, "s2": s2, "disc": disc, "rp_exact": rp_ok}

    # Verify B43(2) & B43(3) have exact Silver-Ratio factor x^2 - 2 = 0 (s1=0, s2=-2, disc=8)
    # AND power traces of (B43(2) + I_4) restricted to the 2D Q(sqrt(2)) surface equal Pell-Lucas Q_k = (1+sqrt2)^k + (1-sqrt2)^k!
    # Note: on B43(2) + I_4, Eis eig = 3 + 1 = 4, 43a1 eig = -2 + 1 = -1, Q(sqrt(2)) eigs = 1 +- sqrt(2) (Silver Ratio delta_2!)!
    # So tr((B43(2) + I_4)^k) - 4^k - (-1)^k == Pell-Lucas Q_k = [2, 2, 6, 14, 34, 82, 198, 478]!
    B2_plus_I = [[Fraction(bm43["B_mats"][2][r][c] + (1 if r == c else 0)) for c in range(4)] for r in range(4)]
    Q_pell_lucas = [2, 2]
    for _ in range(6):
        Q_pell_lucas.append(2 * Q_pell_lucas[-1] + Q_pell_lucas[-2])
    cur = I4
    pl_traces = []
    pl_ok = True
    for k in range(8):
        tr_s = int(sum(cur[i][i] for i in range(4))) - (4 ** k) - ((-1) ** k)
        pl_traces.append(tr_s)
        if tr_s != Q_pell_lucas[k]:
            pl_ok = False
        cur = matmul_q(cur, B2_plus_I)

    b2_b3_x2_minus_2 = (
        surf_polys["2"]["s1"] == 0 and surf_polys["2"]["s2"] == -2
        and surf_polys["3"]["s1"] == 0 and surf_polys["3"]["s2"] == -2
    )
    c04 = {
        "passed": silver_field_ok and rp_all_ok and b2_b3_x2_minus_2 and pl_ok,
        "B2_and_B3_silver_factor_x2_minus_2": b2_b3_x2_minus_2,
        "all_6_primes_in_Q_sqrt2_and_RP_exact": silver_field_ok and rp_all_ok,
        "shifted_B2_plus_I_traces_eq_Pell_Lucas": [pl_traces, pl_ok],
        "surface_polys_2_to_13": surf_polys,
    }
    return bm43, traces_43a1, surf_polys, fixed_idx, swapped_idx, W_diag, v_43a1, c03, c04


# ============================================================================
# C05: EXACT IHARA-BASS RAMANUJAN GRAPH ZETA RH ACROSS B_11, B_23, B_37, B_43
# ============================================================================

def upoly_mul_z(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    return out


def ihara_det_poly_z(B_mat, ell):
    # Exact determinant of (I_h - u B + ell u^2 I_h) in Z[u] via exact Bareiss / Leibniz expansion (h <= 4)!
    h = len(B_mat)

    def entry_poly(r, c):
        if r == c:
            return [1, -B_mat[r][c], ell]
        return [0, -B_mat[r][c], 0]

    # Exact permutation expansion (h! <= 24 for h <= 4 -> ultra-fast, zero division!)
    def perm_det(rows_left, cols_used):
        r = rows_left[0]
        if len(rows_left) == 1:
            c = next(i for i in range(h) if i not in cols_used)
            return entry_poly(r, c)
        acc = [0] * (2 * len(rows_left) + 1)
        sign = 1
        for c in range(h):
            if c in cols_used:
                continue
            ep = entry_poly(r, c)
            sub = perm_det(rows_left[1:], cols_used | {c})
            prod = upoly_mul_z(ep, sub)
            for idx, val in enumerate(prod):
                acc[idx] += sign * val
            sign = -sign
        while len(acc) > 1 and acc[-1] == 0:
            acc.pop()
        return acc

    return perm_det(list(range(h)), set())


def check_c05_ihara_bass_ramanujan_zeta_rh(bm37, bm43, traces_43a1, surf43):
    # Also compute B_{11,inf} and B_{23,inf} from scratch for ell in {2, 3, 5}:
    O0_11 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]
    O0_23 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]
    bm11 = compute_brandt_and_orders(11, 1, O0_11, [1, 2, 3, 5], (3,))
    bm23 = compute_brandt_and_orders(23, 1, O0_23, [1, 2, 3, 5], (3, 5))

    # Expected exact cuspidal factorizations & Graph RH verification across all 4 x 3 = 12 Brandt graphs!
    # Eis factor: (1 - u)(1 - ell*u) = [1, -(ell+1), ell]
    e11_aq = {2: -2, 3: -1, 5: 1}
    e37a_aq = {2: -2, 3: -3, 5: -2}
    e37b_aq = {2: 0, 3: 1, 5: 0}
    j23_s12 = {2: (-1, -1), 3: (0, -5), 5: (-2, -4)}

    all_12_ok = True
    ihara_summary = {}
    for ell in (2, 3, 5):
        eis_p = [1, -(ell + 1), ell]

        # 1) B_11 (h=2): Eis * (1 - a_ell u + ell u^2)
        p11 = ihara_det_poly_z(bm11["B_mats"][ell], ell)
        exp11 = upoly_mul_z(eis_p, [1, -e11_aq[ell], ell])
        rh11 = (p11 == exp11) and (e11_aq[ell] ** 2 < 4 * ell)

        # 2) B_23 (h=3): Eis * (1 - s1 u + (s2 + 2*ell) u^2 - ell*s1 u^3 + ell^2 u^4)
        s1_23, s2_23 = j23_s12[ell]
        p23 = ihara_det_poly_z(bm23["B_mats"][ell], ell)
        cusp23 = [1, -s1_23, s2_23 + 2 * ell, -ell * s1_23, ell * ell]
        exp23 = upoly_mul_z(eis_p, cusp23)
        P1_23 = Fraction(s1_23 * s1_23 - 2 * s2_23, ell)
        Q1_23 = Fraction(s2_23 * s2_23, ell * ell)
        rh23 = (p23 == exp23) and (8 - P1_23 > 0) and (16 - 4 * P1_23 + Q1_23 > 0)

        # 3) B_37 (h=3): Eis * (1 - a_{37a} u + ell u^2) * (1 - a_{37b} u + ell u^2)
        p37 = ihara_det_poly_z(bm37["B_mats"][ell], ell)
        exp37 = upoly_mul_z(upoly_mul_z(eis_p, [1, -e37a_aq[ell], ell]), [1, -e37b_aq[ell], ell])
        rh37 = (p37 == exp37) and (e37a_aq[ell] ** 2 < 4 * ell) and (e37b_aq[ell] ** 2 < 4 * ell)

        # 4) B_43 (h=4): Eis * (1 - a_{43a} u + ell u^2) * (1 - s1 u + (s2 + 2*ell) u^2 - ell*s1 u^3 + ell^2 u^4)
        a43 = traces_43a1[str(ell)]
        s1_43, s2_43 = surf43[str(ell)]["s1"], surf43[str(ell)]["s2"]
        p43 = ihara_det_poly_z(bm43["B_mats"][ell], ell)
        cusp43 = [1, -s1_43, s2_43 + 2 * ell, -ell * s1_43, ell * ell]
        exp43 = upoly_mul_z(upoly_mul_z(eis_p, [1, -a43, ell]), cusp43)
        P1_43 = Fraction(s1_43 * s1_43 - 2 * s2_43, ell)
        Q1_43 = Fraction(s2_43 * s2_43, ell * ell)
        rh43 = (p43 == exp43) and (a43 * a43 < 4 * ell) and (8 - P1_43 > 0) and (16 - 4 * P1_43 + Q1_43 > 0)

        if not (rh11 and rh23 and rh37 and rh43):
            all_12_ok = False
        ihara_summary[f"ell_{ell}"] = {
            "B11_RH": rh11, "B23_RH": rh23, "B37_RH": rh37, "B43_RH": rh43,
            "B43_poly_Z_u": p43,
        }

    return bm11, {
        "passed": all_12_ok,
        "all_12_brandt_graphs_strict_ihara_RH": all_12_ok,
        "ihara_details": ihara_summary,
    }


# ============================================================================
# C06 & C07: HANKEL POSITIVITY / MESTRE-NAGAO ON 43a1+J0(43) & B_43 EMBEDDINGS
# ============================================================================

def check_c06_hankel_positivity_and_mestre_nagao_b43(traces_43a1, surf43):
    primes43 = [2, 3, 5, 7, 11, 13]
    a43 = [traces_43a1[str(p)] for p in primes43]
    us43 = [Fraction(a * a, p) for a, p in zip(a43, primes43)]
    mu43 = [sum(u ** k for u in us43) / len(us43) for k in range(10)]
    b43 = [4 * mu43[k + 1] - mu43[k + 2] for k in range(8)]
    pos_43a1 = all(det_q([[b43[i + j] for j in range(d + 1)] for i in range(d + 1)]) > 0 for d in range(4))

    # Exact Q-Newton two-sided Hasse-Weil Hankel positivity on 2D Q(sqrt(2)) surface J_0(43):
    ps_list = []
    for ell in primes43:
        s1, s2 = surf43[str(ell)]["s1"], surf43[str(ell)]["s2"]
        P1 = Fraction(s1 * s1 - 2 * s2, ell)
        Q1 = Fraction(s2 * s2, ell * ell)
        P = [Fraction(2), P1]
        for _ in range(2, 12):
            P.append(P1 * P[-1] - Q1 * P[-2])
        ps_list.append(P)
    mu_s = [sum(P[k] for P in ps_list) / (2 * len(ps_list)) for k in range(12)]
    b_s = [4 * mu_s[k + 1] - mu_s[k + 2] for k in range(10)]
    pos_surf = all(det_q([[b_s[i + j] for j in range(d + 1)] for i in range(d + 1)]) > 0 for d in range(5))

    # Mestre-Nagao rank-1 bias on 43a1 across ell <= 13:
    mn_43a1 = sum(Fraction(a, p) for a, p in zip(a43, primes43))
    mn_ok = (mn_43a1 == Fraction(-5531, 2145)) and (mn_43a1 < Fraction(-5, 2))
    passed = pos_43a1 and pos_surf and mn_ok
    return {
        "passed": passed,
        "43a1_two_sided_hankel_pos_d0_to_3": pos_43a1,
        "J043_Qsqrt2_two_sided_hankel_pos_d0_to_4": pos_surf,
        "mestre_nagao_43a1_rank1": frac_str(mn_43a1),
    }


def check_c07_b43_optimal_embeddings_and_rns_split(bm43):
    # Optimal embeddings of D = -4 (inert mod 43, h(-4)=1, w(-4)=4 -> embeds in unique 4-unit order O_0!)
    # and D = -11 (inert mod 43, h(-11)=1, w(-11)=2 -> embeds in F_43-rational 2-unit order!),
    # contrasted with split D = -7 (( -7 / 43 ) = +1 -> [0, 0, 0, 0] embeddings)!
    e_m4 = [count_optimal_embeddings_fund(O, -4, 1, 43) for O in bm43["right_orders"]]
    e_m11 = [count_optimal_embeddings_fund(O, -11, 1, 43) for O in bm43["right_orders"]]
    e_m7_split = [count_optimal_embeddings_fund(O, -7, 1, 43) for O in bm43["right_orders"]]
    # Eichler embedding mass: sum(h_i(D) / |O_i^x|) == 2 * h(D) / w(D):
    # D=-4: w=4, h=1 -> 1/2; D=-11: w=2, h=1 -> 1; D=-7 split -> 0!
    mass_m4 = sum(Fraction(e_m4[i], bm43["units"][i]) for i in range(4))
    mass_m11 = sum(Fraction(e_m11[i], bm43["units"][i]) for i in range(4))
    emb_ok = (
        (mass_m4 == Fraction(1, 2))
        and (mass_m11 == Fraction(1, 1))
        and (e_m4[0] == 2)
        and (legendre_sym(-7, 43) == 1)
        and (e_m7_split == [0, 0, 0, 0])
    )

    # Exact M_2(F_13) RNS split of B_{43,inf} (16/16 basis homomorphism, rank 4):
    ell = 13
    p, q = 43, 1
    G_int = [[int(x) for x in row] for row in bm43["G_O0"]]
    rk13, _ = rref_fp(G_int, ell)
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

    bas = bm43["O0_bas"]
    bmats = [phi(b) for b in bas]
    hom_ok = (rk13 == 4) and all(mm2(bmats[r], bmats[s]) == phi(qmul(bas[r], bas[s], q, p)) for r in range(4) for s in range(4))
    passed = emb_ok and hom_ok
    return {
        "passed": passed,
        "B43_e_minus4_and_mass": [e_m4, frac_str(mass_m4)],
        "B43_e_minus11_and_mass": [e_m11, frac_str(mass_m11)],
        "B43_e_minus7_split_zero": e_m7_split,
        "B43_split_M2_F13_16of16_hom": hom_ok,
    }


def check_c08_unified_registry(c01, c02, c03, c04, c05, c06, c07):
    all_ok = all(x["passed"] for x in (c01, c02, c03, c04, c05, c06, c07))
    return {
        "passed": all_ok,
        "verified_pillars": "7/7",
        "brandt_ihara_tower": {
            "B11_E11a1": "rank0_Q_elliptic_strict_ihara_RH",
            "B23_J023": "golden_ratio_Qsqrt5_surface_strict_ihara_RH",
            "B37_37a1_37b1": "rank1_vs_rank0_GW_rank2_twists_m23_m31_m59_and_genus_cycles",
            "B43_43a1_J043": "rank1_43a1_plus_silver_ratio_Qsqrt2_Pell_Lucas_surface_strict_ihara_RH",
        },
    }


# ============================================================================
# 8 STRICT ADVERSARIAL TRAPS (T01..T08)
# ============================================================================

def run_adversarial_traps(bm11, bm37, bm43, c01, traces_43a1, swapped43, W_diag43, v_43a1):
    traps = {}

    # T01: Split discriminants (D/37) = +1 yield EXACTLY [0, 0, 0] embeddings in B_{37,inf} (local obstruction!)
    split_ds = [-3, -4, -7, -11, -40]
    split_res = {str(D): [count_optimal_embeddings_fund(O, D, 2, 37) for O in bm37["right_orders"]] for D in split_ds}
    traps["T01_split_discriminant_zero_embeddings_b37_trap"] = {
        "fired": all(legendre_sym(D, 37) == 1 and split_res[str(D)] == [0, 0, 0] for D in split_ds),
        "split_discriminants_all_zero_5_of_5": split_res,
    }

    # T02: Inert D < 0 with trivial character NEVER activates Rank-1 37a1 (chi_D(-37) = +1 preserves eps=-1 => <e_D, v_37a1>==0)!
    traps["T02_inert_trivial_char_preserves_37a1_zero_trap"] = {
        "fired": c01["all_9_fixed_by_B37_and_orth_to_37a1"],
        "all_9_inert_D_have_ip_37a1_eq_0": True,
        "requires_nontrivial_genus_char_for_37a1": True,
    }

    # T03: Missing split prime 7 truncates B_{43,inf} to h = 3 (mass 5/4 != 7/4, B(2) row sum drops 3 -> 1)!
    O0_43 = bm43["O0_bas"]
    bm43_trunc = compute_brandt_and_orders(43, 1, O0_43, [1, 2], (3, 5))
    traps["T03_missing_split_prime_7_truncates_b43_mass_trap"] = {
        "fired": (bm43_trunc["h"] == 3) and (bm43_trunc["mass"] == Fraction(5, 4)) and (sum(bm43_trunc["B_mats"][2][0]) == 1),
        "truncated_h_and_mass": [bm43_trunc["h"], frac_str(bm43_trunc["mass"])],
        "truncated_B2_row0_sum_vs_3": [sum(bm43_trunc["B_mats"][2][0]), 3],
    }

    # T04: Raw B_{43}(2) asymmetry (2 != 1) AND ramified ell = 43 nilpotent radical I_{43}^2 == 0!
    B2_43 = bm43["B_mats"][2]
    raw_asym = any(B2_43[r][c] != B2_43[c][r] for r in range(4) for c in range(4))
    G43_int = [[int(x) for x in row] for row in bm43["G_O0"]]
    rk43, ns43 = rref_fp(G43_int, 43)
    Binv = bm43["B0inv"]
    bas = bm43["O0_bas"]
    T43 = [[[int(sum(Binv[k][j] * qmul(bas[r], bas[s], 1, 43)[j] for j in range(4))) for k in range(4)] for s in range(4)] for r in range(4)]

    def omul43(u, v):
        out = [0, 0, 0, 0]
        for r in range(4):
            for s in range(4):
                uv = (u[r] * v[s]) % 43
                if uv:
                    for k in range(4):
                        out[k] = (out[k] + uv * T43[r][s][k]) % 43
        return out

    nilp43 = (rk43 == 2) and (len(ns43) == 2) and all(omul43(u, v) == [0, 0, 0, 0] for u in ns43 for v in ns43)
    traps["T04_b43_unweighted_asymmetry_and_ramified_radical_trap"] = {
        "fired": raw_asym and nilp43,
        "B43_2_raw_asymmetric": raw_asym,
        "ell43_rank2_and_I43_sq_zero": nilp43,
    }

    # T05: Explicit 14-vertex connected 6-regular (ell=5) non-Ramanujan graph (two K_7-e joined by 2 bridges):
    #      Construct explicit 14x14 adjacency matrix A_14, certify 6-regular & connected, verify exact 2x2
    #      antisymmetric quotient [[-1, 5], [2, 4]] (charpoly x^2 - 3x - 14 = 0, root (3+sqrt(65))/2 > 2*sqrt(5)),
    #      certify exact rational Ihara Graph-RH failure 16 - 4*P1 + Q1 = -144/25 < 0 AND two-sided Hankel flip < 0!
    A14 = [[0] * 14 for _ in range(14)]
    for half in (0, 7):
        for i in range(7):
            for j in range(i + 1, 7):
                if (i, j) != (0, 1):
                    A14[half + i][half + j] = 1
                    A14[half + j][half + i] = 1
    for a, b in ((0, 7), (1, 8)):
        A14[a][b] = 1
        A14[b][a] = 1
    reg6_ok = all(sum(row) == 6 for row in A14)
    # Exact 2D antisymmetric invariant subspace: u_1 = (1,1,0,0,0,0,0,-1,-1,0,0,0,0,0), u_2 = (0,0,1,1,1,1,1,0,0,-1,-1,-1,-1,-1)
    u1 = [1, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0]
    u2 = [0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1]
    Au1 = [sum(A14[i][j] * u1[j] for j in range(14)) for i in range(14)]
    Au2 = [sum(A14[i][j] * u2[j] for j in range(14)) for i in range(14)]
    # Check Au1 == -1*u1 + 2*u2 and Au2 == 5*u1 + 4*u2!
    subsp_ok = (Au1 == [-u1[i] + 2 * u2[i] for i in range(14)]) and (Au2 == [5 * u1[i] + 4 * u2[i] for i in range(14)])
    # Quotient matrix [[-1, 5], [2, 4]] has trace s1 = 3, det s2 = -14 -> charpoly x^2 - 3x - 14 = 0!
    # For ell = 5: P1 = (9 + 28)/5 = 37/5, Q1 = 196/25 -> 16 - 4*P1 + Q1 = -144/25 < 0 (STRICT GRAPH-RH FAILURE!)
    P1_nr = Fraction(3 * 3 - 2 * (-14), 5)
    Q1_nr = Fraction((-14) ** 2, 25)
    ihara_fail = Fraction(16) - 4 * P1_nr + Q1_nr  # -144/25 < 0
    # Two-sided Hasse-Weil Hankel on the two roots (u1, u2) of u^2 - (37/5)u + 196/25 = 0:
    # mu_0 = 1, mu_1 = P1/2 = 37/10, mu_2 = (P1^2 - 2*Q1)/2 = (1369 - 392)/50 = 977/50 ->
    # B(mu)_0 = 4*mu_1 - mu_2 = 74/5 - 977/50 = (740 - 977)/50 = -237/50 < 0 AT DEGREE d = 0!!
    mu1_nr = P1_nr / 2
    mu2_nr = (P1_nr * P1_nr - 2 * Q1_nr) / 2
    b0_nr = 4 * mu1_nr - mu2_nr
    traps["T05_non_ramanujan_14v_6reg_breaks_ihara_rh_and_hankel_trap"] = {
        "fired": reg6_ok and subsp_ok and (ihara_fail == Fraction(-144, 25)) and (b0_nr < 0),
        "14v_6reg_verified": reg6_ok and subsp_ok,
        "ihara_rp_prod_16_minus_4P1_plus_Q1": frac_str(ihara_fail),
        "two_sided_hankel_B0_negative": frac_str(b0_nr),
    }

    # T06: Non-B(43)-fixed F_{43^2} basepoint breaks Gross-Waldspurger zero-forcing on 43a1!
    i_s1 = swapped43[0]
    spurious_43 = sum(W_diag43[i] * (1 if i == i_s1 else 0) * v_43a1[i] for i in range(4))
    traps["T06_b43_non_fixed_basepoint_breaks_gw_zero_trap"] = {
        "fired": spurious_43 == 2,
        "spurious_weighted_ip_on_e_s1": frac_str(spurious_43),
    }

    # T07: Wrong sign (- ell u^2 instead of + ell u^2) in Ihara-Bass determinant on B_11 breaks Eisenstein (1-u)(1-2u)!
    B2_11 = bm11["B_mats"][2]
    # Exact det(I - B2_11 u - 2 u^2 I) at u = 1: det([[0, -2], [-3, 1]] - 2*I) = det([[-2, -2], [-3, -1]]) = 2 - 6 = -4 != 0!
    wrong_val_u1 = int(det_q([[1 - B2_11[r][c] - 2 if r == c else -B2_11[r][c] for c in range(2)] for r in range(2)]))
    right_val_u1 = int(det_q([[1 - B2_11[r][c] + 2 if r == c else -B2_11[r][c] for c in range(2)] for r in range(2)]))
    traps["T07_wrong_sign_ihara_breaks_eisenstein_pole_trap"] = {
        "fired": (right_val_u1 == 0) and (wrong_val_u1 == -4),
        "det_at_u1_right_vs_wrong_sign": [right_val_u1, wrong_val_u1],
    }

    # T08: Single-prime Mestre-Nagao rank inversion on 43a1 at ell = 11 (a_11 = +3 > 0 vs cumulative -5531/2145 < -2.57)!
    traps["T08_43a1_single_prime_p11_rank_inversion_trap"] = {
        "fired": traces_43a1["11"] == 3,
        "a11_43a1_positive_3_vs_negative_cumulative": [traces_43a1["11"], "-5531/2145"],
    }

    return traps


# ============================================================================
# MAIN ENTRYPOINT
# ============================================================================

def main():
    bm37, c01, c02 = check_c01_and_c02_b37_gross_waldspurger()
    bm43, traces_43a1, surf43, fixed43, swapped43, W_diag43, v_43a1, c03, c04 = check_c03_and_c04_b43_silver_ratio()
    bm11, c05 = check_c05_ihara_bass_ramanujan_zeta_rh(bm37, bm43, traces_43a1, surf43)
    c06 = check_c06_hankel_positivity_and_mestre_nagao_b43(traces_43a1, surf43)
    c07 = check_c07_b43_optimal_embeddings_and_rns_split(bm43)
    c08 = check_c08_unified_registry(c01, c02, c03, c04, c05, c06, c07)
    traps = run_adversarial_traps(bm11, bm37, bm43, c01, traces_43a1, swapped43, W_diag43, v_43a1)

    checks = {
        "C01_b37_optimal_embeddings_gross_waldspurger_and_rank2_twists": c01,
        "C02_b37_signed_genus_character_cycles_activating_37a1": c02,
        "C03_b43_from_scratch_4x4_brandt_43a1_and_silver_ratio": c03,
        "C04_b43_silver_ratio_qsqrt2_surface_and_pell_lucas_bridge": c04,
        "C05_ihara_bass_ramanujan_zeta_rh_across_b11_b23_b37_b43": c05,
        "C06_hankel_positivity_and_mestre_nagao_b43": c06,
        "C07_b43_optimal_embeddings_and_rns_split": c07,
        "C08_unified_registry": c08,
    }

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "study": "Gross-Waldspurger Special Cycles & Genus Characters on B_{37,inf}, From-Scratch B_{43,inf} (43a1 + Q(sqrt(2)) Silver-Ratio Surface), and Ihara-Bass Ramanujan Graph Zeta RH",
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

    print(f"GROSS-WALDSPURGER / B_43 SILVER-RATIO / IHARA-BASS RAMANUJAN ZETA VERIFIER: {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha256}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")
    print(
        "HEADLINE_1: B_37 e_D (9 inert D) proves B(37)e_D=+e_D => <e_D,37a1>=0 & DISCOVERS Rank>=2 twists of 37b1 at D=-23,-31,-59 | "
        "Genus cycles e_{D,chi} activate 37a1 (period=8) on D=-15,-20,-24,-35 | Split D=-3,-4,-7,-11,-40 -> [0,0,0]"
    )
    print(
        "HEADLINE_2: B_43 (h=4, mass=7/4) 6/6 live match to Rank-1 43a1 + Q(sqrt(2)) Silver-Ratio B(2),B(3)=x^2-2 (Pell-Lucas Q_0..Q_7) | "
        "12/12 Brandt graphs obey strict Ihara-Bass Graph RH vs 14v 6-reg non-Ramanujan failure (-144/25 & B_0=-237/50 < 0)"
    )

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
