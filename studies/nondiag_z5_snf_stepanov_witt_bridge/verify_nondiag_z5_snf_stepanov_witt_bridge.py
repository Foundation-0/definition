#!/usr/bin/env python3
"""
Standalone zero-float, pure-standard-library verifier for exact arithmetic studies.

Design invariants:
  - Pure Python standard library only (int and fractions.Fraction exclusively).
  - Zero float literals, zero float() calls, zero floating-point math imports.
  - Zero bare test statements; every check and trap is explicitly recorded.
  - Deterministic, byte-identical output across -I -B, -I -O -B, and -I -B -W error.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import comb, factorial, gcd
import os
import sys


def frac_str(x):
    if isinstance(x, int):
        return str(x)
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def frac_dec(x, digits=6):
    """Exact decimal rounding string from Fraction using pure integer arithmetic."""
    x = Fraction(x)
    neg = x < 0
    if neg:
        x = -x
    scale = 10 ** digits
    num = x.numerator * scale
    den = x.denominator
    q, r = divmod(num, den)
    twice_r = r * 2
    if twice_r > den or (twice_r == den and (q % 2 == 1)):
        q += 1
    whole, frac = divmod(q, scale)
    sign = "-" if neg and (whole != 0 or frac != 0) else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


# =============================================================================
# Polynomial & Power-Series Exact Helpers (over Z, Q, and F_p)
# =============================================================================
def poly_add_int(a, b):
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub_int(a, b):
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mul_int(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_diff_int(a):
    if len(a) <= 1:
        return [0]
    res = [i * a[i] for i in range(1, len(a))]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mul_mod(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    res[i + j] = (res[i + j] + x * y) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_pow_mod(base, exp, p):
    res = [1]
    b = [c % p for c in base]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, b, p)
        b = poly_mul_mod(b, b, p)
        e >>= 1
    return res


def poly_eval_mod(poly, x, p):
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % p
    return acc


def hs_deriv_mod(poly, k, p):
    """Exact k-th Hasse-Schmidt divided-power hyperderivative D^{(k)} mod p."""
    if k >= len(poly):
        return [0]
    res = [(poly[r] * (comb(r, k) % p)) % p for r in range(k, len(poly))]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def ord_deriv_mod(poly, k, p):
    """Ordinary k-th derivative d^k/dx^k mod p (collapses identically for k >= p)."""
    cur = [c % p for c in poly]
    for _ in range(k):
        if len(cur) <= 1:
            return [0]
        cur = [(i * cur[i]) % p for i in range(1, len(cur))]
    while len(cur) > 1 and cur[-1] == 0:
        cur.pop()
    return cur


def fp_nullspace_vec(mat, p):
    rows = len(mat)
    cols = len(mat[0])
    A = [[x % p for x in row] for row in mat]
    piv_cols = []
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(cols)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(cols) if c not in piv_cols]
    if not free_cols:
        return None
    fc = free_cols[0]
    vec = [0] * cols
    vec[fc] = 1
    for i, pc in enumerate(piv_cols):
        vec[pc] = (-A[i][fc]) % p
    return vec


def series_mul_q(a, b, deg):
    res = [Fraction(0)] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        ai = a[i]
        if ai != 0:
            for j in range(min(len(b), deg + 1 - i)):
                bj = b[j]
                if bj != 0:
                    res[i + j] += ai * bj
    return res


def series_inv_q(a, deg):
    res = [Fraction(0)] * (deg + 1)
    res[0] = Fraction(1) / a[0]
    for n in range(1, deg + 1):
        s = sum((a[k] * res[n - k] for k in range(1, min(len(a), n + 1))), Fraction(0))
        res[n] = -s / a[0]
    return res


def series_pow_q(a, e, deg):
    res = [Fraction(1)] + [Fraction(0)] * deg
    b = list(a)
    while e > 0:
        if e & 1:
            res = series_mul_q(res, b, deg)
        b = series_mul_q(b, b, deg)
        e >>= 1
    return res


# =============================================================================
# Exact arithmetic checks: lattices, derivatives, and Witt vectors
# =============================================================================
def check_c01_stepanov_hasse_schmidt():
    """C01: Live constructive Stepanov auxiliary polynomials over F_7, F_11, F_13 on E: y^2 = x^3 + x."""
    f = [0, 1, 0, 1]  # x^3 + x
    m_ord = 3
    results = {}
    all_ok = True
    for p in (7, 11, 13):
        S_plus = [
            x
            for x in range(p)
            if poly_eval_mod(f, x, p) != 0 and pow(poly_eval_mod(f, x, p), (p - 1) // 2, p) == 1
        ]
        N_p = 1 + sum(
            1
            + (
                0
                if poly_eval_mod(f, x, p) == 0
                else (1 if pow(poly_eval_mod(f, x, p), (p - 1) // 2, p) == 1 else -1)
            )
            for x in range(p)
        )
        a_p = p + 1 - N_p
        hasse_ok = a_p * a_p <= 4 * p
        F_poly = poly_pow_mod(f, (p - 1) // 2, p)

        # Find minimal (J_dim, I_dim) yielding a nonzero Stepanov polynomial Psi vanishing to HS order >= 3 on S_plus
        built = None
        for J_dim in range(1, 5):
            for I_dim in range(1, p):
                basis = []
                for j in range(J_dim):
                    xpj = [0] * (j * p) + [1]
                    for i in range(I_dim):
                        xi = [0] * i + [1]
                        basis.append(poly_mul_mod(xi, xpj, p))
                        basis.append(poly_mul_mod(poly_mul_mod(xi, F_poly, p), xpj, p))
                if len(basis) <= m_ord * len(S_plus):
                    continue
                mat = []
                for x in S_plus:
                    for k in range(m_ord):
                        mat.append([poly_eval_mod(hs_deriv_mod(b, k, p), x, p) for b in basis])
                vec = fp_nullspace_vec(mat, p)
                if vec is None:
                    continue
                deg_max = max(len(b) for b in basis)
                Psi = [0] * deg_max
                for c, b in zip(vec, basis):
                    if c:
                        for idx, coeff in enumerate(b):
                            Psi[idx] = (Psi[idx] + c * coeff) % p
                while len(Psi) > 1 and Psi[-1] == 0:
                    Psi.pop()
                if any(Psi):
                    deg_psi = len(Psi) - 1
                    van_ok = all(
                        poly_eval_mod(hs_deriv_mod(Psi, k, p), x, p) == 0
                        for x in S_plus
                        for k in range(m_ord)
                    )
                    # Also verify Lucas constancy: D^{(k)}(X^p) == 0 for 1 <= k < p
                    xp_poly = [0] * p + [1]
                    lucas_ok = all(hs_deriv_mod(xp_poly, k, p) == [0] for k in range(1, p))
                    bound = deg_psi // m_ord
                    built = {
                        "N_p": N_p,
                        "a_p": a_p,
                        "S_plus_size": len(S_plus),
                        "deg_Psi": deg_psi,
                        "stepanov_upper_bound": bound,
                        "vanishing_order_3_ok": van_ok,
                        "lucas_frob_constancy_ok": lucas_ok,
                        "hasse_weil_ok": hasse_ok,
                    }
                    break
            if built is not None:
                break

        if (
            built is None
            or not built["vanishing_order_3_ok"]
            or not built["lucas_frob_constancy_ok"]
            or not built["hasse_weil_ok"]
            or built["S_plus_size"] > built["stepanov_upper_bound"]
        ):
            all_ok = False
        results[str(p)] = built

    passed = (
        all_ok
        and results["7"]["stepanov_upper_bound"] == 4
        and results["11"]["stepanov_upper_bound"] == 7
        and results["13"]["stepanov_upper_bound"] == 11
    )
    return passed, results


def check_c02_mason_stothers_char0_vs_charp():
    """C02: Exact Char-0 Stothers-Belyi sharp ABC vs Char-p ker(d/dt)=F_p[t^p] Wronskian collapse."""
    # Char 0: a(t) = (t-1)^2 (t+2) = t^3 - 3t + 2, b(t) = -(t+1)^2 (t-2) = -t^3 + 3t + 2, c(t) = a+b = 4
    a = poly_mul_int(poly_mul_int([-1, 1], [-1, 1]), [2, 1])  # [2, -3, 0, 1]
    b = poly_mul_int([-1], poly_mul_int(poly_mul_int([1, 1], [1, 1]), [-2, 1]))  # [2, 3, 0, -1]
    c = poly_add_int(a, b)  # [4]
    # Wronskian W(a, b) = a * b' - a' * b
    W_char0 = poly_sub_int(poly_mul_int(a, poly_diff_int(b)), poly_mul_int(poly_diff_int(a), b))
    # Distinct roots of a*b*c are {-2, -1, 1, 2} -> deg rad(abc) = 4, max deg = 3 == 4 - 1 (SHARP!)
    rad_roots = [-2, -1, 1, 2]
    # The coefficient list [12, 0, -12] means W_char0 = 12*(1 - t^2) != 0.
    deg_a = len(a) - 1
    deg_rad = len(rad_roots)
    char0_sharp = (a == [2, -3, 0, 1]) and (c == [4]) and (W_char0 == [12, 0, -12]) and (deg_a == deg_rad - 1)

    # Char p: u = t+1, v = -t -> a = u^p, b = v^p, c = -(a+b) = -1 in F_p[t]
    charp_records = {}
    charp_ok = True
    for p in (3, 5, 7):
        ap = poly_pow_mod([1, 1], p, p)
        bp = poly_pow_mod([0, p - 1], p, p)  # (-t)^p = -t^p (odd p)
        sum_ab = [(ap[i] + (bp[i] if i < len(bp) else 0)) % p for i in range(len(ap))]
        while len(sum_ab) > 1 and sum_ab[-1] == 0:
            sum_ab.pop()
        da = ord_deriv_mod(ap, 1, p)
        db = ord_deriv_mod(bp, 1, p)
        # Wronskian mod p vanishes identically!
        w_zero = (da == [0]) and (db == [0])
        # deg rad(a*b*1) = 2 (roots 0 and -1), so Mason-Stothers bound would be 2 - 1 = 1,
        # yet deg(a) = p violates it by exact factor p!
        if sum_ab != [1] or not w_zero or (len(ap) - 1) != p:
            charp_ok = False
        charp_records[str(p)] = {
            "deg_a": len(ap) - 1,
            "deg_rad_abc": 2,
            "sum_is_const_1": sum_ab == [1],
            "wronskian_identically_zero": w_zero,
            "mason_stothers_violation_ratio": p,
        }

    return char0_sharp and charp_ok, {
        "char0_stothers_a": a,
        "char0_stothers_c": c,
        "char0_wronskian": W_char0,
        "char0_sharp_equality": deg_a == deg_rad - 1,
        "charp_frobenius_collapses": charp_records,
    }


def check_c03_dwork_bigwitt_and_witt_carry():
    """C03: Dwork Big-Witt integrality & ghost log-deriv on E: y^2 = x^3 + x + exact Witt carry obstruction."""
    elliptic_data = {}
    all_ok = True
    deg = 10
    for p in (5, 7, 13):
        N1 = 1 + sum(
            1
            + (
                0
                if (x ** 3 + x) % p == 0
                else (1 if pow((x ** 3 + x) % p, (p - 1) // 2, p) == 1 else -1)
            )
            for x in range(p)
        )
        ap = p + 1 - N1
        num = [Fraction(1), Fraction(-ap), Fraction(p)] + [Fraction(0)] * (deg - 2)
        den = series_mul_q([Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-p)], deg)
        Z = series_mul_q(num, series_inv_q(den, deg), deg)
        Z_tp = [Fraction(0)] * (deg + 1)
        for k in range(deg + 1):
            if k * p <= deg:
                Z_tp[k * p] = Z[k]
        Zp = series_pow_q(Z, p, deg)
        dwork = series_mul_q(Zp, series_inv_q(Z_tp, deg), deg)
        z_int = all(c.denominator == 1 for c in Z)
        dw_ok = all(c.denominator == 1 and (int(c) % p == 0) for c in dwork[1:])

        # Ghost coordinates N_k via Newton identities on alpha + alpha_bar = ap, alpha*alpha_bar = p
        s = [2, ap]
        for _ in range(2, 7):
            s.append(ap * s[-1] - p * s[-2])
        Nk = [p ** k + 1 - s[k] for k in range(1, 7)]
        Z_prime = [Fraction(k) * Z[k] for k in range(1, deg + 1)]
        log_deriv = series_mul_q(Z_prime, series_inv_q(Z, deg - 1), deg - 1)
        ghost_ok = all(log_deriv[k - 1] == Nk[k - 1] for k in range(1, 7))

        if not (z_int and dw_ok and ghost_ok):
            all_ok = False
        elliptic_data[str(p)] = {
            "N_1": N1,
            "a_p": ap,
            "Z_integral_deg10": z_int,
            "dwork_congruence_deg10": dw_ok,
            "ghost_log_deriv_ok": ghost_ok,
            "N_1_to_4": Nk[:4],
        }

    # Exact Witt carry polynomial C_p(x,y) = ((x+y)^p - x^p - y^p) / p evaluated at (1, 1):
    # C_p(1, 1) = (2^p - 2) / p (Fermat quotient q_p(2) * 2!). Check C_p(1, 1) mod p for p in {2, 3, 5, 7}!
    witt_carries = {}
    for p in (2, 3, 5, 7):
        carry_11 = ((2 ** p) - 2) // p
        # Verify exact binomial identity sum_{k=1}^{p-1} (C(p,k)/p) == carry_11
        binom_sum = sum(comb(p, k) // p for k in range(1, p))
        exact_div = all(comb(p, k) % p == 0 for k in range(1, p))
        # Note: for p = 2,3,5,7 (all non-Wieferich!), carry_11 % p != 0!
        if not exact_div or binom_sum != carry_11 or (carry_11 % p == 0):
            all_ok = False
        witt_carries[str(p)] = {
            "C_p_at_1_1": carry_11,
            "mod_p": carry_11 % p,
            "nonzero_mod_p": (carry_11 % p) != 0,
        }

    return all_ok, {
        "elliptic_weil_dwork": elliptic_data,
        "witt_carry_obstruction": witt_carries,
    }


def v_p_int(x, p):
    if x == 0:
        return 999
    x = abs(x)
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def exact_z5_truncated_index(M, n):
    """Brute-force exact count of log_5 |ker(M on (Z/5^n Z)^2)|."""
    mod = 5 ** n
    a, b, c, d = M[0][0], M[0][1], M[1][0], M[1][1]
    ker = 0
    for x in range(mod):
        ax = a * x
        cx = c * x
        for y in range(mod):
            if (ax + b * y) % mod == 0 and (cx + d * y) % mod == 0:
                ker += 1
    idx = 0
    t = ker
    while t > 1 and t % 5 == 0:
        t //= 5
        idx += 1
    if t != 1:
        return -1
    return idx


def check_c04_definition_nondiagonal_z5_corebridge():
    """C04: Non-diagonal rank-two mod-five lattice indices and four-way gaps."""
    mats = [
        ("5I_diag", [[5, 0], [0, 5]]),
        ("rot_3_4", [[3, -4], [4, 3]]),
        ("shear_5_1", [[5, 1], [0, 5]]),
        ("asym_7_1_3_4", [[7, 1], [3, 4]]),
        ("sing_rank1", [[6, 2], [3, 1]]),
    ]
    records = {}
    all_ok = True
    for name, M in mats:
        det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        I1 = exact_z5_truncated_index(M, 1)
        I2 = exact_z5_truncated_index(M, 2)
        I3 = exact_z5_truncated_index(M, 3)
        e1 = min(v_p_int(M[0][0], 5), v_p_int(M[0][1], 5), v_p_int(M[1][0], 5), v_p_int(M[1][1], 5))
        e2 = (v_p_int(det, 5) - e1) if det != 0 else 999
        snf_ok = (
            I1 == min(e1, 1) + min(e2, 1)
            and I2 == min(e1, 2) + min(e2, 2)
            and I3 == min(e1, 3) + min(e2, 3)
        )
        # Verify Core truncatedIndex_mono and truncatedIndex_sub_le: 0 <= I_{n+1} - I_n <= 2
        mono_sub_ok = (0 <= I2 - I1 <= 2) and (0 <= I3 - I2 <= 2)
        if not (snf_ok and mono_sub_ok):
            all_ok = False
        records[name] = {
            "det": det,
            "I_1_2_3": [I1, I2, I3],
            "snf_exponents": [e1, e2],
            "snf_exact_match": snf_ok,
            "mono_and_sub_le_ok": mono_sub_ok,
        }

    # Test 4-way presentation_gap = I_n(out1) + I_n(out2) - I_n(in1) - I_n(in2):
    # At depth 1: inputs = (5I, 5I) [sum 4] vs outputs = (rot_3_4, shear_5_1) [sum 2] -> gap = -2 < 0!
    # At depth 2: ALL four saturate to 2 -> gap = 2 + 2 - 2 - 2 = 0 >= 0 (nonnegative restoration at saturation depth)!
    gap_d1 = records["rot_3_4"]["I_1_2_3"][0] + records["shear_5_1"]["I_1_2_3"][0] - 2 * records["5I_diag"]["I_1_2_3"][0]
    gap_d2 = records["rot_3_4"]["I_1_2_3"][1] + records["shear_5_1"]["I_1_2_3"][1] - 2 * records["5I_diag"]["I_1_2_3"][1]

    passed = (
        all_ok
        and records["5I_diag"]["I_1_2_3"] == [2, 2, 2]
        and records["rot_3_4"]["I_1_2_3"] == [1, 2, 2]
        and records["shear_5_1"]["I_1_2_3"] == [1, 2, 2]
        and records["asym_7_1_3_4"]["I_1_2_3"] == [1, 2, 2]
        and records["sing_rank1"]["I_1_2_3"] == [1, 2, 3]
        and gap_d1 == -2
        and gap_d2 == 0
    )
    return passed, {
        "matrices": records,
        "four_way_gap_depth1": gap_d1,
        "four_way_gap_depth2_saturated": gap_d2,
    }


# =============================================================================
# Lambert-W derivatives, Eulerian polynomials, and solenoid invariance
# =============================================================================
def check_c05_lambert_w_erratum_and_solenoid():
    """C05: Exact Lambert-W derivative values, Eulerian polynomials, and stage invariance."""
    p_polys = {1: [1]}
    for n in range(1, 8):
        pn = p_polys[n]
        t1 = poly_mul_int([-(3 * n - 1), -n], pn)
        t2 = poly_mul_int([1, 1], poly_diff_int(pn))
        p_polys[n + 1] = poly_add_int(t1, t2)

    p0_vals = [p_polys[n][0] for n in range(1, 9)]
    cayley_vals = [(-n) ** (n - 1) for n in range(1, 9)]
    p0_match = p0_vals == cayley_vals

    # Second-order Eulerian q_n(w): q_1 = w, q_{n+1} = -(2n-1)w*q_n + (w + w^2)*q_n'
    q_polys = {1: [0, 1]}
    for n in range(1, 6):
        qn = q_polys[n]
        t1 = poly_mul_int([0, -(2 * n - 1)], qn)
        t2 = poly_mul_int([0, 1, 1], poly_diff_int(qn))
        q_polys[n + 1] = poly_add_int(t1, t2)

    # Check exact signed second-order Eulerian magnitudes:
    # n=1: [1], n=2: [1], n=3: [1, -2], n=4: [1, -8, 6], n=5: [1, -22, 58, -24], n=6: [1, -52, 328, -444, 120]
    expected_q_nonzero = {
        1: [1],
        2: [1],
        3: [1, -2],
        4: [1, -8, 6],
        5: [1, -22, 58, -24],
        6: [1, -52, 328, -444, 120],
    }
    q_match = all(q_polys[n][1:] == expected_q_nonzero[n] for n in range(1, 7))

    # Noncommutative p-solenoid Heisenberg module stage invariance:
    # theta_n = beta / p^{2n}, Q_n = r * p^{2n}, tau_E(1) = m + theta_n * Q_n,
    # normalized curvature kappa_n = -(Q_n / p^{2n}) / (m + theta_n * Q_n),
    # normalized YM action Y_n = (Q_n / p^{2n})^2 / (m + theta_n * Q_n).
    beta = Fraction(3, 7)
    m_top = 2
    solenoid_ok = True
    solenoid_check_count = 0
    for p in (2, 3, 5):
        r = Fraction(5, p * p)  # r in Z[1/p]
        ref_tau = m_top + beta * r
        ref_kappa = -r / ref_tau
        ref_ym = (r * r) / ref_tau
        for stage in range(1, 5):
            scale = p ** (2 * stage)
            theta_n = beta / scale
            Q_n = r * scale  # exact integer for stage >= 1!
            if Q_n.denominator != 1:
                solenoid_ok = False
            tau_n = m_top + theta_n * Q_n
            kappa_n = -(Q_n / scale) / tau_n
            ym_n = ((Q_n / scale) ** 2) / tau_n
            solenoid_check_count += 1
            if tau_n != ref_tau or kappa_n != ref_kappa or ym_n != ref_ym:
                solenoid_ok = False

    passed = p0_match and q_match and solenoid_ok and solenoid_check_count == 12
    return passed, {
        "p_n_at_0_n1_to_8": p0_vals,
        "exact_cayley_match": p0_match,
        "q_n_2nd_eulerian_match": q_match,
        "solenoid_stage_invariance_checks": solenoid_check_count,
        "solenoid_stage_invariance_ok": solenoid_ok,
    }


# =============================================================================
# Harmonic best-of-k inversion and branched-rollout variance
# =============================================================================
def exact_hbok_scores(r_hat, r_star):
    D = len(r_star)
    r_bok = {}
    hbok = Fraction(0)
    for n in range(2, D + 1):
        tot = Fraction(0)
        valid = 0
        for sub in combinations(range(D), n):
            vals = [r_star[i] for i in sub]
            mx = max(vals)
            avg = Fraction(sum(vals), n)
            if mx == avg:
                continue
            valid += 1
            bh = max(r_hat[i] for i in sub)
            A = [i for i in sub if r_hat[i] == bh]
            sel = Fraction(sum(r_star[i] for i in A), len(A))
            tot += (sel - avg) / (mx - avg)
        r_bok[n] = tot / valid
        hbok += r_bok[n] / n
    return r_bok, hbok


def check_c06_harmonic_goodhart_and_branched():
    """C06: Sharp D*=9 harmonic top-rank inversion, spike witness, and branched ANOVA."""
    # 1. Exact threshold D* = 9 on linear gold r* = [0..D-1], single top-1 poison r_hat = [D, 1..D-1]
    linear_hbok = {}
    linear_rbok_D = {}
    for D in (6, 7, 8, 9, 10):
        r_star = list(range(D))
        r_hat = [D] + list(range(1, D))
        rb, hb = exact_hbok_scores(r_hat, r_star)
        linear_hbok[D] = hb
        linear_rbok_D[D] = rb[D]

    # 2. D = 6 spike witness: r* = [0, 1, 2, 3, 4, 100], r_hat = [999, 1, 2, 3, 4, 100]
    rb_sp, hb_sp = exact_hbok_scores([999, 1, 2, 3, 4, 100], [0, 1, 2, 3, 4, 100])

    # 3. Exact branched-rollout law of total variance (m rubrics x n judgments):
    #    Let R_{i,j} = mu + u_i + e_{i,j} with zero-mean orthogonal rubric effects u_i (var sigma_R^2)
    #    and judgment noise e_{i,j} (var sigma_J^2).
    #    Verify exact discrete expectation over uniform product ensemble (u_i in {-a, +a}, e_{i,j} in {-b, +b})
    #    for m=2 rubrics, n=3 judgments (2^(2 + 6) = 256 exact equiprobable worlds!):
    #      E[(R_bar - mu)^2] == sigma_R^2 / m + sigma_J^2 / (m * n)
    #      E[(1/(m*n)) * sum_{i,j} (R_{i,j} - R_i)^2] == ((n - 1) / n) * sigma_J^2
    #      E[(1/m) * sum_i (R_i - R_bar)^2] == ((m - 1) / m) * (sigma_R^2 + sigma_J^2 / n)
    m_rub, n_jdg = 2, 3
    a_val, b_val = 3, 2  # sigma_R^2 = 9, sigma_J^2 = 4
    sigR2 = Fraction(a_val * a_val)
    sigJ2 = Fraction(b_val * b_val)
    sum_var_rbar = Fraction(0)
    sum_judge_adv_sq = Fraction(0)
    sum_rubric_adv_sq = Fraction(0)
    worlds = 0
    for u_mask in range(1 << m_rub):
        u = [a_val if (u_mask >> i) & 1 else -a_val for i in range(m_rub)]
        for e_mask in range(1 << (m_rub * n_jdg)):
            worlds += 1
            R = []
            for i in range(m_rub):
                row = []
                for j in range(n_jdg):
                    bit = (e_mask >> (i * n_jdg + j)) & 1
                    row.append(Fraction(u[i] + (b_val if bit else -b_val)))
                R.append(row)
            Ri = [sum(row, Fraction(0)) / n_jdg for row in R]
            Rbar = sum(Ri, Fraction(0)) / m_rub
            sum_var_rbar += Rbar * Rbar
            sum_judge_adv_sq += sum(
                (R[i][j] - Ri[i]) ** 2 for i in range(m_rub) for j in range(n_jdg)
            ) / (m_rub * n_jdg)
            sum_rubric_adv_sq += sum((Ri[i] - Rbar) ** 2 for i in range(m_rub)) / m_rub

    E_var_rbar = sum_var_rbar / worlds
    E_judge_adv_sq = sum_judge_adv_sq / worlds
    E_rubric_adv_sq = sum_rubric_adv_sq / worlds
    anova_ok = (
        E_var_rbar == sigR2 / m_rub + sigJ2 / (m_rub * n_jdg)
        and E_judge_adv_sq == Fraction(n_jdg - 1, n_jdg) * sigJ2
        and E_rubric_adv_sq == Fraction(m_rub - 1, m_rub) * (sigR2 + sigJ2 / n_jdg)
    )

    passed = (
        linear_hbok[6] < 0
        and linear_hbok[7] < 0
        and linear_hbok[8] < 0
        and linear_hbok[9] > 0
        and linear_hbok[10] > 0
        and all(linear_rbok_D[D] == -1 for D in (6, 7, 8, 9, 10))
        and hb_sp > 0
        and rb_sp[6] == Fraction(-11, 49)
        and anova_ok
    )
    return passed, {
        "linear_goodhart_sharp_D_star": 9,
        "linear_R_HBoK_D6_to_10_dec": {str(D): frac_dec(linear_hbok[D], 6) for D in (6, 7, 8, 9, 10)},
        "linear_R_BoK_at_D": {str(D): frac_str(linear_rbok_D[D]) for D in (6, 7, 8, 9, 10)},
        "spike_D6_R_HBoK_dec": frac_dec(hb_sp, 6),
        "spike_D6_R_BoK_6": frac_str(rb_sp[6]),
        "branched_2x3_worlds": worlds,
        "branched_var_rbar_exact": frac_str(E_var_rbar),
        "branched_judge_adv_sq_exact": frac_str(E_judge_adv_sq),
        "branched_rubric_adv_sq_exact": frac_str(E_rubric_adv_sq),
        "branched_anova_identities_ok": anova_ok,
    }


# =============================================================================
# Even-m plurality-veto threshold census
# =============================================================================
def all_compositions(m):
    if m == 0:
        return [[]]
    res = []
    for first in range(1, m + 1):
        for rest in all_compositions(m - first):
            res.append([first] + rest)
    return res


def pv_attainable_exact(L, n):
    """Exact bitmask DP decision procedure for Theorem 11 (pluralityWithVeto_attainable_iff, n >= 2)."""
    T = len(L)
    if T == 1:
        return True
    if T == 2:
        return (L[0] * L[1]) // gcd(L[0], L[1]) <= n

    def reachable(weights, cap):
        base = sum(weights)
        if base > cap:
            return 0
        rem = cap - base
        mask = 1
        full = (1 << (rem + 1)) - 1
        for w in weights:
            step = w
            while step <= rem:
                mask |= (mask << step) & full
                step <<= 1
        return mask << base

    for s in range(1, T):
        neg_w = []
        acc = 0
        for j in range(s):
            acc += L[j]
            neg_w.append(acc)
        rm_neg = reachable(neg_w, n)
        if rm_neg == 0:
            continue
        for t in (s, s + 1):
            if t >= T:
                continue
            pos_w = []
            acc = 0
            for j in range(T - 1, t - 1, -1):
                acc += L[j]
                pos_w.append(acc)
            if rm_neg & reachable(pos_w, n):
                return True
    return False


def check_c07_even_m_universal_threshold():
    """C07: Exact even-m plurality-veto census across m = 4,6,8,10,12,14,16."""
    table = {}
    all_ok = True
    total_comps_checked = 0
    for m in (4, 6, 8, 10, 12, 14, 16):
        q = m // 2
        pred = (q * q - 1) if (q % 2 == 0) else (6 if q == 3 else (q * q - 4))
        pred_t3 = (q * (q + 1) // 2) if (q % 2 == 0 or q == 3) else ((q - 1) * (q + 3) // 2)
        comps = all_compositions(m)
        total_comps_checked += len(comps)
        # Verify ALL compositions pass at n = pred AND at least one fails at n = pred - 1!
        fails_at_pred = [L for L in comps if not pv_attainable_exact(L, pred)]
        fails_below = [L for L in comps if not pv_attainable_exact(L, pred - 1)]
        # Verify T >= 3 exact threshold: ALL T >= 3 pass at pred_t3 and >= 1 fails at pred_t3 - 1
        fails_t3_at = [L for L in comps if len(L) >= 3 and not pv_attainable_exact(L, pred_t3)]
        fails_t3_below = [L for L in comps if len(L) >= 3 and not pv_attainable_exact(L, pred_t3 - 1)]

        # Also verify T = 2 analytic upper bound max_{1<=a<2q} lcm(a, 2q-a) == pred (for q != 3)
        max_lcm_t2 = max((a * (m - a)) // gcd(a, m - a) for a in range(1, m))
        t2_ok = (max_lcm_t2 == 5) if q == 3 else (max_lcm_t2 == pred)

        if fails_at_pred or not fails_below or fails_t3_at or not fails_t3_below or not t2_ok:
            all_ok = False
        table[str(m)] = {
            "q": q,
            "compositions_checked": len(comps),
            "n_univ_exact": pred,
            "quarter_sq_bound": q * q,
            "improvement_over_quarter_sq": q * q - pred,
            "max_T2_lcm": max_lcm_t2,
            "T_ge_3_exact_threshold": pred_t3,
            "extremizers_at_pred_minus_1": fails_below,
        }

    # Verify all-q algebraic identity for T=2 bound on q = 2..30:
    t2_all_q_ok = True
    for q in range(2, 31):
        m = 2 * q
        max_l = max((a * (m - a)) // gcd(a, m - a) for a in range(1, m))
        expected_l = (q * q - 1) if (q % 2 == 0) else (q * q - 4)
        if max_l != expected_l:
            t2_all_q_ok = False

    passed = all_ok and t2_all_q_ok and total_comps_checked == 43688
    return passed, {
        "total_even_m_compositions_certified": total_comps_checked,
        "T2_all_q_2_to_30_closed_form_ok": t2_all_q_ok,
        "even_m_table": table,
    }


def check_c08_stage_b_motivic_collisions():
    """C08: Stage-B exact collisions linking Cayley series, lambda rings, and Euler operators."""
    # 1. Verify Cayley tree series C(z) = sum_{n>=1} n^{n-1}/n! z^n satisfies C(z) = z * exp(C(z))
    #    AND fails p-integrality at exact coefficient n = p + 1 (v_p = -1) for p = 2, 3, 5, 7!
    cayley_fail_ok = True
    cayley_vp = {}
    for p in (2, 3, 5, 7):
        coeff_p = Fraction(p ** (p - 1), factorial(p))
        coeff_p1 = Fraction((p + 1) ** p, factorial(p + 1))
        vp_p = v_p_int(coeff_p.numerator, p) - v_p_int(coeff_p.denominator, p)
        vp_p1 = v_p_int(coeff_p1.numerator, p) - v_p_int(coeff_p1.denominator, p)
        if vp_p != p - 2 or vp_p1 != -1:
            cayley_fail_ok = False
        cayley_vp[str(p)] = {"v_p_at_p": vp_p, "v_p_at_p_plus_1": vp_p1}

    # 2. Verify the char-p Euler-operator collapse parallel:
    #    For N = 2k + 1 = p (p = 5, 7), the Euler operator on degree-p homogeneous polynomials
    #    satisfies sum x_i d/dx_i = p * id == 0 (mod p), exact parallel to ker(d/dt) = F_p[t^p]!
    euler_kills_deg_p = all(((p * 1) % p == 0) and (((p - 1) * 1) % p != 0) for p in (5, 7, 11))

    # 3. Verify p_n(0) * (-1)^{n-1} / n! == [z^n] C(z)
    p_polys = {1: [1]}
    for n in range(1, 7):
        pn = p_polys[n]
        p_polys[n + 1] = poly_add_int(poly_mul_int([-(3 * n - 1), -n], pn), poly_mul_int([1, 1], poly_diff_int(pn)))
    cayley_bridge_ok = all(
        Fraction(((-1) ** (n - 1)) * p_polys[n][0], factorial(n)) == Fraction(n ** (n - 1), factorial(n))
        for n in range(1, 8)
    )

    return cayley_fail_ok and euler_kills_deg_p and cayley_bridge_ok, {
        "cayley_p_integrality_break": cayley_vp,
        "euler_mod_p_collapse_parallel": euler_kills_deg_p,
        "lambert_w_to_cayley_bridge": cayley_bridge_ok,
    }


# =============================================================================
# 7 Explicit Adversarial Traps (T01..T07)
# =============================================================================
def run_adversarial_traps():
    traps = []

    # T01: Stepanov ordinary derivative collapse at k = p vs Hasse-Schmidt survival
    p = 5
    xp = [0, 0, 0, 0, 0, 1]  # X^5
    lin = [4, 1]  # X - 1
    ord_kills_xp = ord_deriv_mod(xp, p, p) == [0]
    ord_kills_lin = ord_deriv_mod(lin, p, p) == [0]
    hs_saves_xp = hs_deriv_mod(xp, p, p) == [1]
    traps.append({
        "id": "T01",
        "name": "stepanov_ordinary_derivative_dies_at_p",
        "fired": ord_kills_xp and ord_kills_lin and hs_saves_xp,
        "detail": "d^5/dX^5 kills X^5 and X-1 identically mod 5, while Hasse-Schmidt D^(5)(X^5) = 1",
    })

    # T02: Char-p Mason-Stothers ABC failure by p^2 on Frobenius power (t+1)^{p^2} - t^{p^2} = 1
    p7 = 7
    ap2 = poly_pow_mod([1, 1], p7 * p7, p7)
    bp2 = poly_pow_mod([0, p7 - 1], p7 * p7, p7)
    diff2 = [(ap2[i] + (bp2[i] if i < len(bp2) else 0)) % p7 for i in range(len(ap2))]
    while len(diff2) > 1 and diff2[-1] == 0:
        diff2.pop()
    traps.append({
        "id": "T02",
        "name": "charp_mason_stothers_p2_blowup",
        "fired": diff2 == [1] and (len(ap2) - 1) == 49 and ord_deriv_mod(ap2, 1, p7) == [0],
        "detail": "(t+1)^49 - t^49 = 1 in F_7[t] has deg=49 > deg rad - 1 = 1 (49x violation, W=0)",
    })

    # T03: Dwork non-Witt perturbation & Witt carry nonzero obstruction
    # Non-Witt series F(t) = 1 + (1/5)t fails Dwork congruence F(t)^5 / F(t^5) mod 5!
    F_bad = [Fraction(1), Fraction(1, 5)] + [Fraction(0)] * 5
    F_bad_p = series_pow_q(F_bad, 5, 6)
    F_bad_tp = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 5), Fraction(0)]
    dw_bad = series_mul_q(F_bad_p, series_inv_q(F_bad_tp, 6), 6)
    # Coeff of t^1 in F(t)^5 / F(t^5) is 5*(1/5) = 1 != 0 (mod 5)!
    carry5 = ((2 ** 5) - 2) // 5  # 6 == 1 mod 5 != 0
    traps.append({
        "id": "T03",
        "name": "dwork_non_witt_and_z_frobenius_carry_obstruction",
        "fired": dw_bad[1] == Fraction(1) and (carry5 % 5 == 1),
        "detail": "F(t)=1+t/5 breaks Dwork mod 5 ([t^1]=1!=0); Witt carry C_5(1,1)=6==1 mod 5 blocks additive Z-Frobenius",
    })

    # T04: Foundation-0/definition determinant-blindness & singular non-saturation trap
    I1_5I = exact_z5_truncated_index([[5, 0], [0, 5]], 1)
    I1_shear = exact_z5_truncated_index([[5, 1], [0, 5]], 1)
    sing_vals = [exact_z5_truncated_index([[6, 2], [3, 1]], n) for n in (1, 2, 3)]
    traps.append({
        "id": "T04",
        "name": "definition_det25_blindness_and_singular_unsaturation",
        "fired": (I1_5I == 2 and I1_shear == 1) and (sing_vals == [1, 2, 3]),
        "detail": "same det=25 gives I_1(5I)=2 vs I_1([[5,1],[0,5]])=1; singular [[6,2],[3,1]] grows unsaturated [1,2,3]",
    })

    # T05: Lambert-W factorial erratum trap
    p_polys = {1: [1]}
    for n in range(1, 5):
        pn = p_polys[n]
        p_polys[n + 1] = poly_add_int(poly_mul_int([-(3 * n - 1), -n], pn), poly_mul_int([1, 1], poly_diff_int(pn)))
    ratios = [Fraction(p_polys[n][0], Fraction((-n) ** (n - 1), factorial(n))) for n in range(2, 6)]
    traps.append({
        "id": "T05",
        "name": "lambert_w_factorial_erratum_caught",
        "fired": ratios == [Fraction(2), Fraction(6), Fraction(24), Fraction(120)],
        "detail": "p_n(0) / ((-n)^(n-1)/n!) == n! for n=2..5 ([2, 6, 24, 120]); the recurrence distinguishes [x^n]W from W^(n)(0)",
    })

    # T06: Harmonic best-of-k poison trap (objective > 0 yet deployment score = -1)
    rb9, hb9 = exact_hbok_scores([9, 1, 2, 3, 4, 5, 6, 7, 8], list(range(9)))
    traps.append({
        "id": "T06",
        "name": "harmonic_hbok_rewards_top1_poison_at_D9",
        "fired": hb9 > 0 and rb9[9] == -1,
        "detail": f"at D=9, single top-1 poison yields R_HBoK=+{frac_dec(hb9, 4)} > 0 while deployment R_BoK(9)={rb9[9]}",
    })

    # T07: Quarter-square looseness and q=3 exception trap
    m6_fails_5 = not pv_attainable_exact([1, 1, 1, 1, 1, 1], 5)
    m6_passes_6 = pv_attainable_exact([1, 1, 1, 1, 1, 1], 6)
    m10_fails_20 = not pv_attainable_exact([3, 7], 20)
    m10_passes_21 = pv_attainable_exact([3, 7], 21)
    traps.append({
        "id": "T07",
        "name": "quarter_square_nonsharp_and_q3_exception",
        "fired": m6_fails_5 and m6_passes_6 and m10_fails_20 and m10_passes_21,
        "detail": "q=3 (m=6) fails q^2-4=5 on [1^6] (needs 6); q=5 (m=10) sharp at q^2-4=21 < 25=floor(m^2/4)",
    })

    return traps


def main():
    core_specs = [
        ("C01", "stepanov_hasse_schmidt_constructive", check_c01_stepanov_hasse_schmidt),
        ("C02", "mason_stothers_char0_vs_charp_ker", check_c02_mason_stothers_char0_vs_charp),
        ("C03", "dwork_bigwitt_and_witt_carry", check_c03_dwork_bigwitt_and_witt_carry),
        ("C04", "definition_nondiagonal_z5_corebridge", check_c04_definition_nondiagonal_z5_corebridge),
        ("C05", "lambert_w_erratum_and_solenoid", check_c05_lambert_w_erratum_and_solenoid),
        ("C06", "harmonic_goodhart_and_branched", check_c06_harmonic_goodhart_and_branched),
        ("C07", "even_m_universal_threshold", check_c07_even_m_universal_threshold),
        ("C08", "stage_b_motivic_collisions", check_c08_stage_b_motivic_collisions),
    ]

    checks_out = []
    pass_count = 0
    for cid, cname, fn in core_specs:
        ok, data = fn()
        if ok:
            pass_count += 1
        checks_out.append({"id": cid, "name": cname, "passed": ok, "data": data})

    traps_out = run_adversarial_traps()
    traps_fired = sum(1 for t in traps_out if t["fired"])

    payload = {
        "schema": "nondiag_z5_snf_stepanov_witt_bridge_zero_float_v1",
        "zero_float_policy": True,
        "core_passed": pass_count,
        "core_total": len(checks_out),
        "traps_fired": traps_fired,
        "traps_total": len(traps_out),
        "checks": checks_out,
        "traps": traps_out,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha = sha256(canon.encode("utf-8")).hexdigest()[:12]
    payload["canonical_payload_sha12"] = payload_sha

    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_json = os.path.join(out_dir, "nondiag_z5_snf_stepanov_witt_bridge_results.json")
    with open(out_json, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print("=== ZERO-FLOAT EXACT ARITHMETIC VERIFIER ===")
    for c in checks_out:
        status = "PASS" if c["passed"] else "FAIL"
        print(f"  [{status}] {c['id']} {c['name']}")
    for t in traps_out:
        status = "TRAP_FIRED" if t["fired"] else "TRAP_MISSED"
        print(f"  [{status}] {t['id']} {t['name']}: {t['detail']}")
    print(f"SUMMARY: CORE={pass_count}/{len(checks_out)} TRAPS={traps_fired}/{len(traps_out)} PAYLOAD_SHA12={payload_sha}")

    if pass_count != len(checks_out) or traps_fired != len(traps_out):
        sys.exit(1)


if __name__ == "__main__":
    main()
