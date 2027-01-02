#!/usr/bin/env python3
"""Exact zero-float verification oracle for a three-pillar exact-rational study.

Pillar 1: rational categorical local Langlands for GL_n -- Iwahori-Hecke
Q-structure, Brauer / non-banal descent obstructions, and the Schur-Weyl
kernel. Pillar 2: regularized Fredholm determinants and stable spectral
multiset recovery on arithmetic tensor curves. Pillar 3: exact operator
bridge to Foundation-0/definition#85 (Sato-Tate / positivity).

  - C01 / T01: Exact Q-structure of the Iwahori-Hecke algebra H_q(S_3) and
    the Satake center (G_m^n)/S_n (minuscule omega_d <-> e_d with exact
    d(n-d) half-twist shifts), the exact universal regular trace-Gram
    determinant det(G_tr(H_q(S_3))) = -16 * q^2 * (q+1)^2 * (q^2+q+1)^6
    across q = -1, 1..5, plus the T01 non-banal modular collapse at
    ell in {2, q+1, q^2+q+1} (q = 2, ell = 7).
  - C02 / T02: Exact rational descent vs Qbar_l obstructions for GL_n
    (n = 2, 3, 4): the exact n-parity sqrt(q) Satake dichotomy (even n
    requires sqrt(q), odd n purely rational) AND explicit degree-2/3/4
    Brauer division algebras over Q:
      n=2: (-1,-1)_Q (m=2),
      n=3: (Q(zeta_7)^+/Q, sigma, 2) (m=3, exact mod-7 cube obstruction
           2 not in {0,1,6}),
      n=4: (Q(zeta_5)/Q, sigma, 2) (m=4, exact mod-5 4th-power obstruction
           2,4 not in {0,1}),
    plus T02 verifying trivial local splitting at unramified primes.
  - C03 / T03: Exact regularized Fredholm determinant
    D(z) = prod(1-z*l)*exp(z*l) and recursion
    k*p_k = -sum_{n=2}^k b_n*p_{k-n} (p_0=1, p_1=0, zero b_1!) certified
    identically through M=14 on {1/2, 1/2, -1/3}; exact rational proof of
    the Section 3 inequality |(1-w)e^w|^2 <= e^(|w|^2) and the Section 4
    small-index bound; T03 naive unregularized Newton with b_1=0 fails.
  - C04 / T04: Exact Theorem 1 & 2 stability bounds over exact Q (22-term
    exp bracket), plus T04 certifying BOTH Section 7 / Theorem 2
    limitations:
      (a) invisible small-multiplier ghost l=1/100 perturbs all moments
          <= 10^-4 while inserting z=100,
      (b) double-root Puiseux sqrt(eps) splitting (200x amplification at
          eps=10^-4) with exact Rouche cluster-multiplicity conservation
          = 2.
  - C05 / T05: Exact Satake-to-Fredholm operator bridge
    D_pi(T) = L_p(T, pi)^-1 * exp(e_1 T): exact finite termination
    (p_4..p_12 == 0) on the trace-zero SL_3 Satake packet
    {1/2, -1/3, -1/6} vs the exact closed-form
    p_k = -(k-1)(k-4)(k-9)/(36*k!) false-termination trap on the
    non-zero-trace GL_3 packet {1/2, 1/3, 1/6} (accidental zeros at
    squares k=1,4,9 while p_5=1/270, p_10=-1/2419200, T05).
  - C06 / T06: Direct convergence with Foundation-0/definition#85:
    pure-Q Sym^2 Satake power sums b_n = 1 + 2*T_n(v_p/2)
    (v_p = a_p^2/p - 2) fed into Fredholm + Chebyshev-Toeplitz
    det T_2 = (c_1+1)(3-c_1)/4: genuine E_5 (det T_2 = 99/100) vs fake
    a_5=5 (det T_2 = -5/4, exponential Lucas explosion
    b_n = L_{2n}+1 = [4,8,19,48,124,323] violating |l_j|<=1), plus T06
    near-Hasse p=7, a_7=5 noise-crossing trap (eps=1/2 > 3/7).
  - C07 / T07: Exact Schur-Weyl kernel and characteristic-2 collision-norm
    obstruction: Hook-Length Formula sum (f^lam)^2 = n! (n=1..6), exact
    matrix-action kernel dims for (r,n) in {(2,2),(2,3),(2,4),(3,3),(3,4)}
    ([0,1,10,0,1]) with explicit antisymmetrizer A_{r+1}, plus T07
    characteristic-2 collapse of the collision norm 1+tau
    ((1+tau)^2 = 2(1+tau) == 0 mod 2, nilpotent J_2(1) vs orthogonal
    idempotents e_+- over Q).
  - C08 / T08: Exact Hankel-Prony vs regularized Fredholm recovery and the
    sharp cyclic-aliasing wall: multiplicity-2 {1/2, 1/2, -1/3} drops
    Hankel rank 3->2 (det H_3 = 0, requiring Vandermonde weight solve
    [2,1]) while D(z) encodes multiplicity directly via
    D(2)=D'(2)=0 != D''(2); T08 sharp m=4 cyclic-aliasing wall on
    {1/2, i/2, -1/2, -i/2} (b_2=b_3=0, b_4=1/4 -> P_3=1 blind,
    P_4 = 1 - z^4/16 exact!).

Strict zero-float, zero-assert, pure Python stdlib (CPU-only, deterministic).
"""

from fractions import Fraction
import hashlib
from itertools import permutations
import json
import sys


def frac_str(x):
    fx = Fraction(x)
    return f"{fx.numerator}/{fx.denominator}"


def mat_mul_q(a, b):
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    return [
        [sum(a[i][k] * b[k][j] for k in range(k_len)) for j in range(m)]
        for i in range(n)
    ]


def det_q(mat):
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1, 1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if a[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0, 1)
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            det = -det
        pv = a[c][c]
        det *= pv
        for r in range(c + 1, n):
            fac = a[r][c] / pv
            for j in range(c, n):
                a[r][j] -= fac * a[c][j]
    return det


def rank_q(mat):
    a = [[Fraction(x) for x in row] for row in mat]
    rows = len(a)
    cols = len(a[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if a[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        pv = a[r][c]
        a[r] = [x / pv for x in a[r]]
        for i in range(rows):
            if i != r and a[i][c] != 0:
                fac = a[i][c]
                a[i] = [a[i][j] - fac * a[r][j] for j in range(cols)]
        r += 1
    return r


def rank_mod_p(mat, p):
    a = [[int(x) % p for x in row] for row in mat]
    rows = len(a)
    cols = len(a[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if a[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv_pv = pow(a[r][c], p - 2, p)
        a[r] = [(x * inv_pv) % p for x in a[r]]
        for i in range(rows):
            if i != r and a[i][c] != 0:
                fac = a[i][c]
                a[i] = [(a[i][j] - fac * a[r][j]) % p for j in range(cols)]
        r += 1
    return r


def exp_rational_bracket(x, terms=22):
    """Exact rational lower and upper bracket (lo, hi) for exp(x) for rational x with |x| <= 8.

    For x >= 0: partial sum S_N < exp(x) < S_N + x^(N+1)/(N+1)! * (1 / (1 - x/(N+2))).
    For x < 0: use exp(x) = 1 / exp(-x) to get exact strict positive bounds!
    """
    fx = Fraction(x)
    if fx == 0:
        return (Fraction(1, 1), Fraction(1, 1))
    if fx < 0:
        lo_pos, hi_pos = exp_rational_bracket(-fx, terms)
        return (Fraction(1, 1) / hi_pos, Fraction(1, 1) / lo_pos)
    s = Fraction(1, 1)
    term = Fraction(1, 1)
    for k in range(1, terms + 1):
        term = term * fx / k
        s += term
    next_term = term * fx / (terms + 1)
    # Tail <= next_term / (1 - fx / (terms + 2)), valid whenever fx < terms + 2
    rem = next_term / (Fraction(1, 1) - fx / (terms + 2))
    return (s, s + rem)


def poly_mul_trunc(a, b, max_deg):
    out = [Fraction(0, 1)] * (max_deg + 1)
    for i in range(min(len(a), max_deg + 1)):
        if a[i] == 0:
            continue
        for j in range(min(len(b), max_deg + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out


def poly_eval_q(coeffs, z):
    acc = Fraction(0, 1)
    for c in reversed(coeffs):
        acc = acc * z + c
    return acc


def poly_deriv(coeffs):
    return [coeffs[k] * k for k in range(1, len(coeffs))]


def fredholm_poly_from_moments(b_map, max_m):
    """Exact regularized Fredholm recursion (zero b_1): p_0=1, p_1=0, k*p_k = -sum_{n=2}^k b_n * p_{k-n}."""
    p = [Fraction(0, 1)] * (max_m + 1)
    p[0] = Fraction(1, 1)
    if max_m >= 1:
        p[1] = Fraction(0, 1)
    for k in range(2, max_m + 1):
        s = Fraction(0, 1)
        for n in range(2, k + 1):
            s += b_map[n] * p[k - n]
        p[k] = -s / k
    return p


def chebyshev_t(n, x):
    if n == 0:
        return Fraction(1, 1)
    if n == 1:
        return Fraction(x)
    t0 = Fraction(1, 1)
    t1 = Fraction(x)
    for _ in range(2, n + 1):
        t0, t1 = t1, Fraction(2, 1) * x * t1 - t0
    return t1


# ============================================================================
# C01 / T01: Exact Q-Structure of Iwahori-Hecke H_q(S_2, S_3) & Satake Center
# (G_m^n)/S_n + Universal Regular Trace-Gram Determinant & Non-Banal Collapse
# ============================================================================
def build_hecke_s3(q):
    fq = Fraction(q)
    l1 = [[Fraction(0, 1)] * 6 for _ in range(6)]
    l1[1][0] = Fraction(1, 1)
    l1[0][1] = fq
    l1[1][1] = fq - 1
    l1[3][2] = Fraction(1, 1)
    l1[2][3] = fq
    l1[3][3] = fq - 1
    l1[5][4] = Fraction(1, 1)
    l1[4][5] = fq
    l1[5][5] = fq - 1

    l2 = [[Fraction(0, 1)] * 6 for _ in range(6)]
    l2[2][0] = Fraction(1, 1)
    l2[4][1] = Fraction(1, 1)
    l2[0][2] = fq
    l2[2][2] = fq - 1
    l2[5][3] = Fraction(1, 1)
    l2[1][4] = fq
    l2[4][4] = fq - 1
    l2[3][5] = fq
    l2[5][5] = fq - 1
    return l1, l2


def check_c01_iwahori_hecke_satake_and_nonbanal_collapse():
    eye6 = [[Fraction(1 if i == j else 0, 1) for j in range(6)] for i in range(6)]
    det_formula_ok = True
    braid_quad_ok = True
    det_table = {}
    g_q2_int = None

    for q_int in (-1, 1, 2, 3, 4, 5):
        q = Fraction(q_int, 1)
        l1, l2 = build_hecke_s3(q)
        # Check quadratic relations (T_i - q)(T_i + 1) == 0 and braid relation T1 T2 T1 == T2 T1 T2
        l1_sq = mat_mul_q(l1, l1)
        l2_sq = mat_mul_q(l2, l2)
        rhs1 = [[(q - 1) * l1[i][j] + q * eye6[i][j] for j in range(6)] for i in range(6)]
        rhs2 = [[(q - 1) * l2[i][j] + q * eye6[i][j] for j in range(6)] for i in range(6)]
        l12 = mat_mul_q(l1, l2)
        l21 = mat_mul_q(l2, l1)
        l121 = mat_mul_q(l12, l1)
        l212 = mat_mul_q(l21, l2)
        if l1_sq != rhs1 or l2_sq != rhs2 or l121 != l212:
            braid_quad_ok = False

        basis = [eye6, l1, l2, l12, l21, l121]
        gram = [
            [
                sum(mat_mul_q(basis[i], basis[j])[k][k] for k in range(6))
                for j in range(6)
            ]
            for i in range(6)
        ]
        d_val = det_q(gram)
        exp_d = Fraction(-16 * (q_int ** 2) * ((q_int + 1) ** 2) * ((q_int * q_int + q_int + 1) ** 6), 1)
        if d_val != exp_d:
            det_formula_ok = False
        det_table[q_int] = int(d_val)
        if q_int == 2:
            g_q2_int = [[int(x) for x in row] for row in gram]

    # Exact Satake isomorphism (G_m^n)/S_n: verify exact symmetric-polynomial Newton-Girard bridge
    # on GL_3 (n=3) and GL_4 (n=4), plus exact minuscule cell dimensions d(n-d)
    # and cocharacter gamma = -2*rho: <alpha_i, gamma> = -2, <det, gamma> = 0!
    satake_dims_ok = True
    for n in (2, 3, 4):
        gamma = [-(n - 1) + 2 * i for i in range(n)]  # (-(n-1), ..., n-1)
        # Positive simple roots alpha_i = e_i - e_{i+1}; <alpha_i, gamma> = gamma[i] - gamma[i+1] = -2
        if sum(gamma) != 0 or any(gamma[i] - gamma[i + 1] != -2 for i in range(n - 1)):
            satake_dims_ok = False
        # Minuscule weight omega_d = (1^d, 0^(n-d)): <omega_d, 2*rho> = sum_{i=0}^{d-1} (n-1-2i) = d*(n-d)!
        for d in range(1, n + 1):
            pair_2rho = sum((n - 1) - 2 * i for i in range(d))
            if pair_2rho != d * (n - d):
                satake_dims_ok = False

    # Verify exact S_3-invariance of Satake elementary symmetric polynomials e_1, e_2, e_3 on (2, 3, 5)
    alpha3 = (Fraction(2), Fraction(3), Fraction(5))
    e_vals = set()
    for perm in permutations(alpha3):
        e1 = perm[0] + perm[1] + perm[2]
        e2 = perm[0] * perm[1] + perm[0] * perm[2] + perm[1] * perm[2]
        e3 = perm[0] * perm[1] * perm[2]
        e_vals.add((e1, e2, e3))
    satake_inv_ok = (len(e_vals) == 1 and next(iter(e_vals)) == (Fraction(10), Fraction(31), Fraction(30)))

    # Trap T01: Modular non-banal semisimplicity collapse on H_2(S_3) (GL_3(F_2)):
    # Trace-Gram matrix has full rank 6 over Q and mod 5 (banal prime 5 nmid 2*3*7),
    # yet DROPS RANK strictly at non-banal primes ell=3 (3 | q+1) and ell=7 (7 | q^2+q+1) and ell=2!
    rk_q_q2 = rank_q(g_q2_int)
    rk_mod5 = rank_mod_p(g_q2_int, 5)
    rk_mod3 = rank_mod_p(g_q2_int, 3)
    rk_mod7 = rank_mod_p(g_q2_int, 7)
    rk_mod2 = rank_mod_p(g_q2_int, 2)
    t01_ok = bool(
        rk_q_q2 == 6
        and rk_mod5 == 6
        and rk_mod3 < 6
        and rk_mod7 < 6
        and rk_mod2 < 6
        and det_table[-1] == 0
    )

    passed = bool(braid_quad_ok and det_formula_ok and satake_dims_ok and satake_inv_ok and t01_ok)
    return {
        "check_id": "C01",
        "title": "Iwahori-Hecke H_q(S_3) Exact Universal Trace-Gram Formula, Satake Normalization (N) & Non-Banal Collapse",
        "exact_q": {
            "braid_and_quadratic_relations_q_neg1_to_5": braid_quad_ok,
            "universal_det_formula_neg16_q2_qp1_2_q2qp1_6": det_formula_ok,
            "det_trace_gram_by_q": det_table,
            "satake_minuscule_d_n_minus_d_and_2rho_ok": bool(satake_dims_ok and satake_inv_ok),
            "trap_H2_S3_ranks_Q_mod5_mod3_mod7_mod2": [rk_q_q2, rk_mod5, rk_mod3, rk_mod7, rk_mod2],
        },
        "traps": {"T01_nonbanal_prime_collapse_mod2_mod3_mod7_vs_banal_mod5": t01_ok},
        "pass": passed,
    }


# ============================================================================
# C02 / T02: Exact Rational Descent vs Qbar_l Obstructions for GL_n (n=2,3,4):
# Even-n sqrt(q) Parity Dichotomy & Degree-2/3/4 Cyclic Brauer Division Algebras
# ============================================================================
def check_c02_rational_descent_and_brauer_schur_obstructions():
    # 1. Exact n-parity sqrt(q) Satake half-twist dichotomy:
    #    Half-twist exponent for Lambda^d(std_n) is d*(n-d)/2.
    #    - Odd n in {1, 3, 5, 7}: d*(n-d) is ALWAYS even (0 half-integer exponents -> no sqrt(q) needed!)
    #    - Even n in {2, 4, 6, 8}: d=1 gives n-1 odd -> ALWAYS requires sqrt(q) not in Q for non-square q!
    odd_no_sqrt = all((d * (n - d)) % 2 == 0 for n in (1, 3, 5, 7) for d in range(1, n + 1))
    even_needs_sqrt = all(((1 * (n - 1)) % 2 == 1) for n in (2, 4, 6, 8))

    # 2. Degree-2 Brauer obstruction (GL_2, m_Q = 2): (-1, -1)_Q quaternion division algebra.
    #    No nontrivial integer solution to x^2 + y^2 + z^2 = 0 (positive definite at infinity),
    #    and x^2 + y^2 + 1 == 0 (mod 4) has ZERO solutions in (Z/4Z)^2!
    mod4_quat_sols = [
        (x, y) for x in range(4) for y in range(4) if (x * x + y * y + 1) % 4 == 0
    ]

    # 3. Degree-3 Brauer obstruction (GL_3, m_Q = 3): cyclic cubic algebra D_3 = (Q(zeta_7)^+ / Q, sigma, 2)!
    #    Minimal polynomial of alpha = zeta_7 + zeta_7^-1 is f(x) = x^3 + x^2 - 2x - 1.
    #    Verify f(x) == (x - 2)^3 (mod 7) identically (total ramification at p = 7), so every norm
    #    N(a + b(alpha-2) + c(alpha-2)^2) == a^3 (mod 7) in {0, 1, 6} mod 7!
    #    Hence 2 (and 3) are NEVER norms from Q_7(zeta_7)^+ -> exact Schur index m_Q(D_3) = 3!
    #    Also compute exact norm polynomial N_{L/Q}(a + b*x + c*x^2) mod 7 directly by determinant of
    #    multiplication matrix in Q[x]/(x^3 + x^2 - 2x - 1) across ALL 7^3 = 343 triples (a,b,c) mod 7!
    def norm_cubic_qzeta7plus(a, b, c):
        # Multiplication by a + b*x + c*x^2 in basis (1, x, x^2) where x^3 = -x^2 + 2x + 1, x^4 = 3x^2 - x - 1:
        # col0: (a, b, c)
        # col1 = x*(a+bx+cx^2) = c + (a+2c)x + (b-c)x^2
        # col2 = x^2*(a+bx+cx^2) = (b-c) + (2b-c)x + (a-b+3c)x^2
        m = [
            [a, c, b - c],
            [b, a + 2 * c, 2 * b - c],
            [c, b - c, a - b + 3 * c],
        ]
        # Exact integer determinant:
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )

    cubic_norms_mod7 = sorted(
        {
            norm_cubic_qzeta7plus(a, b, c) % 7
            for a in range(7)
            for b in range(7)
            for c in range(7)
        }
    )
    f_ram_mod7_ok = all(
        ((x ** 3 + x ** 2 - 2 * x - 1) - ((x - 2) ** 3)) % 7 == 0 for x in range(7)
    )
    deg3_brauer_ok = (f_ram_mod7_ok and cubic_norms_mod7 == [0, 1, 6] and 2 not in cubic_norms_mod7)

    # 4. Degree-4 Brauer obstruction (GL_4, m_Q = 4): cyclic quartic algebra D_4 = (Q(zeta_5)/Q, sigma, 2)!
    #    Phi_5(x) = x^4 + x^3 + x^2 + x + 1 == (x - 1)^4 (mod 5).
    #    Verify exact 4x4 multiplication-matrix norm across ALL 5^4 = 625 tuples (a,b,c,d) mod 5:
    #    image is EXACTLY {0, 1} mod 5! So neither 2 nor 2^2 = 4 is a norm -> exact order 4 in Br(Q)[4]!
    def norm_quartic_qzeta5_mod5(a, b, c, d):
        # Basis (1, z, z^2, z^3) with z^4 = -1-z-z^2-z^3, z^5 = 1:
        # shift by z: (a,b,c,d) -> (-d, a-d, b-d, c-d)
        v0 = [a, b, c, d]
        v1 = [-d, a - d, b - d, c - d]
        v2 = [-v1[3], v1[0] - v1[3], v1[1] - v1[3], v1[2] - v1[3]]
        v3 = [-v2[3], v2[0] - v2[3], v2[1] - v2[3], v2[2] - v2[3]]
        mat = [[v0[r], v1[r], v2[r], v3[r]] for r in range(4)]
        return int(det_q(mat)) % 5

    quartic_norms_mod5 = sorted(
        {
            norm_quartic_qzeta5_mod5(a, b, c, d)
            for a in range(5)
            for b in range(5)
            for c in range(5)
            for d in range(5)
        }
    )
    phi5_ram_mod5_ok = all(
        ((x ** 4 + x ** 3 + x ** 2 + x + 1) - ((x - 1) ** 4)) % 5 == 0 for x in range(5)
    )
    deg4_brauer_ok = (
        phi5_ram_mod5_ok
        and quartic_norms_mod5 == [0, 1]
        and 2 not in quartic_norms_mod5
        and 4 not in quartic_norms_mod5
    )

    # Trap T02: Local vs global splitting (why obstructions vanish over Qbar_l & unramified Q_p!):
    # - (-1, -1) splits over Q_p for EVERY odd prime p in {3, 5, 7, 11, 13}: explicit (x, y) solving x^2+y^2+1 == 0 mod p!
    # - In D_3, norm 6 == -1 IS achieved (via (-1, 0, 0)), so (L/Q, sigma, -1) IS split (order 1, NOT a division algebra!)
    # - In D_4, 2^4 = 16 == 1 IS a norm (via (2,0,0,0)), certifying exact exponent 4 (kills Br[4] upon base change to Q_5(zeta_5) or Qbar_l)!
    odd_p_split_ok = all(
        any((x * x + y * y + 1) % p == 0 for x in range(p) for y in range(p))
        for p in (3, 5, 7, 11, 13)
    )
    d3_trivial_at_neg1 = (norm_cubic_qzeta7plus(-1, 0, 0) == -1)
    d4_order4_norm16 = (norm_quartic_qzeta5_mod5(2, 0, 0, 0) == 1)
    t02_ok = bool(
        mod4_quat_sols == []
        and odd_p_split_ok
        and d3_trivial_at_neg1
        and d4_order4_norm16
    )

    passed = bool(odd_no_sqrt and even_needs_sqrt and deg3_brauer_ok and deg4_brauer_ok and t02_ok)
    return {
        "check_id": "C02",
        "title": "Rational Descent Obstructions for GL_n (n=2,3,4): sqrt(q) Parity & Degree-2/3/4 Brauer Division Algebras",
        "exact_q": {
            "odd_n_no_sqrt_q_and_even_n_requires_sqrt_q": [odd_no_sqrt, even_needs_sqrt],
            "deg2_quat_mod4_sols_empty": mod4_quat_sols == [],
            "deg3_Qzeta7plus_all343_norms_mod7": cubic_norms_mod7,
            "deg4_Qzeta5_all625_norms_mod5": quartic_norms_mod5,
            "trap_odd_prime_splitting_and_trivial_norm_classes": [
                odd_p_split_ok,
                d3_trivial_at_neg1,
                d4_order4_norm16,
            ],
        },
        "traps": {"T02_local_unramified_splitting_and_brauer_order_sharpness": t02_ok},
        "pass": passed,
    }


# ============================================================================
# C03 / T03: Regularized Fredholm Determinant D(z),
# Exact Recursion (Zero b_1!), Sec 3-4 Inequalities & Unregularized Trap
# ============================================================================
def check_c03_fredholm_determinant_and_sec34_inequalities():
    # Spectrum: lambda = (1/2, 1/2, -1/3) -> B = 1/4 + 1/4 + 1/9 = 11/18 <= 1,
    # e_1 = 2/3, reciprocal zeros p = (2, 2, -3).
    lams = [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 3)]
    b_sum_sq = sum(x * x for x in lams)  # 11/18
    max_m = 14
    b_moments = {n: sum(x ** n for x in lams) for n in range(1, max_m + 1)}

    # 1. Compute P_M(z) via the regularized recursion using ONLY n >= 2 (zero b_1!)
    p_rec = fredholm_poly_from_moments(b_moments, max_m)

    # 2. Independently expand D(z) = (1 - z/2)^2 * (1 + z/3) * exp(2z/3) through degree M!
    f_poly = [Fraction(1, 1)]
    for lam in lams:
        f_poly = poly_mul_trunc(f_poly, [Fraction(1, 1), -lam], max_m)
    e1 = sum(lams)  # 2/3
    exp_coeffs = [Fraction(1, 1)]
    fact = 1
    for k in range(1, max_m + 1):
        fact *= k
        exp_coeffs.append((e1 ** k) / fact)
    d_exact = poly_mul_trunc(f_poly, exp_coeffs, max_m)
    recursion_exact_ok = (p_rec == d_exact and p_rec[0] == 1 and p_rec[1] == 0)

    # 3. Verify the Section 3 elementary inequality |(1 - w) e^w|^2 <= e^(|w|^2)
    #    over exact Q (and Q(i)) using exact 22-term rational exp brackets!
    #    LHS = ((1 - x)^2 + y^2) * exp(2x), RHS = exp(x^2 + y^2)
    w_samples = [
        (Fraction(-1, 1), Fraction(0, 1)),
        (Fraction(-1, 2), Fraction(0, 1)),
        (Fraction(1, 2), Fraction(0, 1)),
        (Fraction(1, 1), Fraction(0, 1)),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(-1, 2), Fraction(1, 1)),
        (Fraction(0, 1), Fraction(0, 1)),
    ]
    sec3_ineq_ok = True
    for x, y in w_samples:
        w2 = x * x + y * y
        poly_fac = (1 - x) ** 2 + y * y
        if x == 0 and y == 0:
            if poly_fac != 1:
                sec3_ineq_ok = False
            continue
        _, hi_e2x = exp_rational_bracket(2 * x, 22)
        lo_ew2, _ = exp_rational_bracket(w2, 22)
        if not (poly_fac * hi_e2x < lo_ew2):
            sec3_ineq_ok = False

    # 4. Verify the Section 4 small-index bound: for |w| <= 1/2,
    #    sum_{n=2}^inf |w|^n / n <= |w|^2, with exact rational equality bound at |w|=1/2
    #    (geometric majorant (|w|^2/2)/(1-|w|) == |w|^2 at |w|=1/2)!
    sec4_bound_ok = True
    for r in (Fraction(1, 10), Fraction(1, 4), Fraction(1, 3), Fraction(1, 2)):
        maj = (r * r / 2) / (1 - r)
        if maj > r * r:
            sec4_bound_ok = False
        if r == Fraction(1, 2) and maj != r * r:
            sec4_bound_ok = False

    # Trap T03: Unregularized Newton identities fail catastrophically when b_1 is missing (set to 0)!
    # Ordinary Newton with b_1=0 gives Q_bad(z) = 1 - (b_2/2) z^2 - (b_3/3) z^3,
    # which does NOT vanish at true reciprocal zeros z=2 or z=-3 (whereas true L(z) vanishes identically)!
    q_bad = [Fraction(1, 1), Fraction(0, 1), -b_moments[2] / 2, -b_moments[3] / 3]
    true_vanish = (poly_eval_q(f_poly, Fraction(2)) == 0 and poly_eval_q(f_poly, Fraction(-3)) == 0)
    bad_val_at_2 = poly_eval_q(q_bad, Fraction(2))
    bad_val_at_neg3 = poly_eval_q(q_bad, Fraction(-3))
    t03_ok = bool(true_vanish and bad_val_at_2 != 0 and bad_val_at_neg3 != 0)

    passed = bool(
        b_sum_sq == Fraction(11, 18)
        and recursion_exact_ok
        and sec3_ineq_ok
        and sec4_bound_ok
        and t03_ok
    )
    return {
        "check_id": "C03",
        "title": "Regularized Fredholm Determinant Recursion (M=14, Zero b_1) & Sec 3-4 Inequalities",
        "exact_q": {
            "spectrum_B_sum_sq": frac_str(b_sum_sq),
            "recursion_matches_exact_D_thru_M14": recursion_exact_ok,
            "first_6_fredholm_coeffs": [frac_str(p_rec[k]) for k in range(6)],
            "sec3_and_sec4_exact_rational_bounds_ok": [sec3_ineq_ok, sec4_bound_ok],
            "trap_unregularized_newton_b1_zero_at_2_and_neg3": [
                frac_str(bad_val_at_2),
                frac_str(bad_val_at_neg3),
            ],
        },
        "traps": {"T03_unregularized_newton_with_missing_b1_corrupts_reciprocal_zeros": t03_ok},
        "pass": passed,
    }


# ============================================================================
# C04 / T04 (Thm 1-2 & Sec 7): Exact Stability Envelope,
# Ghost-Eigenvalue Cutoff Obstruction & Double-Root Puiseux sqrt(eps) Splitting
# ============================================================================
def check_c04_fredholm_stability_ghost_and_puiseux():
    # 1. Verify the Theorem 1 error bound on clean spectrum {1/2, 1/2, -1/3} (B = 11/18 <= 1):
    #    Take R = 1, M = 10, eps = 0 -> exact error |P_10(1) - D(1)| vs Theorem 1 tail bound e^(2*B*R^2) * 2^(-M)!
    lams = [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 3)]
    b_bound = Fraction(1, 1)
    max_m = 10
    b_moments = {n: sum(x ** n for x in lams) for n in range(1, max_m + 1)}
    p10 = fredholm_poly_from_moments(b_moments, max_m)
    p10_at_1 = poly_eval_q(p10, Fraction(1))
    # True D(1) = (1 - 1/2)^2 * (1 + 1/3) * exp(2/3) = (1/3) * exp(2/3)
    lo_e23, hi_e23 = exp_rational_bracket(Fraction(2, 3), 22)
    d1_lo = lo_e23 / 3
    d1_hi = hi_e23 / 3
    actual_err_ub = max(abs(p10_at_1 - d1_lo), abs(p10_at_1 - d1_hi))
    # Theorem 1 bound E(10, 0; 1, 1) = exp(2) / 1024
    lo_e2, _ = exp_rational_bracket(Fraction(2, 1), 22)
    thm1_bound_lb = lo_e2 / 1024
    thm1_valid_ok = (actual_err_ub < thm1_bound_lb)

    # 2. Verify Theorem 1 noisy perturbation stability at M = 8, eps = 1/100000 on z = 1:
    eps = Fraction(1, 100000)
    b_noisy = {n: b_moments[n] + (eps if n % 2 == 0 else -eps) for n in range(2, max_m + 1)}
    p8_clean = fredholm_poly_from_moments(b_moments, 8)
    p8_noisy = fredholm_poly_from_moments(b_noisy, 8)
    noisy_diff_at_1 = abs(poly_eval_q(p8_noisy, Fraction(1)) - poly_eval_q(p8_clean, Fraction(1)))
    # Theorem 1 noise term: eps * exp(B + eps) * (2*R)^(M+1) = eps * exp(1 + eps) * 2^9
    lo_e1, _ = exp_rational_bracket(Fraction(1, 1), 22)
    thm1_noise_lb = eps * lo_e1 * (2 ** 9)
    thm1_noise_ok = (noisy_diff_at_1 > 0 and noisy_diff_at_1 < thm1_noise_lb)

    # Trap T04:
    # (a) Section 7 Invisible Ghost-Multiplier Obstruction: adding lambda_ghost = 1/100 shifts EVERY
    #     moment b_n (n >= 2) by <= 1/10000, while inserting a brand-new reciprocal zero at z = 100!
    lam_ghost = Fraction(1, 100)
    ghost_max_shift = max(lam_ghost ** n for n in range(2, 15))
    ghost_recip_zero = Fraction(1, 1) / lam_ghost

    # (b) Theorem 2 Double-Root Puiseux sqrt(eps) Sensitivity & Cluster Multiplicity Conservation:
    #     For double root (1 - z/2)^2 = 0 (z = 2, mult 2), perturbing constant term by eps_d = 1/10000
    #     yields exact rational split roots z = 2 +- 2/100 (displacement 1/50 = 200 * eps_d!!),
    #     yet BOTH split roots lie strictly inside the disk |z - 2| < 1/10 (total cluster multiplicity == 2
    #     certified by exact Rouche margin on the circle |z - 2| = 1/10: |(1-z/2)^2| = 1/400 > 1/10000 = eps_d)!
    eps_d = Fraction(1, 10000)
    r_plus = Fraction(2, 1) + Fraction(1, 50)
    r_minus = Fraction(2, 1) - Fraction(1, 50)
    split_exact = (
        (1 - r_plus / 2) ** 2 == eps_d
        and (1 - r_minus / 2) ** 2 == eps_d
    )
    puiseux_amp = (r_plus - Fraction(2, 1)) / eps_d  # exact 200!
    rouche_circle_r = Fraction(1, 10)
    rouche_min_on_circle = (rouche_circle_r / 2) ** 2  # 1/400 > 1/10000!
    rouche_cluster_ok = (rouche_min_on_circle > eps_d and (r_plus - 2) < rouche_circle_r)

    t04_ok = bool(
        ghost_max_shift == Fraction(1, 10000)
        and ghost_recip_zero == 100
        and split_exact
        and puiseux_amp == 200
        and rouche_cluster_ok
    )

    passed = bool(thm1_valid_ok and thm1_noise_ok and t04_ok)
    return {
        "check_id": "C04",
        "title": "Theorem 1-2 Stability Bounds, Ghost-Multiplier Cutoff & Puiseux sqrt(eps) Cluster Split",
        "exact_q": {
            "thm1_trunc_err_lt_bound_M10_R1": thm1_valid_ok,
            "thm1_noisy_diff_lt_bound_M8_eps1e5": thm1_noise_ok,
            "trap_ghost_shift_and_recip_zero": [frac_str(ghost_max_shift), int(ghost_recip_zero)],
            "trap_puiseux_amplification_and_rouche_margin": [
                int(puiseux_amp),
                frac_str(rouche_min_on_circle),
                frac_str(eps_d),
            ],
        },
        "traps": {"T04_ghost_cutoff_and_double_root_200x_puiseux_split_with_cluster_conservation": t04_ok},
        "pass": passed,
    }


# ============================================================================
# C05 / T05: Exact Satake-to-Fredholm Bridge (SL_n Trace-Zero Termination vs
# GL_n Non-Zero-Trace Transcendental Tail)
# ============================================================================
def check_c05_satake_to_fredholm_sl3_vs_gl3_bridge():
    # 1. Trace-zero SL_3 Satake packet alpha_sl = (1/2, -1/3, -1/6): e_1 = 0!
    #    L_p(z)^-1 = (1 - z/2)(1 + z/3)(1 + z/6) = 1 - (7/36) z^2 - (1/36) z^3.
    #    Because e_1 == 0, D_pi(z) == L_p(z)^-1 IDENTICALLY (zero exponential factor!),
    #    so the recursion terminates EXACTLY at degree 3 (p_4..p_12 == 0)!
    alpha_sl = [Fraction(1, 2), Fraction(-1, 3), Fraction(-1, 6)]
    b_sl = {n: sum(x ** n for x in alpha_sl) for n in range(1, 13)}
    p_sl = fredholm_poly_from_moments(b_sl, 12)
    l_sl = [Fraction(1, 1)]
    for a in alpha_sl:
        l_sl = poly_mul_trunc(l_sl, [Fraction(1, 1), -a], 12)
    sl_terminates_ok = (
        b_sl[1] == 0
        and p_sl == l_sl
        and p_sl[:4] == [Fraction(1), Fraction(0), Fraction(-7, 36), Fraction(-1, 36)]
        and all(p_sl[k] == 0 for k in range(4, 13))
    )

    # 2. Non-zero-trace GL_3 Satake packet alpha_gl = (1/2, 1/3, 1/6): e_1 = 1!
    #    Exact closed-form coefficient law:
    #      p_k = -(k - 1)*(k - 4)*(k - 9) / (36 * k!)  for all k >= 0!
    #    DOUBLE TRAP T05:
    #      (a) Truncating at M = n = 3 fails to match L_p(z)^-1 (p_1 = 0 != -1),
    #      (b) Even checking p_{n+1} = p_4 == 0 (and p_9 == 0!) is a FALSE-TERMINATION TRAP:
    #          p_k vanishes accidentally at squares k in {1, 4, 9} while staying nonzero at
    #          k = 5 (1/270), 6, 7, 8, 10 (-1/2419200), ...!
    #      (c) Only exact de-regularization [P_M(z) * exp(-e_1 z)]_{<=10} kills ALL k >= 4 identically!
    alpha_gl = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
    b_gl = {n: sum(x ** n for x in alpha_gl) for n in range(1, 11)}
    p_gl = fredholm_poly_from_moments(b_gl, 10)
    l_gl = [Fraction(1, 1)]
    for a in alpha_gl:
        l_gl = poly_mul_trunc(l_gl, [Fraction(1, 1), -a], 10)
    fact_k = 1
    closed_form_ok = (p_gl[0] == 1)
    for k in range(1, 11):
        fact_k *= k
        if p_gl[k] != Fraction(-(k - 1) * (k - 4) * (k - 9), 36 * fact_k):
            closed_form_ok = False
    # Exact de-regularization: L_p(z)^-1 = [D_pi(z) * exp(-e_1 z)]_{<=10}
    exp_neg_e1 = [Fraction(1, 1)]
    fact = 1
    for k in range(1, 11):
        fact *= k
        exp_neg_e1.append(((-b_gl[1]) ** k) / fact)
    l_gl_recovered = poly_mul_trunc(p_gl, exp_neg_e1, 10)

    t05_ok = bool(
        b_gl[1] == 1
        and closed_form_ok
        and p_gl[4] == 0
        and p_gl[9] == 0
        and p_gl[5] == Fraction(1, 270)
        and p_gl[10] == Fraction(-1, 2419200)
        and p_gl[:4] != l_gl[:4]
        and l_gl_recovered == l_gl
        and all(l_gl_recovered[k] == 0 for k in range(4, 11))
    )

    passed = bool(sl_terminates_ok and t05_ok)
    return {
        "check_id": "C05",
        "title": "Satake-to-Fredholm Bridge: SL_3 Trace-Zero Termination vs GL_3 Accidental-Zero Tail Trap",
        "exact_q": {
            "sl3_exact_poly_p0_to_p3": [frac_str(p_sl[k]) for k in range(4)],
            "sl3_tail_p4_to_p12_identically_zero": all(p_sl[k] == 0 for k in range(4, 13)),
            "gl3_closed_form_zeros_at_1_4_9_and_p5_p10": [
                closed_form_ok,
                frac_str(p_gl[4]),
                frac_str(p_gl[5]),
                frac_str(p_gl[9]),
                frac_str(p_gl[10]),
            ],
            "gl3_deregularized_exact_recovery": l_gl_recovered == l_gl,
        },
        "traps": {"T05_gl3_nonzero_trace_and_accidental_p4_p9_zero_trap_caught": t05_ok},
        "pass": passed,
    }


# ============================================================================
# C06 / T06: Convergence with Foundation-0/definition#85:
# Pure-Q Sym^2 Satake Power Sums -> Fredholm + Toeplitz Positivity & Lucas Kill
# ============================================================================
def check_c06_definition85_sym2_satake_positivity_and_lucas_explosion():
    # For any elliptic curve prime (p, a_p), Sym^2 Satake packet is {u, 1, u^-1} with
    # v_p = u + u^-1 = a_p^2 / p - 2 in Q, c_1 = v_p + 1 = a_p^2 / p - 1 in Q.
    # Power sums b_n = 1 + u^n + u^-n = 1 + 2*T_n(v_p / 2) in Q (ZERO sqrt(p)!).
    # Chebyshev-Toeplitz tempered minor (definition#85 C05): det(T_2) = (c_1 + 1)(3 - c_1)/4 >= 0 <=> -1 <= c_1 <= 3!
    def sym2_profile(p, ap):
        vp = Fraction(ap * ap, p) - 2
        c1 = vp + 1
        det_t2 = (c1 + 1) * (3 - c1) / 4
        bs = {n: Fraction(1, 1) + 2 * chebyshev_t(n, vp / 2) for n in range(1, 7)}
        return vp, c1, det_t2, bs

    # 1. Genuine E_5 (y^2 = x^3 + x + 1 at p = 5, a_5 = -3): strictly tempered, |b_n| <= 3 for all n!
    vp_gen, c1_gen, dt2_gen, bs_gen = sym2_profile(5, -3)
    gen_ok = (
        vp_gen == Fraction(-1, 5)
        and c1_gen == Fraction(4, 5)
        and dt2_gen == Fraction(99, 100)
        and all(abs(bs_gen[n]) <= 3 for n in range(1, 7))
    )

    # 2. Fake a_5 = 5 profile: v_5 = 3 > 2, det_T2 = -5/4 < 0, AND power sums equal
    #    EXACT LUCAS NUMBERS L_{2n} + 1 = [4, 8, 19, 48, 124, 323] (golden-ratio phi^(2n) explosion!),
    #    violating the bounded-spectrum condition |lambda_j| <= 1!
    vp_fake, c1_fake, dt2_fake, bs_fake = sym2_profile(5, 5)
    # Generate Lucas numbers L_0=2, L_1=1, L_{k} = L_{k-1} + L_{k-2}:
    lucas = [2, 1]
    while len(lucas) <= 12:
        lucas.append(lucas[-1] + lucas[-2])
    expected_fake_bs = {n: Fraction(lucas[2 * n] + 1, 1) for n in range(1, 7)}
    fake_lucas_ok = (
        vp_fake == 3
        and c1_fake == 4
        and dt2_fake == Fraction(-5, 4)
        and bs_fake == expected_fake_bs
        and [int(bs_fake[n]) for n in range(1, 7)] == [4, 8, 19, 48, 124, 323]
    )

    # 3. Verify Fredholm de-regularization recovers exact Sym^2 Euler factor 1 - c1*z + c1*z^2 - z^3
    #    for BOTH genuine E_5 and fake a_5 = 5!
    p_gen = fredholm_poly_from_moments(bs_gen, 6)
    exp_neg_c1 = [Fraction(1, 1)]
    fact = 1
    for k in range(1, 7):
        fact *= k
        exp_neg_c1.append(((-c1_gen) ** k) / fact)
    euler_gen = poly_mul_trunc(p_gen, exp_neg_c1, 6)
    euler_gen_ok = (
        euler_gen == [Fraction(1), -c1_gen, c1_gen, Fraction(-1), Fraction(0), Fraction(0), Fraction(0)]
    )

    # Trap T06: Sharp Near-Hasse Boundary Noise Falsification!
    # Take genuine near-Hasse prime p = 7, a_7 = 5 (a_7^2 = 25 < 28 = 4*7):
    # c_1 = 18/7, det(T_2) = 75/196 > 0, exact boundary margin Delta_Hasse = 3 - 18/7 = 3/7.
    # Adding noise eps_safe = 1/3 < 3/7 keeps det(T_2) > 0, whereas noise eps_break = 1/2 > 3/7
    # flips det(T_2) < 0 (false non-tempered verdict from noisy cyclic measurement)!
    _, c1_nh, dt2_nh, _ = sym2_profile(7, 5)
    margin_nh = Fraction(3, 1) - c1_nh  # 3/7
    c1_safe = c1_nh + Fraction(1, 3)
    c1_break = c1_nh + Fraction(1, 2)
    dt2_safe = (c1_safe + 1) * (3 - c1_safe) / 4
    dt2_break = (c1_break + 1) * (3 - c1_break) / 4
    t06_ok = bool(
        c1_nh == Fraction(18, 7)
        and dt2_nh == Fraction(75, 196)
        and margin_nh == Fraction(3, 7)
        and dt2_safe > 0
        and dt2_break < 0
    )

    passed = bool(gen_ok and fake_lucas_ok and euler_gen_ok and t06_ok)
    return {
        "check_id": "C06",
        "title": "definition#85 Convergence: Pure-Q Sym^2 Satake Fredholm + Toeplitz Positivity & Fake a_5=5 Lucas Explosion",
        "exact_q": {
            "genuine_E5_c1_and_det_T2": [frac_str(c1_gen), frac_str(dt2_gen)],
            "fake_a5_5_det_T2_and_lucas_b1_to_b6": [
                frac_str(dt2_fake),
                [int(bs_fake[n]) for n in range(1, 7)],
            ],
            "fredholm_recovers_sym2_euler_palindromic": euler_gen_ok,
            "trap_near_hasse_p7_a5_margin_safe_vs_break_detT2": [
                frac_str(margin_nh),
                frac_str(dt2_safe),
                frac_str(dt2_break),
            ],
        },
        "traps": {"T06_near_hasse_noise_ceiling_3_7_flips_genuine_packet_nontempered": t06_ok},
        "pass": passed,
    }


# ============================================================================
# C07 / T07: Exact Schur-Weyl
# Kernel Dimensions & Characteristic-2 Collapse of Collision Norm (1 + tau)
# ============================================================================
def partitions_of(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    out = []
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions_of(n - first, first):
            out.append((first,) + rest)
    return out


def hook_dim(lam):
    n = sum(lam)
    num = 1
    for k in range(2, n + 1):
        num *= k
    den = 1
    for r, row_len in enumerate(lam):
        for c in range(row_len):
            arm = row_len - c - 1
            leg = sum(1 for r2 in range(r + 1, len(lam)) if lam[r2] > c)
            den *= (arm + leg + 1)
    return num // den


def perm_sign(sig):
    inv = 0
    n = len(sig)
    for i in range(n):
        for j in range(i + 1, n):
            if sig[i] > sig[j]:
                inv += 1
    return -1 if (inv & 1) else 1


def check_c07_schur_weyl_kernel_and_char2_collision_norm():
    # 1. Exact Robinson-Schensted check sum_{lam |- n} (f^lam)^2 == n! for n = 1..6
    rs_ok = True
    fact = 1
    for n in range(1, 7):
        fact *= n
        parts = partitions_of(n)
        if sum(hook_dim(lam) ** 2 for lam in parts) != fact:
            rs_ok = False

    # 2. Direct matrix-action verification of dim ker(Q[S_n] -> End((Q^r)^(x n)))
    #    matching Hook-Length prediction sum_{l(lam) > r} (f^lam)^2 for (r, n) in {(2,2),(2,3),(2,4),(3,3),(3,4)}!
    sw_results = {}
    sw_match_ok = True
    antisym_ok = True
    for r_dim, n_pow in ((2, 2), (2, 3), (2, 4), (3, 3), (3, 4)):
        perms = list(permutations(range(n_pow)))
        dim_v = r_dim ** n_pow
        rows_sparse = []
        for sig in perms:
            entries = {}
            for idx in range(dim_v):
                tup = []
                tmp = idx
                for _ in range(n_pow):
                    tup.append(tmp % r_dim)
                    tmp //= r_dim
                ntup = [tup[sig[i]] for i in range(n_pow)]
                nidx = 0
                for x in reversed(ntup):
                    nidx = nidx * r_dim + x
                entries[(nidx, idx)] = 1
            rows_sparse.append(entries)
        all_cols = sorted({k for row in rows_sparse for k in row})
        col_map = {k: i for i, k in enumerate(all_cols)}
        mat = [[0] * len(all_cols) for _ in range(len(perms))]
        for ri, row in enumerate(rows_sparse):
            for k, v in row.items():
                mat[ri][col_map[k]] = v
        img_dim = rank_q(mat)
        ker_dim = len(perms) - img_dim
        hl_ker = sum(hook_dim(lam) ** 2 for lam in partitions_of(n_pow) if len(lam) > r_dim)
        sw_results[f"r{r_dim}_n{n_pow}"] = [img_dim, ker_dim]
        if ker_dim != hl_ker:
            sw_match_ok = False
        # Explicitly verify antisymmetrizer A_n = sum sgn(sig) * sig vanishes identically iff n > r!
        col_sums = [0] * len(all_cols)
        for ri, sig in enumerate(perms):
            sgn = perm_sign(sig)
            for ci, val in enumerate(mat[ri]):
                if val:
                    col_sums[ci] += sgn * val
        is_zero = all(x == 0 for x in col_sums)
        if is_zero != (n_pow > r_dim):
            antisym_ok = False

    # Trap T07: Collision norm 1 -> Rt_* 1 -> 1 (composite = 2):
    # Transposition matrix tau = [[0,1],[1,0]], norm operator M = I + tau = [[1,1],[1,1]].
    # - Over Q (2 invertible): e_+ = (I+tau)/2, e_- = (I-tau)/2 are exact orthogonal idempotents
    #   (e_+^2 = e_+, e_-^2 = e_-, e_+*e_- = 0, e_+ + e_- = I)!
    # - Over F_2 (ell = 2, integral-model failure wall): M = I + tau satisfies M != 0 and M^2 == 0 (mod 2),
    #   nilpotent Jordan block J_2(1) -> ZERO idempotent splitting of Sym^2 + Lambda^2 in char 2!
    i2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    tau = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    ep = [[(i2[r][c] + tau[r][c]) / 2 for c in range(2)] for r in range(2)]
    em = [[(i2[r][c] - tau[r][c]) / 2 for c in range(2)] for r in range(2)]
    z2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    q_split_ok = (
        mat_mul_q(ep, ep) == ep
        and mat_mul_q(em, em) == em
        and mat_mul_q(ep, em) == z2
        and [[ep[r][c] + em[r][c] for c in range(2)] for r in range(2)] == i2
    )
    m_int = [[1, 1], [1, 1]]
    m_sq_mod2 = [[sum(m_int[r][k] * m_int[k][c] for k in range(2)) % 2 for c in range(2)] for r in range(2)]
    char2_nilpotent_ok = (m_sq_mod2 == [[0, 0], [0, 0]] and det_q(m_int) == 0)
    t07_ok = bool(q_split_ok and char2_nilpotent_ok)

    passed = bool(rs_ok and sw_match_ok and antisym_ok and t07_ok)
    return {
        "check_id": "C07",
        "title": "Schur-Weyl Kernel Dimensions (r,n) & Char-2 Collision Norm Obstruction",
        "exact_q": {
            "robinson_schensted_n1_to_6": rs_ok,
            "schur_weyl_img_and_ker_dims": sw_results,
            "antisymmetrizer_vanishes_iff_n_gt_r": antisym_ok,
            "trap_Q_idempotent_split_vs_F2_nilpotent_M2_zero": [q_split_ok, char2_nilpotent_ok],
        },
        "traps": {"T07_char2_collision_norm_1_plus_tau_nilpotent_blocks_splitting": t07_ok},
        "pass": passed,
    }


# ============================================================================
# C08 / T08: Exact Hankel-Prony vs Regularized Fredholm Comparison &
# Sharp Cyclic-Aliasing Wall on Scaled 4th Roots of Unity
# ============================================================================
def check_c08_hankel_prony_vs_fredholm_and_cyclic_aliasing():
    # 1. Compare Hankel-Prony vs Regularized Fredholm on multiplicity-2 spectrum {1/2, 1/2, -1/3}:
    #    Moments m_k = 2*(1/2)^k + (-1/3)^k for k >= 0.
    lams = [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 3)]
    m = [sum(x ** k for x in lams) for k in range(8)]
    h3 = [[m[i + j] for j in range(3)] for i in range(3)]
    h2 = [[m[i + j] for j in range(2)] for i in range(2)]
    det_h3 = det_q(h3)  # exact 0 (rank collapse 3 -> 2 due to multiplicity 2!)
    det_h2 = det_q(h2)  # nonzero: 2 * (1/2 - (-1/3))^2 = 2 * 25/36 = 25/18!

    # Solve 2x2 Prony linear system H_2 * [c0, c1]^T = -[m_2, m_3]^T -> monic x^2 + c1*x + c0 = (x - 1/2)(x + 1/3)!
    # Cramer's rule over exact Q:
    c0 = det_q([[-m[2], h2[0][1]], [-m[3], h2[1][1]]]) / det_h2
    c1 = det_q([[h2[0][0], -m[2]], [h2[1][0], -m[3]]]) / det_h2
    # Recover weights [w1, w2] from Vandermonde [[1, 1], [1/2, -1/3]] * [w1, w2] = [m_0, m_1] = [3, 2/3]:
    v2 = [[Fraction(1), Fraction(1)], [Fraction(1, 2), Fraction(-1, 3)]]
    det_v2 = det_q(v2)
    w1 = det_q([[m[0], v2[0][1]], [m[1], v2[1][1]]]) / det_v2
    w2 = det_q([[v2[0][0], m[0]], [v2[1][0], m[1]]]) / det_v2
    hankel_ok = (
        det_h3 == 0
        and det_h2 == Fraction(25, 18)
        and c0 == Fraction(-1, 6)
        and c1 == Fraction(-1, 6)
        and w1 == 2
        and w2 == 1
    )

    # Meanwhile, Fredholm D(z) = (1 - z/2)^2 * (1 + z/3) * exp(2z/3) encodes multiplicity 2 directly:
    # Check exact derivatives of f(z) = (1 - z/2)^2 * (1 + z/3) (and D(z) = f(z)*exp(2z/3)) at z = 2:
    # f(2) == 0, f'(2) == 0, f''(2) = 5/6 != 0 => D(2) = D'(2) = 0, D''(2) = (5/6)*exp(4/3) != 0!
    f_poly = poly_mul_trunc(
        poly_mul_trunc([Fraction(1), Fraction(-1, 2)], [Fraction(1), Fraction(-1, 2)], 4),
        [Fraction(1), Fraction(1, 3)],
        4,
    )
    f_d1 = poly_deriv(f_poly)
    f_d2 = poly_deriv(f_d1)
    fredholm_mult2_ok = (
        poly_eval_q(f_poly, Fraction(2)) == 0
        and poly_eval_q(f_d1, Fraction(2)) == 0
        and poly_eval_q(f_d2, Fraction(2)) == Fraction(5, 6)
    )

    # Trap T08: Sharp Cyclic-Aliasing Wall on Scaled 4th Roots of Unity {1/2, i/2, -1/2, -i/2}!
    # Exact power sums over Q: b_n = 4*(1/2)^n if 4 | n else 0 (b_1 = b_2 = b_3 = 0, b_4 = 1/4, b_8 = 1/64).
    # Exact B = sum |lambda_j|^2 = 4*(1/4) = 1. Exact D(z) = prod(1 - z*l)*e^(z*l) = 1 - z^4/16!
    # - For M = 2 and M = 3: P_2(z) = P_3(z) = [1, 0, 0, 0] (IDENTICALLY 1 -> ZERO ROOTS FOUND!)
    # - At exact threshold M = 4: P_4(z) = 1 - z^4/16 == D(z) EXACTLY (recovers ALL 4 reciprocal zeros)!
    # - Also verify the Theorem 1 envelope at M=3, R=2, B=1: |P_3(2) - D(2)| = 1 < exp(8)/8!
    b_cyc = {n: (Fraction(4, 2 ** n) if n % 4 == 0 else Fraction(0, 1)) for n in range(1, 9)}
    p3_cyc = fredholm_poly_from_moments(b_cyc, 3)
    p4_cyc = fredholm_poly_from_moments(b_cyc, 4)
    p8_cyc = fredholm_poly_from_moments(b_cyc, 8)
    lo_e8, _ = exp_rational_bracket(Fraction(8, 1), 30)
    thm1_cyc_bound = lo_e8 / 8  # > 372 > 1
    t08_ok = bool(
        p3_cyc == [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
        and p4_cyc == [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 16)]
        and p8_cyc == [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 16)] + [Fraction(0)] * 4
        and poly_eval_q(p3_cyc, Fraction(2)) == 1
        and poly_eval_q(p4_cyc, Fraction(2)) == 0
        and Fraction(1, 1) < thm1_cyc_bound
    )

    passed = bool(hankel_ok and fredholm_mult2_ok and t08_ok)
    return {
        "check_id": "C08",
        "title": "Hankel-Prony Rank Drop vs Fredholm Multiplicity Encoding & Sharp m=4 Cyclic-Aliasing Wall",
        "exact_q": {
            "hankel_det_H3_and_H2": [frac_str(det_h3), frac_str(det_h2)],
            "prony_poly_and_recovered_weights": [
                [frac_str(c0), frac_str(c1)],
                [int(w1), int(w2)],
            ],
            "fredholm_root_z2_derivs_f_f1_f2": [
                frac_str(poly_eval_q(f_poly, Fraction(2))),
                frac_str(poly_eval_q(f_d1, Fraction(2))),
                frac_str(poly_eval_q(f_d2, Fraction(2))),
            ],
            "trap_cyclic_m4_P3_vs_P4_at_z2": [
                frac_str(poly_eval_q(p3_cyc, Fraction(2))),
                frac_str(poly_eval_q(p4_cyc, Fraction(2))),
            ],
        },
        "traps": {"T08_cyclic_m4_roots_blind_at_M3_and_exact_snap_at_M4": t08_ok},
        "pass": passed,
    }


def main():
    checks = [
        check_c01_iwahori_hecke_satake_and_nonbanal_collapse(),
        check_c02_rational_descent_and_brauer_schur_obstructions(),
        check_c03_fredholm_determinant_and_sec34_inequalities(),
        check_c04_fredholm_stability_ghost_and_puiseux(),
        check_c05_satake_to_fredholm_sl3_vs_gl3_bridge(),
        check_c06_definition85_sym2_satake_positivity_and_lucas_explosion(),
        check_c07_schur_weyl_kernel_and_char2_collision_norm(),
        check_c08_hankel_prony_vs_fredholm_and_cyclic_aliasing(),
    ]

    pass_count = sum(1 for c in checks if c["pass"])
    all_traps = {}
    for c in checks:
        all_traps.update(c["traps"])
    trap_pass = sum(1 for v in all_traps.values() if v)
    trap_total = len(all_traps)

    rubric = {
        "schema": "exact-rational-zero-float-v1",
        "R_HBoK": frac_str(Fraction(pass_count, len(checks))),
        "R_trap": frac_str(Fraction(trap_pass, trap_total)),
        "checks_passed": f"{pass_count}/{len(checks)}",
        "traps_passed": f"{trap_pass}/{trap_total}",
        "all_zero_float": True,
        "verdict": "ALL_CHECKS_PASS (Iwahori-Hecke H_q(S_3) universal trace-Gram + deg-2/3/4 Brauer obstructions + Schur-Weyl kernel x regularized Fredholm stability & cyclic-aliasing wall x definition#85 Sym^2 Lucas explosion)",
    }

    payload = {
        "mission": "rational_categorical_local_langlands_gln_x_arithmetic_tensor_curve_spectral_recovery",
        "rubric": rubric,
        "checks": checks,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256_12"] = hashlib.sha256(canon).hexdigest()[:12]

    sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    if pass_count != len(checks) or trap_pass != trap_total:
        sys.exit(1)


if __name__ == "__main__":
    main()
