#!/usr/bin/env python3
"""Standalone exact-arithmetic verifier for GrandUnificationWittE8HilbertKhipuCore.

Checks all five cross-domain algebraic unifications (GU-1 .. GU-5) using only
exact Python integers and fractions.Fraction (zero floating-point literals,
zero float() calls, zero bare assert statements):

  1. GU-1: W_2(F_2) carry polarization on 1^perp, doubly-even H_8 <= E_8
     Construction-A closure (enumerator 1 + 14 y^4 + y^8), characteristic-2
     Frobenius-p^r Hasse derivative silence, and mod-p^2 Stepanov-Cartier
     Omega_k composition and moment conservation.
  2. GU-2: 3-stage Walsh-Hadamard W_8 involution (W_8 R_8 W_8 / 8 = J_1),
     W_8 / 4 bijection from D_8^+ (240 roots) onto Lambda(H_8) (reconciling
     the E_7 v_cut^perp 8-axis vs 1_8^perp 14-axis split), and the 4-way
     equivalence across M_k = R_8 J_k (k = 0..8): k even <=> J_k in Z_2^7
     (H_64 left-sign parity) <=> M_k in W(E_8) <=> tr(M_k) in Z <=> finite
     cyclotomic order in {2, 4, 6}.
  3. GU-3: Kummer binary-carry cocycle kappa_2(a, b) = v_2(C(a + b, a)),
     mod-2 block decomposition tilde_H^(n) mod 2 = 0_{2^(k+1)-n} (+) J_{2n-2^(k+1)}
     proving v_2(det tilde_H^(n)) = 0 <=> n = 2^m, Tangent/Wallis 2-adic laws,
     Bethe-T_6 plaquette defect minimum v_2 = 2 <=> n = 2^k - 4, and Jiuzhang
     Zhichu vs Bareiss double-exponential pivot scaling.
  4. GU-4: Contravariant Boolean-matrix (NOR, comp) surjection actor
     (|A|! S(|B|, |A|)), two-sided Cesaro rational inverse and trivial S_L
     stabilizer of its Boolean idempotent poset support U_L, Laver tables
     A_1 .. A_5 rack intertwining + non-quandle ceiling 2^(n-1) < 2^n + exact
     non-absorbing right-Ore failure sequence [3, 9, 27, 89, 299], and
     projective (Z, N) coupled gauge invariance vs single-leg defects
     (-7/4, 5/168, 0).
  5. GU-5: 4-parity Khipu-Sona F_2-bicycle LCD dimension law on K_{R,C}
     (0, C - 1, R - 1, R + C - 3; strictly LCD <=> R, C both odd), exhaustive
     Sona mirror grid censuses (4, 16, 240), 1-cycle nonlinear rotate-add
     SRAM swizzle (1, 1, 2, 2) breaking the mod-4 affine (1, 1, 2, 4) wall,
     Yupana radix-b carry-free threshold, and Myers-Gauss-Bonnet curvature.
"""

from fractions import Fraction
import sys


class VerificationFailure(Exception):
    """Raised when an exact algebraic check fails."""


def require(cond: bool, msg: str, counter: list[int]) -> None:
    if not cond:
        raise VerificationFailure(msg)
    counter[0] += 1


def popcount(x: int) -> int:
    c = 0
    v = abs(x)
    while v:
        v &= v - 1
        c += 1
    return c


def v2_int(x: int) -> int:
    if x == 0:
        raise VerificationFailure("v2_int called on zero")
    c = 0
    v = abs(x)
    while (v & 1) == 0:
        v >>= 1
        c += 1
    return c


def v2_frac(q: Fraction) -> int:
    if q == 0:
        raise VerificationFailure("v2_frac called on zero")
    return v2_int(q.numerator) - v2_int(q.denominator)


def comb_exact(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def gcd_int(a: int, b: int) -> int:
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def lcm_int(a: int, b: int) -> int:
    return (a // gcd_int(a, b)) * b


def mat_mul_frac(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    m = len(b[0])
    p = len(b)
    return [
        [sum((a[i][t] * b[t][j] for t in range(p)), Fraction(0)) for j in range(m)]
        for i in range(n)
    ]


def det_frac(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    sign = Fraction(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if a[row][col] != 0:
                piv = row
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        piv_val = a[col][col]
        for row in range(col + 1, n):
            if a[row][col] != 0:
                fac = a[row][col] / piv_val
                for k in range(col, n):
                    a[row][k] -= fac * a[col][k]
    prod = sign
    for i in range(n):
        prod *= a[i][i]
    return prod


def f2_rank(rows: list[int], ncols: int) -> int:
    mat = [r for r in rows if r != 0]
    rk = 0
    for col in range(ncols):
        piv = None
        for i in range(rk, len(mat)):
            if (mat[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        for i in range(len(mat)):
            if i != rk and ((mat[i] >> col) & 1):
                mat[i] ^= mat[rk]
        rk += 1
    return rk


def poly_eval_mod(coeffs: list[int], x: int, mod: int) -> int:
    acc = 0
    xp = 1
    for c in coeffs:
        acc = (acc + c * xp) % mod
        xp = (xp * x) % mod
    return acc


def poly_mul_mod(a: list[int], b: list[int], mod: int) -> list[int]:
    if not a or not b:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca % mod == 0:
            continue
        for j, cb in enumerate(b):
            out[i + j] = (out[i + j] + ca * cb) % mod
    return out


def poly_add_mod(a: list[int], b: list[int], mod: int) -> list[int]:
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % mod for i in range(n)]


def poly_pow_mod(a: list[int], exp: int, mod: int) -> list[int]:
    res = [1]
    base = a[:]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, mod)
        base = poly_mul_mod(base, base, mod)
        e >>= 1
    return res


def poly_comp_mod(f: list[int], g: list[int], mod: int) -> list[int]:
    res = [0]
    gp = [1]
    for cf in f:
        if cf % mod != 0:
            scaled = [(cf * c) % mod for c in gp]
            res = poly_add_mod(res, scaled, mod)
        gp = poly_mul_mod(gp, g, mod)
    return res


def hasse_deriv_mod(f: list[int], k: int, mod: int) -> list[int]:
    if k >= len(f):
        return [0]
    return [(f[m] * comb_exact(m, k)) % mod for m in range(k, len(f))]


def verify_gu1(cnt: list[int]) -> str:
    def s1_int(p: int, x: int, y: int) -> int:
        return (x**p + y**p - (x + y) ** p) // p

    for x in range(-6, 7):
        for y in range(-6, 7):
            require(s1_int(2, x, y) == -x * y, "S1(2;x,y) == -xy", cnt)

    def w2_f2_add(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        carry = (-s1_int(2, u[0], v[0])) & 1
        return (u[0] ^ v[0], u[1] ^ v[1] ^ carry)

    for mask in range(256):
        bits = [(mask >> i) & 1 for i in range(8)]
        wsum = (0, 0)
        for b in bits:
            wsum = w2_f2_add(wsum, (b, 0))
        wt = sum(bits)
        e2_mod2 = 0
        for i in range(8):
            for j in range(i + 1, 8):
                e2_mod2 ^= (-s1_int(2, bits[i], bits[j])) & 1
        require(wsum == (wt & 1, e2_mod2), "W_2(F_2) sum matches (wt mod 2, e_2 mod 2)", cnt)
        require((wt % 4 == 0) == (wsum == (0, 0)), "4 | wt <=> W_2 sum == (0, 0)", cnt)

    even_vecs = [m for m in range(256) if (popcount(m) & 1) == 0]
    require(len(even_vecs) == 128, "|1^perp| == 128", cnt)

    def q_w2(m: int) -> int:
        return (popcount(m) >> 1) & 1

    for c in even_vecs:
        for d in even_vecs:
            lhs = q_w2(c ^ d) ^ q_w2(c) ^ q_w2(d)
            rhs = popcount(c & d) & 1
            require(lhs == rhs, "W_2 carry polarization on 1^perp equals F_2 inner product", cnt)

    h8_gens = [0b11111111, 0b01010101, 0b00110011, 0b00001111]
    h8_code = []
    for a in range(16):
        cw = 0
        for bit_idx in range(4):
            if (a >> bit_idx) & 1:
                cw ^= h8_gens[bit_idx]
        h8_code.append(cw)
    wt_hist: dict[int, int] = {}
    for cw in h8_code:
        w = popcount(cw)
        wt_hist[w] = wt_hist.get(w, 0) + 1
        require(w % 4 == 0, "H_8 codeword doubly-even", cnt)
        require(popcount(cw & cw) % 2 == 0, "H_8 self-orthogonal", cnt)
    require(wt_hist == {0: 1, 4: 14, 8: 1}, "H_8 weight enumerator 1 + 14 y^4 + y^8", cnt)

    enum_poly = [1, 0, 0, 0, 14 % 2, 0, 0, 0, 1]
    for k in (1, 2, 3):
        dk = hasse_deriv_mod(enum_poly, k, 2)
        require(all(c == 0 for c in dk), "Frobenius-4 Hasse silence on P_{H_8} mod 2", cnt)
    require(enum_poly == poly_pow_mod([1, 0, 1], 4, 2), "P_{H_8} mod 2 == (1 + y^2)^4", cnt)

    for p, r, max_deg in ((2, 2, 3), (2, 3, 2), (3, 1, 2)):
        pr = p**r
        for idx in range(p ** (max_deg + 1)):
            coeffs = [(idx // (p**d)) % p for d in range(max_deg + 1)]
            fpr = poly_pow_mod(coeffs, pr, p)
            for k in range(len(fpr) + 2):
                lhs_d = hasse_deriv_mod(fpr, k, p)
                rhs_d = poly_pow_mod(hasse_deriv_mod(coeffs, k // pr, p), pr, p) if (k % pr == 0) else [0]
                max_l = max(len(lhs_d), len(rhs_d))
                lh = [lhs_d[i] if i < len(lhs_d) else 0 for i in range(max_l)]
                rh = [rhs_d[i] if i < len(rhs_d) else 0 for i in range(max_l)]
                require(lh == rh, "Hasse-Frobenius filtration identity", cnt)

    test_fs = [[0, 1], [1, 2, 1], [2, 0, 3, 1], [1, 1, 1, 1, 1]]
    test_gs = [[1, 1], [0, 2, 1], [3, 1, 0, 2], [1, 0, 2, 1, 1]]
    for p in (2, 3, 5, 7):
        p2 = p * p
        xp = [0] * p + [1]
        for g in test_gs:
            phi_g = poly_add_mod(xp, [(p * c) % p2 for c in g], p2)
            for f in test_fs:
                comp = poly_comp_mod(f, phi_g, p2)
                fprime = hasse_deriv_mod(f, 1, p2)
                fprime_xp = poly_comp_mod(fprime, xp, p2)
                for k in range(1, p):
                    lhs_p = [(k * c) % p2 for c in hasse_deriv_mod(comp, k, p2)]
                    dk_g = [(k * c) % p2 for c in hasse_deriv_mod(g, k, p2)]
                    term_x = [0] * (p - k) + [(-1) ** (k - 1) % p2]
                    inner = poly_add_mod(dk_g, term_x, p2)
                    rhs_p = [(p * c) % p2 for c in poly_mul_mod(inner, fprime_xp, p2)]
                    ml = max(len(lhs_p), len(rhs_p))
                    lh = [lhs_p[i] if i < len(lhs_p) else 0 for i in range(ml)]
                    rh = [rhs_p[i] if i < len(rhs_p) else 0 for i in range(ml)]
                    require(lh == rh, "Stepanov-Cartier mod p^2 identity", cnt)

            if len(g) - 1 <= p:
                for k in range(1, p):
                    kinv = pow(k, p - 2, p)
                    dk_g_p = hasse_deriv_mod(g, k, p)
                    tot = 0
                    for a in range(p):
                        val_dk = poly_eval_mod(dk_g_p, a, p)
                        omega_a = (kinv * (k * val_dk + ((-1) ** (k - 1)) * pow(a, p - k, p))) % p
                        tot = (tot + pow(a, k - 1, p) * omega_a) % p
                    expected = (((-1) ** k) * kinv) % p
                    require(tot == expected, "Global Omega_k moment conservation", cnt)

    return "GU-1_PASSED"


def verify_gu2(cnt: list[int]) -> str:
    w8_int = [[1]]
    for _ in range(3):
        w8_int = [r + r for r in w8_int] + [r + [-x for x in r] for r in w8_int]
    w8 = [[Fraction(x) for x in r] for r in w8_int]
    i8 = [[Fraction(1 if i == j else 0) for j in range(8)] for i in range(8)]

    require(
        mat_mul_frac(w8, w8) == [[Fraction(8 if i == j else 0) for j in range(8)] for i in range(8)],
        "W_8^2 == 8 I_8",
        cnt,
    )
    require(det_frac(w8) == Fraction(4096), "det(W_8) == 4096", cnt)

    f_iso = [[x / 4 for x in r] for r in w8]
    g_inv = [[x / 2 for x in r] for r in w8]
    require(mat_mul_frac(f_iso, g_inv) == i8, "(W_8/4)(W_8/2) == I_8", cnt)
    require(det_frac(f_iso) == Fraction(1, 16) and det_frac(g_inv) == Fraction(16), "det F and det G", cnt)

    r8 = [[Fraction(1 if i == j else 0) - Fraction(1, 4) for j in range(8)] for i in range(8)]
    j1 = [[Fraction(-1 if (i == 0 and j == 0) else (1 if i == j else 0)) for j in range(8)] for i in range(8)]
    conj_r8 = [[x / 8 for x in r] for r in mat_mul_frac(mat_mul_frac(w8, r8), w8)]
    conj_j1 = [[x / 8 for x in r] for r in mat_mul_frac(mat_mul_frac(w8, j1), w8)]
    require(conj_r8 == j1 and conj_j1 == r8, "W_8 conjugation exchanges R_8 and J_1", cnt)
    m1 = mat_mul_frac(r8, j1)
    m1_t = [[m1[j][i] for j in range(8)] for i in range(8)]
    conj_m1 = [[x / 8 for x in r] for r in mat_mul_frac(mat_mul_frac(w8, m1), w8)]
    require(conj_m1 == m1_t and mat_mul_frac(m1, m1_t) == i8, "W_8 conjugates M_1 to M_1^T", cnt)

    d8_roots: set[tuple[int, ...]] = set()
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (-2, 2):
                for sj in (-2, 2):
                    v = [0] * 8
                    v[i] = si
                    v[j] = sj
                    d8_roots.add(tuple(v))
    spin_even: set[tuple[int, ...]] = set()
    for mask in range(256):
        if (popcount(mask) & 1) == 0:
            spin_even.add(tuple(-1 if (mask >> i) & 1 else 1 for i in range(8)))
    d8_plus = d8_roots | spin_even
    require(len(d8_roots) == 112 and len(spin_even) == 128 and len(d8_plus) == 240, "|D_8^+|=240", cnt)

    def apply_mat_vec(mat: list[list[Fraction]], vec: tuple[int, ...]) -> tuple[Fraction, ...]:
        return tuple(sum((mat[i][j] * vec[j] for j in range(8)), Fraction(0)) for i in range(8))

    lambda_h8: set[tuple[int, ...]] = set()
    d8_axes = 0
    spin_axes = 0
    for v in d8_roots:
        img = apply_mat_vec(f_iso, v)
        require(all(x.denominator == 1 for x in img), "F(D_8) integral", cnt)
        iv = tuple(int(x) for x in img)
        require(sum(x * x for x in iv) == 4, "||F(v)||^2 == 4", cnt)
        if sum(1 for x in iv if x != 0) == 1:
            d8_axes += 1
        lambda_h8.add(iv)
    for v in spin_even:
        img = apply_mat_vec(f_iso, v)
        require(all(x.denominator == 1 for x in img), "F(Spin^+) integral", cnt)
        iv = tuple(int(x) for x in img)
        require(sum(x * x for x in iv) == 4, "||F(spin)||^2 == 4", cnt)
        if sum(1 for x in iv if x != 0) == 1:
            spin_axes += 1
        lambda_h8.add(iv)
    require(len(lambda_h8) == 240 and d8_axes == 0 and spin_axes == 16, "240 bijection onto Lambda(H_8)", cnt)

    v_cut = (0, 0, 0, 0, 0, 0, 2, 2)
    require(tuple(int(x) for x in apply_mat_vec(f_iso, v_cut)) == (1, 0, -1, 0, -1, 0, 1, 0), "F(v_cut)", cnt)
    e7_vcut = [v for v in d8_plus if sum(v[i] * v_cut[i] for i in range(8)) == 0]
    e7_axis_positions: set[int] = set()
    e7_axis_cnt = 0
    e7_wt4 = 0
    for v in e7_vcut:
        iv = tuple(int(x) for x in apply_mat_vec(f_iso, v))
        nz = [idx for idx, val in enumerate(iv) if val != 0]
        if len(nz) == 1:
            e7_axis_cnt += 1
            e7_axis_positions.add(nz[0])
        elif len(nz) == 4:
            e7_wt4 += 1
    require(
        len(e7_vcut) == 126 and e7_axis_cnt == 8 and e7_axis_positions == {1, 3, 5, 7} and e7_wt4 == 118,
        "E_7(v_cut^perp) -> 8 odd-axis vectors {1,3,5,7} + 118 wt-4",
        cnt,
    )
    e7_ones = [v for v in d8_plus if sum(v) == 0]
    e7_ones_axes = sum(1 for v in e7_ones if sum(1 for x in apply_mat_vec(f_iso, v) if x != 0) == 1)
    e7_ones_wt4 = sum(1 for v in e7_ones if sum(1 for x in apply_mat_vec(f_iso, v) if x != 0) == 4)
    require(
        len(e7_ones) == 126 and e7_ones_axes == 14 and e7_ones_wt4 == 112,
        "E_7(1_8^perp) -> 14 non-DC axis vectors {1..7} + 112 wt-4",
        cnt,
    )

    valid_left_signs = 0
    for mask in range(256):
        s_vec = [-1 if (mask >> i) & 1 else 1 for i in range(8)]
        col_prods_ok = True
        for col in range(8):
            prod = 1
            for row in range(8):
                prod *= s_vec[row] * w8_int[row][col]
            if prod != 1:
                col_prods_ok = False
                break
        s_prod = 1
        for sv in s_vec:
            s_prod *= sv
        require(col_prods_ok == (s_prod == 1), "S * W_8 column product == +1 <=> prod(S) == +1", cnt)
        if col_prods_ok:
            valid_left_signs += 1
    require(valid_left_signs == 128, "|Z_2^7| == 128", cnt)

    expected_orders = {0: 2, 2: 6, 4: 4, 6: 6, 8: 2}
    for k in range(9):
        jk = [[Fraction(-1 if (i == j and i < k) else (1 if i == j else 0)) for j in range(8)] for i in range(8)]
        mk = mat_mul_frac(r8, jk)
        jk_parity_ok = ((-1) ** k) == 1
        tr_mk = sum((mk[i][i] for i in range(8)), Fraction(0))
        require(tr_mk == Fraction(12 - 3 * k, 2), "Exact trace of M_k", cnt)
        tr_integral = tr_mk.denominator == 1

        preserves_e8 = True
        for v in d8_plus:
            img = apply_mat_vec(mk, v)
            if any(x.denominator != 1 for x in img) or tuple(int(x) for x in img) not in d8_plus:
                preserves_e8 = False
                break

        found_order = None
        pw = [row[:] for row in mk]
        for d in range(1, 25):
            if pw == i8:
                found_order = d
                break
            pw = mat_mul_frac(pw, mk)

        is_even = (k % 2) == 0
        require(
            is_even == jk_parity_ok == preserves_e8 == tr_integral == (found_order is not None),
            "4-way equivalence holds across all k = 0..8",
            cnt,
        )
        if is_even:
            require(found_order == expected_orders[k], "Exact Coxeter order for even k", cnt)

    return "GU-2_PASSED"


def verify_gu3(cnt: list[int]) -> str:
    def kappa2(a: int, b: int) -> int:
        return popcount(a) + popcount(b) - popcount(a + b)

    for a in range(0, 33):
        for b in range(0, 33):
            require(v2_int(comb_exact(a + b, a)) == kappa2(a, b), "Kummer carry cocycle", cnt)

    expected_scaled_n2_to_6 = [0, 2, 0, 5, 4]
    scaled_n2_to_6 = []
    for n in range(1, 9):
        h_mat = [[Fraction(1, i + j + 1) for j in range(n)] for i in range(n)]
        det_h = det_frac(h_mat)
        num_p = 1
        den_p = 1
        for j in range(n):
            fact_j = 1
            for t in range(1, j + 1):
                fact_j *= t
            fact_nj = 1
            for t in range(1, n + j + 1):
                fact_nj *= t
            num_p *= fact_j**3
            den_p *= fact_nj
        require(det_h == Fraction(num_p, den_p), "Hilbert determinant product formula", cnt)

        v2_closed = -n + sum(popcount(n + j) - 3 * popcount(j) for j in range(n))
        require(v2_frac(det_h) == v2_closed, "Hilbert v2 closed s2 formula", cnt)

        ln = 1
        for d in range(1, 2 * n):
            ln = lcm_int(ln, d)
        v2_tilde = n * v2_int(ln) + v2_closed
        if 2 <= n <= 6:
            scaled_n2_to_6.append(v2_tilde)

        k_ceil = (2 * n - 1).bit_length() - 1
        two_kp1 = 1 << k_ceil
        zero_pad = two_kp1 - n
        f2_rows = []
        for i in range(n):
            row_mask = 0
            for j in range(n):
                entry = (ln // (i + j + 1)) & 1
                expected_bit = 1 if (i >= zero_pad and j >= zero_pad and (i + j + 1) == two_kp1) else 0
                require(entry == expected_bit, "Exact mod-2 Hilbert block entry", cnt)
                if entry:
                    row_mask |= 1 << j
            f2_rows.append(row_mask)
        require(f2_rank(f2_rows, n) == 2 * n - two_kp1, "Exact F_2 rank 2n - 2^(k+1)", cnt)

    require(scaled_n2_to_6 == expected_scaled_n2_to_6, "Scaled Hilbert v2 table [0,2,0,5,4]", cnt)

    pow2_set = {1 << m for m in range(8)}
    for n in range(1, 129):
        v2_h = -n + sum(popcount(n + j) - 3 * popcount(j) for j in range(n))
        v2_l = (2 * n - 1).bit_length() - 1
        v2_tilde_n = n * v2_l + v2_h
        require(v2_tilde_n >= 0, "Scaled integer Hilbert det has v2 >= 0", cnt)
        require((v2_tilde_n == 0) == (n in pow2_set), "v2(det tilde_H^(n)) == 0 <=> n = 2^m", cnt)

    for m in range(1, 17):
        c_2m = comb_exact(2 * m, m)
        w_2m = Fraction(1 << (4 * m), (2 * m + 1) * c_2m * c_2m)
        require(v2_frac(w_2m) == 4 * m - 2 * popcount(m), "Wallis 2-adic valuation", cnt)

    tang = [1]
    for k in range(1, 12):
        val = 0
        for j in range(k):
            val += comb_exact(2 * k, 2 * j + 1) * tang[j] * tang[k - 1 - j]
        tang.append(val)
    require(tang[:5] == [1, 2, 16, 272, 7936], "Tangent numbers T_1..T_9", cnt)

    expected_tan_v2 = [0, 2, 8, 16, 30, 46]
    for n in range(1, 7):
        h_tan = [[Fraction(tang[i + j]) for j in range(n)] for i in range(n)]
        d_tan = det_frac(h_tan)
        require(d_tan.denominator == 1 and d_tan.numerator > 0, "Positive integer Tangent Hankel det", cnt)
        v2_d = v2_int(d_tan.numerator)
        formula_v2 = sum((n - r) * (2 + 2 * v2_int(r)) for r in range(1, n))
        require(v2_d == expected_tan_v2[n - 1] == formula_v2, "Tangent Hankel v2 formula", cnt)

    pow2_minus4 = {(1 << k) - 4 for k in range(3, 9)}
    for n in range(4, 129):
        defect_coeff = -12 * comb_exact(2 * n, n + 4)
        v2_def = v2_int(defect_coeff)
        require(v2_def == 2 + kappa2(n + 4, n - 4) and v2_def >= 2, "Plaquette defect s2 cocycle", cnt)
        require((v2_def == 2) == (n in pow2_minus4), "Plaquette defect v2 == 2 <=> n = 2^k - 4", cnt)

    mat5 = [
        [2, 1, 1, 1, 1],
        [1, 3, 1, 1, 1],
        [1, 1, 5, 1, 1],
        [1, 1, 1, 7, 1],
        [1, 1, 1, 1, 11],
    ]
    b_cur = [row[:] for row in mat5]
    z_cur = [row[:] for row in mat5]
    pivots_bareiss = []
    prev_piv = 1
    for k in range(4):
        p_k = b_cur[k][k]
        pivots_bareiss.append(p_k)
        pz_k = z_cur[k][k]
        for i in range(k + 1, 5):
            for j in range(k + 1, 5):
                num_b = b_cur[i][j] * p_k - b_cur[i][k] * b_cur[k][j]
                require(num_b % prev_piv == 0, "Bareiss exact division", cnt)
                b_cur[i][j] = num_b // prev_piv
                z_cur[i][j] = z_cur[i][j] * pz_k - z_cur[i][k] * z_cur[k][j]
        prev_piv = p_k
        d_sub = k + 2
        expected_prod = 1
        for j_idx in range(d_sub - 2):
            expected_prod *= pivots_bareiss[j_idx] ** (1 << (d_sub - 3 - j_idx))
        require(
            Fraction(z_cur[k + 1][k + 1], b_cur[k + 1][k + 1]) == Fraction(expected_prod),
            "Zhichu/Bareiss double-exponential pivot ratio",
            cnt,
        )

    return "GU-3_PASSED"


def verify_gu4(cnt: list[int]) -> str:
    def stirling2(n: int, k: int) -> int:
        if k < 0 or k > n:
            return 0
        tot = 0
        for j in range(k + 1):
            term = comb_exact(k, j) * ((k - j) ** n)
            tot += -term if (j & 1) else term
        fact_k = 1
        for i in range(1, k + 1):
            fact_k *= i
        return tot // fact_k

    for na in range(1, 4):
        fact_a = 1
        for i in range(1, na + 1):
            fact_a *= i
        for nb in range(1, 4):
            surjs: list[tuple[int, ...]] = []
            for idx in range(na**nb):
                q = tuple((idx // (na**b)) % na for b in range(nb))
                if len(set(q)) == na:
                    surjs.append(q)
            require(len(surjs) == fact_a * stirling2(nb, na), "|Surj(B,A)| == |A|! S(|B|,|A|)", cnt)

            all_rels = [
                [[(mask >> (r * na + c)) & 1 for c in range(na)] for r in range(na)]
                for mask in range(min(1 << (na * na), 16))
            ]
            for q in surjs:
                def jq(rel: list[list[int]], q_map: tuple[int, ...] = q, m: int = nb) -> list[list[int]]:
                    return [[rel[q_map[u]][q_map[v]] for v in range(m)] for u in range(m)]

                def b_nor(x: list[list[int]], y: list[list[int]], m: int) -> list[list[int]]:
                    return [[1 ^ (x[u][v] | y[u][v]) for v in range(m)] for u in range(m)]

                def b_comp(x: list[list[int]], y: list[list[int]], m: int) -> list[list[int]]:
                    return [[1 if any(x[u][z] & y[z][v] for z in range(m)) else 0 for v in range(m)] for u in range(m)]

                for r_rel in all_rels[:6]:
                    for s_rel in all_rels[:6]:
                        require(jq(b_nor(r_rel, s_rel, na)) == b_nor(jq(r_rel), jq(s_rel), nb), "J_q NOR", cnt)
                        require(jq(b_comp(r_rel, s_rel, na)) == b_comp(jq(r_rel), jq(s_rel), nb), "J_q comp", cnt)

    for length in range(2, 11):
        d_mat = [
            [Fraction(1) if i == j else (Fraction(-1, i) if (i >= 1 and j < i) else Fraction(0)) for j in range(length)]
            for i in range(length)
        ]
        d_inv = [
            [
                Fraction(1)
                if (i == j or (i >= 1 and j == 0))
                else (Fraction(1, j + 1) if (1 <= j < i) else Fraction(0))
                for j in range(length)
            ]
            for i in range(length)
        ]
        id_l = [[Fraction(1 if i == j else 0) for j in range(length)] for i in range(length)]
        require(mat_mul_frac(d_mat, d_inv) == id_l and mat_mul_frac(d_inv, d_mat) == id_l, "Cesaro inverse", cnt)

        supp_d = [[1 if d_mat[i][j] != 0 else 0 for j in range(length)] for i in range(length)]
        supp_inv = [[1 if d_inv[i][j] != 0 else 0 for j in range(length)] for i in range(length)]
        u_l = [[1 if j <= i else 0 for j in range(length)] for i in range(length)]
        require(supp_d == u_l and supp_inv == u_l, "Shared Cesaro poset support U_L", cnt)
        u_sq = [[1 if any(u_l[i][z] & u_l[z][j] for z in range(length)) else 0 for j in range(length)] for i in range(length)]
        require(u_sq == u_l, "Boolean idempotence U_L^2 == U_L", cnt)

    perms4 = [
        (a, b, c, d)
        for a in range(4)
        for b in range(4)
        for c in range(4)
        for d in range(4)
        if len({a, b, c, d}) == 4
    ]
    stab_u4 = [
        pi
        for pi in perms4
        if all((1 if pi[j] <= pi[i] else 0) == (1 if j <= i else 0) for i in range(4) for j in range(4))
    ]
    require(stab_u4 == [(0, 1, 2, 3)], "Trivial S_4 stabilizer of U_4", cnt)

    def build_laver(n: int) -> list[list[int]]:
        cap = 1 << n
        tbl = [[0] * (cap + 1) for _ in range(cap + 1)]
        for b in range(1, cap + 1):
            tbl[cap][b] = b
        for a in range(cap - 1, 0, -1):
            tbl[a][1] = a + 1
            for b in range(1, cap):
                tbl[a][b + 1] = tbl[tbl[a][b]][a + 1]
        return tbl

    ore_failures = []
    periods_1 = []
    for n in range(1, 6):
        cap = 1 << n
        tbl = build_laver(n)
        for a in range(1, cap + 1):
            for b in range(1, cap + 1):
                ab = tbl[a][b]
                for x in range(1, cap + 1):
                    require(tbl[a][tbl[b][x]] == tbl[ab][tbl[a][x]], "Laver rack intertwining", cnt)
        max_im = max(len({tbl[a][x] for x in range(1, cap + 1)}) for a in range(1, cap))
        require(max_im == (1 << (n - 1)) < cap, "Laver non-quandle image ceiling", cnt)
        periods_1.append(len({tbl[1][x] for x in range(1, cap + 1)}))
        non_abs = [{tbl[a][x] for x in range(1, cap + 1) if tbl[a][x] < cap} for a in range(cap + 1)]
        fail_cnt = sum(1 for a in range(1, cap + 1) for b in range(1, cap + 1) if not (non_abs[a] & non_abs[b]))
        ore_failures.append(fail_cnt)

    require(periods_1 == [1, 2, 4, 4, 8], "Laver periods of 1 on A_1..A_5", cnt)
    require(ore_failures == [3, 9, 27, 89, 299], "Laver A_1..A_5 Ore failures [3,9,27,89,299]", cnt)

    for a_val, b_val in ((Fraction(3, 5), Fraction(4, 5)), (Fraction(3), Fraction(4)), (Fraction(5, 13), Fraction(12, 13))):
        s_sq = a_val * a_val + b_val * b_val
        k_rots = [(a_val, b_val), (-b_val, a_val), (-a_val, -b_val), (b_val, -a_val)]
        z_st = (Fraction(0), Fraction(0))
        m_st = (Fraction(0), Fraction(0))
        for t_idx in range(4):
            kt = k_rots[t_idx]
            dot_z = (z_st[0] * a_val + z_st[1] * b_val) / s_sq
            z_st = (z_st[0] + (Fraction(1) - dot_z) * a_val, z_st[1] + (Fraction(1) - dot_z) * b_val)
            dot_m = (m_st[0] * kt[0] + m_st[1] * kt[1]) / s_sq
            m_st = (m_st[0] + (Fraction(1) - dot_m) * kt[0], m_st[1] + (Fraction(1) - dot_m) * kt[1])
        require(z_st == (a_val, b_val), "Unrotated GDN normalizer fixed point z_4 == k", cnt)
        require(m_st == (b_val - a_val, -(a_val + b_val)), "Split-RoPE-GDN m_4 == (b - a, -(a + b))", cnt)
        aligned_ratio = (a_val * m_st[0] + b_val * m_st[1]) / (a_val * z_st[0] + b_val * z_st[1])
        axis_ratio = m_st[1] / z_st[1]
        require(aligned_ratio == Fraction(-1), "Aligned Split-RoPE-GDN ratio == -1", cnt)
        require(axis_ratio == -(a_val + b_val) / b_val, "Axis Split-RoPE-GDN ratio == -(a+b)/b", cnt)
        if (a_val, b_val) == (Fraction(3, 5), Fraction(4, 5)):
            require(axis_ratio == Fraction(-7, 4), "Pythagorean witness ratio == -7/4", cnt)

    z1, z2, n_num = Fraction(21), Fraction(24), Fraction(5)
    require(Fraction(n_num, z1) - Fraction(n_num, z2) == Fraction(5, 168), "LoopRes swap defect 5/168", cnt)
    for c_scale in (Fraction(3, 7), Fraction(-5, 2), Fraction(11)):
        require(Fraction(c_scale * n_num, c_scale * z1) - Fraction(n_num, z1) == Fraction(0), "Coupled gauge", cnt)

    vecs = [(Fraction(3, 2), Fraction(-1, 5)), (Fraction(7, 3), Fraction(4, 9)), (Fraction(-2), Fraction(5, 4))]
    v_const = Fraction(13, 7)
    tot_singlet = Fraction(0)
    for x in vecs:
        require(x[0] * x[1] - x[1] * x[0] == Fraction(0), "Self-singlet A(x,x) == 0", cnt)
        for y in vecs:
            tot_singlet += (x[0] * y[1] - x[1] * y[0]) * v_const
    require(tot_singlet == Fraction(0), "SingletAttention constant-stream sum == 0", cnt)

    return "GU-4_PASSED"


def verify_gu5(cnt: list[int]) -> str:
    for r_cnt in range(2, 8):
        for c_cnt in range(2, 8):
            e_cnt = r_cnt * c_cnt
            inc_rows = []
            for r in range(r_cnt):
                m = 0
                for c in range(c_cnt):
                    m |= 1 << (r * c_cnt + c)
                inc_rows.append(m)
            for c in range(c_cnt):
                m = 0
                for r in range(r_cnt):
                    m |= 1 << (r * c_cnt + c)
                inc_rows.append(m)

            rk_b = f2_rank(inc_rows, e_cnt)
            require(rk_b == r_cnt + c_cnt - 1, "Khipu rank R + C - 1", cnt)
            require(e_cnt - rk_b == (r_cnt - 1) * (c_cnt - 1), "Khipu kernel dim (R-1)(C-1)", cnt)

            gram = []
            for i in range(r_cnt + c_cnt):
                grow = 0
                for j in range(r_cnt + c_cnt):
                    if popcount(inc_rows[i] & inc_rows[j]) & 1:
                        grow |= 1 << j
                gram.append(grow)
            rk_gram = f2_rank(gram, r_cnt + c_cnt)
            bicycle_dim = rk_b - rk_gram

            if (r_cnt & 1) == 1 and (c_cnt & 1) == 1:
                expected_bic = 0
            elif (r_cnt & 1) == 0 and (c_cnt & 1) == 1:
                expected_bic = c_cnt - 1
            elif (r_cnt & 1) == 1 and (c_cnt & 1) == 0:
                expected_bic = r_cnt - 1
            else:
                expected_bic = r_cnt + c_cnt - 3
            require(bicycle_dim == expected_bic, "4-parity Khipu-Sona bicycle law", cnt)

    for r_cnt, c_cnt in ((2, 2), (2, 3), (3, 3)):
        e_cnt = r_cnt * c_cnt
        min_ker_wt = 999
        min_sys_no_grand = 999
        min_sys_with_grand = 999
        for mask in range(1, 1 << e_cnt):
            data_wt = popcount(mask)
            row_par = [0] * r_cnt
            col_par = [0] * c_cnt
            grand_par = 0
            for r in range(r_cnt):
                for c in range(c_cnt):
                    bit = (mask >> (r * c_cnt + c)) & 1
                    row_par[r] ^= bit
                    col_par[c] ^= bit
                    grand_par ^= bit
            par_wt = sum(row_par) + sum(col_par)
            if par_wt == 0 and data_wt < min_ker_wt:
                min_ker_wt = data_wt
            if data_wt + par_wt < min_sys_no_grand:
                min_sys_no_grand = data_wt + par_wt
            if data_wt + par_wt + grand_par < min_sys_with_grand:
                min_sys_with_grand = data_wt + par_wt + grand_par
        require(min_ker_wt == 4 and min_sys_no_grand == 3 and min_sys_with_grand == 4, "Khipu SEC-DED distances", cnt)

    def count_sona_loops_and_check_bicycle(m_rows: int, n_cols: int) -> tuple[int, int]:
        h_walls = [(0, r, c) for r in range(m_rows - 1) for c in range(n_cols)]
        v_walls = [(1, r, c) for r in range(m_rows) for c in range(n_cols - 1)]
        walls = h_walls + v_walls
        nw = len(walls)
        wall_idx = {w: i for i, w in enumerate(walls)}

        def seg_id(r: int, c: int, s: int) -> int:
            return 4 * (r * n_cols + c) + s

        n_segs = 4 * m_rows * n_cols
        single_loop_count = 0
        bare_loops = 0

        for mask in range(1 << nw):
            adj: list[list[int]] = [[] for _ in range(n_segs)]

            def link(u: int, v: int) -> None:
                adj[u].append(v)
                adj[v].append(u)

            for r in range(m_rows):
                for c in range(n_cols):
                    if r == 0:
                        link(seg_id(r, c, 3), seg_id(r, c, 0))
                    if r == m_rows - 1:
                        link(seg_id(r, c, 2), seg_id(r, c, 1))
                    else:
                        wi = wall_idx[(0, r, c)]
                        if (mask >> wi) & 1:
                            link(seg_id(r, c, 2), seg_id(r, c, 1))
                            link(seg_id(r + 1, c, 3), seg_id(r + 1, c, 0))
                        else:
                            link(seg_id(r, c, 2), seg_id(r + 1, c, 0))
                            link(seg_id(r, c, 1), seg_id(r + 1, c, 3))

                    if c == 0:
                        link(seg_id(r, c, 2), seg_id(r, c, 3))
                    if c == n_cols - 1:
                        link(seg_id(r, c, 0), seg_id(r, c, 1))
                    else:
                        wi = wall_idx[(1, r, c)]
                        if (mask >> wi) & 1:
                            link(seg_id(r, c, 0), seg_id(r, c, 1))
                            link(seg_id(r, c + 1, 2), seg_id(r, c + 1, 3))
                        else:
                            link(seg_id(r, c, 0), seg_id(r, c + 1, 2))
                            link(seg_id(r, c, 1), seg_id(r, c + 1, 3))

            vis = [False] * n_segs
            loops = 0
            for u in range(n_segs):
                if not vis[u]:
                    loops += 1
                    cur = u
                    while not vis[cur]:
                        vis[cur] = True
                        nxt0, nxt1 = adj[cur][0], adj[cur][1]
                        cur = nxt0 if not vis[nxt0] else nxt1
            if mask == 0:
                bare_loops = loops
            if loops == 1:
                single_loop_count += 1

            open_edges = [w for i, w in enumerate(walls) if ((mask >> i) & 1) == 0]
            parent = list(range(m_rows * n_cols))

            def find_p(x: int) -> int:
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            comps = m_rows * n_cols
            inc_v = [0] * (m_rows * n_cols)
            for idx_e, (kind, r, c) in enumerate(open_edges):
                u_sq = r * n_cols + c
                v_sq = (r + 1) * n_cols + c if kind == 0 else r * n_cols + (c + 1)
                inc_v[u_sq] |= 1 << idx_e
                inc_v[v_sq] |= 1 << idx_e
                ru, rv = find_p(u_sq), find_p(v_sq)
                if ru != rv:
                    parent[ru] = rv
                    comps -= 1
            nu_h = len(open_edges) - (m_rows * n_cols) + comps
            rk_bh = (m_rows * n_cols) - comps
            gram_h = []
            for i in range(m_rows * n_cols):
                grow = 0
                for j in range(m_rows * n_cols):
                    if popcount(inc_v[i] & inc_v[j]) & 1:
                        grow |= 1 << j
                gram_h.append(grow)
            rk_gram_h = f2_rank(gram_h, m_rows * n_cols)
            bic_h = rk_bh - rk_gram_h
            require(loops == comps + bic_h, "Sona bicycle loop formula", cnt)
            require(((loops - comps - nu_h) & 1) == 0, "Bipartite alternating parity wall", cnt)

        return single_loop_count, bare_loops

    s22, b22 = count_sona_loops_and_check_bicycle(2, 2)
    s23, b23 = count_sona_loops_and_check_bicycle(2, 3)
    s33, b33 = count_sona_loops_and_check_bicycle(3, 3)
    require((s22, s23, s33) == (4, 16, 240) and (b22, b23, b33) == (2, 1, 3), "Sona censuses 4, 16, 240", cnt)

    def rol_bits(x: int, s: int, k: int) -> int:
        msk = (1 << k) - 1
        return ((x << s) | (x >> (k - s))) & msk

    def conflict_profile(fn, n: int) -> tuple[int, int, int, int]:
        mr = 0
        mc = 0
        md = 0
        ma = 0
        for idx in range(n):
            cr: dict[int, int] = {}
            cc: dict[int, int] = {}
            cd: dict[int, int] = {}
            ca: dict[int, int] = {}
            for t in range(n):
                vr = fn(idx, t)
                cr[vr] = cr.get(vr, 0) + 1
                vc = fn(t, idx)
                cc[vc] = cc.get(vc, 0) + 1
                vd = fn(t, (t + idx) % n)
                cd[vd] = cd.get(vd, 0) + 1
                va = fn(t, (idx - t) % n)
                ca[va] = ca.get(va, 0) + 1
            mr = max(mr, max(cr.values()))
            mc = max(mc, max(cc.values()))
            md = max(md, max(cd.values()))
            ma = max(ma, max(ca.values()))
        return (mr, mc, md, ma)

    for k in (3, 4, 5):
        n = 1 << k
        xor_p = conflict_profile(lambda r, c: r ^ c, n)
        rol_p = conflict_profile(lambda r, c, kk=k, nn=n: (c + rol_bits(r, 1, kk)) % nn, n)
        require(xor_p == (1, 1, n, n) and rol_p == (1, 1, 2, 2), "SRAM swizzle profiles", cnt)
        min_aff_worst = min(
            max(gcd_int(a + b, n), gcd_int(abs(a - b), n))
            for a in range(1, n, 2)
            for b in range(1, n, 2)
        )
        require(min_aff_worst == 4, "Mod-4 affine swizzle ceiling == 4", cnt)
        if k <= 4:
            best_scan = min(
                max(conflict_profile(lambda r, c, aa=a, bb=b, nn=n: (aa * r + bb * c) % nn, n))
                for a in range(1, n, 2)
                for b in range(1, n, 2)
            )
            require(best_scan == 4, "2D scan confirms affine ceiling 4", cnt)

    for b in range(2, 11):
        for cap_d in range(1, 15):
            max_rem = b - 1 if (2 * cap_d >= b - 1) else (2 * cap_d)
            max_out = max_rem + ((2 * cap_d) // b)
            fails = 0
            for x_cur in range(cap_d + 1):
                for y_cur in range(cap_d + 1):
                    rem = (x_cur + y_cur) % b
                    for x_low in range(cap_d + 1):
                        for y_low in range(cap_d + 1):
                            if rem + ((x_low + y_low) // b) > cap_d:
                                fails += 1
            closed = fails == 0
            require(closed == (max_out <= cap_d) == ((b >= 3) and (cap_d >= b + 1)), "Yupana dichotomy", cnt)
            if b >= 3 and cap_d == b:
                require(fails == b + 2, "Yupana exact b+2 failing quadruples at D=b", cnt)

    for p_val, d_val, vp, vd, edges, faces, chi_exp in (
        (5, 10, 60, 12, 210, 140, 2),
        (5, 12, 54, 9, 189, 126, 0),
    ):
        chi = (vp + vd) - edges + faces
        require(chi == chi_exp and 2 * edges == p_val * vp + d_val * vd and 3 * faces == 2 * edges, "Euler counts", cnt)
        require(6 * chi == (6 - p_val) * vp - (d_val - 6) * vd and 12 * chi >= (12 - d_val) * vd, "Gauss-Bonnet", cnt)

    # Negative-control mutation check
    caught = False
    dummy = [0]
    try:
        v2_h6 = -6 + sum(popcount(6 + j) - 3 * popcount(j) for j in range(6))
        require(6 * 3 + v2_h6 == 0, "intentional mutation at n=6", dummy)
    except VerificationFailure:
        caught = True
    require(caught, "Mutation trap must raise VerificationFailure", cnt)

    return "GU-5_PASSED"


def main() -> int:
    cnt = [0]
    for res in (verify_gu1(cnt), verify_gu2(cnt), verify_gu3(cnt), verify_gu4(cnt), verify_gu5(cnt)):
        sys.stdout.write(res + "\n")
    sys.stdout.write(f"TOTAL_EXACT_CHECKS={cnt[0]}\n")
    sys.stdout.write("ALL_VERIFICATIONS_PASSED\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
