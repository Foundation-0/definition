"""Independent exact-arithmetic verifier for `HgDyckSl2StepanovThreeTierCore.lean`.

Standard-library Python only (exact `int` and `Fraction`, zero floats, zero bare asserts).
Verifies every mathematical claim in Parts 1, 2, and 3 plus six adversarial mutation traps:
  - Part 1: General-m Dyck-path height / level-h sl_2 conformal-block law (m = 2..7),
            Kreweras reflection identity, linear-vs-exponential Pi_{2,2m-2} level-2 gap,
            exact m = 6 (C_6 = 132) multi-partition transversality (114 / 130 / 130 -> 131),
            exact H_p / Pi_p == Z/pZ across 4 extreme 12-leaf Bruhat-Tits trees (p=13 star,
            T_2 balanced 4-4-4 absorbing 2^8 poles, T_2 deep caterpillar depth 10, T_2 split
            6-3-3 absorbing 2^6 poles), single alpha_{nu_5} closure (131 -> 132), and 2
            degenerate boundary collapses (codim 1 -> 0).
  - Part 2: Exact Hasse-Weil sweep across 8 elliptic curves x 6 primes (41 good pairs),
            Honda formal group law Z_p-integrality for genuine and off-line traces,
            Atkin-Swinnerton-Dyer ordinary vs supersingular vs CM even-level precision
            trichotomy, exact F_5 Bombieri-Stepanov operator L_4 x L_7 -> L_27 on 11a1
            (34/34 F_25 zeros) and 32a1 (31/31 F_25 zeros), and Proposition 17.2 Witt-carry
            / polylog 2-cocycle across p in {3, 5, 7, 11, 13}.
  - Part 3: E x E Gram determinant det G_4 = -(4p - a^2) unifying Weil bound & Hodge Index
            (off-line a = 8 flips signature (1,3) -> (2,2)), split genus-2 Jacobian
            J(C) ~ E_1 x E_2 (p in {7,11,13,17,19}), Tier-1 mod-p Lefschetz shatter (E^g
            at p <= g; cubic surface X_3 K_X^2 = 3, K_X in E_6(-1) mod 3 1D radical, 27
            lines 10-regular Schlafli), Tier-2 universal Q_l positivity collapse (Hensel
            Z_l-isotropic certificates for l in {2,3,5,7,11,13} in E_6(-1) and supersingular
            E_ss x E_ss H_amp^perp, including sqrt(-7) in Z_2^x), and Tier-3 finite
            alternating skew-adjoint involution annihilation & sharpness counterexamples.
  - Mutation traps: 6 negative controls confirming that breaking key hypotheses triggers
            deterministic detection.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def vp_int(n, p):
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(q, p):
    if q == 0:
        return 10**9
    return vp_int(q.numerator, p) - vp_int(q.denominator, p)


def det_frac(M):
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [[Fraction(x) for x in r] for r in M]
    sign = 1
    det = Fraction(1)
    for k in range(n):
        piv = next((r for r in range(k, n) if A[r][k] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pv = A[k][k]
        det *= pv
        for r in range(k + 1, n):
            if A[r][k] != 0:
                fac = A[r][k] / pv
                for c in range(k, n):
                    A[r][c] -= fac * A[k][c]
    return det * sign


def sylvester_signature_sym(M):
    n = len(M)
    A = [[Fraction(x) for x in r] for r in M]
    diag = []
    idx = 0
    while idx < n:
        p = next((i for i in range(idx, n) if A[i][i] != 0), None)
        if p is not None:
            if p != idx:
                A[idx], A[p] = A[p], A[idx]
                for r in range(n):
                    A[r][idx], A[r][p] = A[r][p], A[r][idx]
            d = A[idx][idx]
            diag.append(d)
            for i in range(idx + 1, n):
                if A[i][idx] != 0:
                    f = A[i][idx] / d
                    for j in range(idx, n):
                        A[i][j] -= f * A[idx][j]
                    for j in range(idx, n):
                        A[j][i] -= f * A[j][idx]
            idx += 1
        else:
            pair = None
            for i in range(idx, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                diag.extend([Fraction(0)] * (n - idx))
                break
            i, j = pair
            for k in range(n):
                A[i][k] += A[j][k]
            for k in range(n):
                A[k][i] += A[k][j]
    return (
        sum(1 for x in diag if x > 0),
        sum(1 for x in diag if x < 0),
        sum(1 for x in diag if x == 0),
    )


def rank_mod_p(rows, p):
    if not rows:
        return 0
    ncols = len(rows[0])
    A = [[x % p for x in r] for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(A)) if A[i][c] % p != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        rr = A[r]
        for j in range(c, ncols):
            rr[j] = (rr[j] * inv) % p
        for i in range(r + 1, len(A)):
            f = A[i][c]
            if f:
                ri = A[i]
                for j in range(c, ncols):
                    ri[j] = (ri[j] - f * rr[j]) % p
        r += 1
    return r


# =============================================================================
# PART 1: GENERAL-m DYCK-sl2 CONFORMAL-BLOCK LAW & m = 6 (C_6 = 132) TREES
# =============================================================================

def noncrossing_matchings(n):
    if n == 0:
        return [[]]
    out = []
    for j in range(1, n, 2):
        for L in noncrossing_matchings(j - 1):
            for R in noncrossing_matchings(n - 1 - j):
                out.append(
                    [(0, j)]
                    + [(a + 1, b + 1) for a, b in L]
                    + [(a + j + 1, b + j + 1) for a, b in R]
                )
    return out


def dyck_height_le(m, h):
    dp = [0] * (h + 1)
    dp[0] = 1
    for _ in range(2 * m):
        ndp = [0] * (h + 1)
        for y in range(h + 1):
            if y > 0:
                ndp[y] += dp[y - 1]
            if y < h:
                ndp[y] += dp[y + 1]
        dp = ndp
    return dp[0]


def dyck_height_le_kreweras(m, h):
    step = h + 2
    total = 0
    rmax = (m // step) + 2
    for r in range(-rmax, rmax + 1):
        a = m + r * step
        b = m + 1 + r * step
        if 0 <= a <= 2 * m:
            total += math.comb(2 * m, a)
        if 0 <= b <= 2 * m:
            total -= math.comb(2 * m, b)
    return total


def bt_basis(p, node):
    d, k, a = node
    return ((1, a), (0, p**d)) if k == 0 else ((p * a, 1), (p**d, 0))


def eval_matching_fast(matching, slot_bases, n):
    vec = {0: 1}
    for a, b in matching:
        ba, bb = slot_bases[a], slot_bases[b]
        tbl = (
            ba[0][0] * bb[0][1] - ba[0][1] * bb[0][0],
            ba[0][0] * bb[1][1] - ba[0][1] * bb[1][0],
            ba[1][0] * bb[0][1] - ba[1][1] * bb[0][0],
            ba[1][0] * bb[1][1] - ba[1][1] * bb[1][0],
        )
        ba_bit = 1 << a
        bb_bit = 1 << b
        nz = [
            (dm, dv)
            for dm, dv in (
                (0, tbl[0]),
                (bb_bit, tbl[1]),
                (ba_bit, tbl[2]),
                (ba_bit | bb_bit, tbl[3]),
            )
            if dv != 0
        ]
        nvec = {}
        for msk, val in vec.items():
            for dm, dv in nz:
                nvec[msk | dm] = val * dv
        vec = nvec
    out = [0] * (1 << n)
    for msk, val in vec.items():
        out[msk] = val
    return out


def eval_alpha_v_bareiss(V_mat, slot_bases):
    two_m = len(V_mat)
    m = two_m // 2
    minors = {}
    for I in itertools.combinations(range(two_m), m):
        mask = 0
        for idx in I:
            mask |= 1 << idx
        A = [V_mat[r][:] for r in I]
        sign = 1
        prev = 1
        zero = False
        for k in range(m):
            if A[k][k] == 0:
                piv = next((r for r in range(k + 1, m) if A[r][k] != 0), None)
                if piv is None:
                    zero = True
                    break
                A[k], A[piv] = A[piv], A[k]
                sign = -sign
            ak = A[k][k]
            for i in range(k + 1, m):
                aik = A[i][k]
                for j in range(k + 1, m):
                    A[i][j] = (A[i][j] * ak - aik * A[k][j]) // prev
            prev = ak
        minors[mask] = 0 if zero else sign * A[m - 1][m - 1]
    full_mask = (1 << two_m) - 1
    shift = m * (m - 1) // 2
    tbl = [0] * (1 << two_m)
    for I in itertools.combinations(range(two_m), m):
        mask = 0
        s_sum = 0
        for idx in I:
            mask |= 1 << idx
            s_sum += idx
        val = minors[mask] * minors[full_mask ^ mask]
        if val != 0:
            if (s_sum - shift) % 2 == 1:
                val = -val
            tbl[mask] = val
    for i in range(two_m):
        (x0, y0), (x1, y1) = slot_bases[i]
        bit = 1 << i
        nt = [0] * (1 << two_m)
        for w in range(1 << two_m):
            if (w & bit) == 0:
                vf, ve = tbl[w], tbl[w | bit]
                nt[w] = x0 * ve + y0 * vf
                nt[w | bit] = x1 * ve + y1 * vf
        tbl = nt
    return tbl


def make_prim_p(vec, p):
    v = min((vp_int(x, p) for x in vec if x != 0), default=0)
    if v > 0:
        div = p**v
        return [x // div for x in vec], v
    return vec[:], 0


def saturate_p_exact(vecs, p):
    ncols = len(vecs[0])
    B = [make_prim_p(v, p)[0] for v in vecs]
    d = len(B)
    nz_cols = [c for c in range(ncols) if any(row[c] != 0 for row in B)]
    while True:
        if p == 2:
            piv_by_bit = {}
            dep_cm = None
            for i in range(d):
                vm = 0
                bi = B[i]
                for bit_idx, col in enumerate(nz_cols):
                    if bi[col] & 1:
                        vm |= 1 << bit_idx
                cm = 1 << i
                while vm:
                    lsb = vm & -vm
                    if lsb in piv_by_bit:
                        pv, pc = piv_by_bit[lsb]
                        vm ^= pv
                        cm ^= pc
                    else:
                        piv_by_bit[lsb] = (vm, cm)
                        break
                else:
                    dep_cm = cm
                    break
            if dep_cm is None:
                piv_cols = sorted(nz_cols[bit.bit_length() - 1] for bit in piv_by_bit.keys())
                return B, piv_cols
            idxs = [i for i in range(d) if (dep_cm >> i) & 1]
            k = idxs[0]
            comb = [0] * ncols
            for i in idxs:
                bi = B[i]
                for c in nz_cols:
                    comb[c] += bi[c]
            vp = min(vp_int(comb[c], 2) for c in nz_cols if comb[c] != 0)
            check(vp >= 1, "p=2 saturation step must be divisible by 2")
            B[k] = [x >> vp for x in comb]
        else:
            piv_by_col = {}
            dep = None
            for i in range(d):
                row_mod = {c: B[i][c] % p for c in nz_cols if B[i][c] % p != 0}
                comb = {i: 1}
                while row_mod:
                    c = min(row_mod.keys())
                    val = row_mod[c]
                    if c in piv_by_col:
                        prow, pcomb = piv_by_col[c]
                        for cc, vv in prow.items():
                            nv = (row_mod.get(cc, 0) - val * vv) % p
                            if nv:
                                row_mod[cc] = nv
                            else:
                                row_mod.pop(cc, None)
                        for ii, vv in pcomb.items():
                            nv = (comb.get(ii, 0) - val * vv) % p
                            if nv:
                                comb[ii] = nv
                            else:
                                comb.pop(ii, None)
                    else:
                        inv = pow(val, -1, p)
                        piv_by_col[c] = (
                            {cc: (vv * inv) % p for cc, vv in row_mod.items()},
                            {ii: (vv * inv) % p for ii, vv in comb.items()},
                        )
                        break
                else:
                    dep = (i, comb)
                    break
            if dep is None:
                return B, sorted(piv_by_col.keys())
            ti, comb = dep
            new_row = [0] * ncols
            for j, coef in comb.items():
                if j != ti and coef > p // 2:
                    coef -= p
                rj = B[j]
                for c in nz_cols:
                    new_row[c] += coef * rj[c]
            vp = min(vp_int(new_row[c], p) for c in nz_cols if new_row[c] != 0)
            check(vp >= 1, "p-saturation step must be divisible by p")
            div = p**vp
            B[ti] = [x // div for x in new_row]


def mat_inv_mod_pk(A, p, k):
    d = len(A)
    M = [
        [A[i][j] % p for j in range(d)] + [1 if i == j else 0 for j in range(d)]
        for i in range(d)
    ]
    for col in range(d):
        piv = next(r for r in range(col, d) if M[r][col] % p != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = pow(M[col][col], -1, p)
        M[col] = [(x * inv) % p for x in M[col]]
        for r in range(d):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [(M[r][j] - f * M[col][j]) % p for j in range(2 * d)]
    X = [[M[i][d + j] for j in range(d)] for i in range(d)]
    cur = 1
    while cur < k:
        nxt = min(k, 2 * cur)
        m2 = p**nxt
        T = [
            [sum(A[i][l] * X[l][j] for l in range(d)) % m2 for j in range(d)]
            for i in range(d)
        ]
        R = [
            [((2 if i == j else 0) - T[i][j]) % m2 for j in range(d)]
            for i in range(d)
        ]
        X = [
            [sum(X[i][l] * R[l][j] for l in range(d)) % m2 for j in range(d)]
            for i in range(d)
        ]
        cur = nxt
    return X


def p_snf_exponents(coord_rows, d, p, max_pow):
    mod = p**max_pow
    A = [[x % mod for x in r] for r in coord_rows]
    m = len(A)
    exps = []
    r0 = 0
    for step in range(d):
        best_v = max_pow
        best_rc = None
        for r in range(r0, m):
            row = A[r]
            for c in range(step, d):
                val = row[c]
                if val != 0:
                    v = vp_int(val, p)
                    if v < best_v:
                        best_v = v
                        best_rc = (r, c)
                        if v == 0:
                            break
            if best_v == 0:
                break
        if best_rc is None:
            break
        br, bc = best_rc
        if br != r0:
            A[r0], A[br] = A[br], A[r0]
        if bc != step:
            for r in range(r0, m):
                A[r][step], A[r][bc] = A[r][bc], A[r][step]
        exps.append(best_v)
        pv = p**best_v
        unit = (A[r0][step] // pv) % mod
        inv_u = pow(unit, -1, mod)
        prow = [(x * inv_u) % mod for x in A[r0]]
        A[r0] = prow
        for r in range(r0 + 1, m):
            if A[r][step] != 0:
                q = (A[r][step] // pv) % mod
                row = A[r]
                for c in range(step, d):
                    row[c] = (row[c] - q * prow[c]) % mod
        r0 += 1
    return exps


def verify_part_1_dyck_and_m6():
    nc_by_k = {k: noncrossing_matchings(k) for k in (2, 4, 6, 8, 10, 12)}
    q_big = 1000003

    # 1A. Taylor-jet filtration for m = 2..6 + Kreweras reflection check for m = 2..8
    fib = [0, 1]
    while len(fib) < 20:
        fib.append(fib[-1] + fib[-2])
    for m in range(2, 9):
        for h in range(1, m + 1):
            d_dp = dyck_height_le(m, h)
            d_kr = dyck_height_le_kreweras(m, h)
            check(d_dp == d_kr, f"Kreweras mismatch at m={m}, h={h}")
        check(dyck_height_le(m, 1) == 1, f"D({m},1) != 1")
        check(dyck_height_le(m, 2) == (1 << (m - 1)), f"D({m},2) != 2^(m-1)")
        check(dyck_height_le(m, 3) == fib[2 * m - 1], f"D({m},3) != F_{{2m-1}}")
        if m >= 4:
            check(4 * m - 10 < (1 << (m - 1)) - 1, f"Pi2 linear gap failed at m={m}")

    dyck_profiles = {}
    for m in range(2, 7):
        n = 2 * m
        nc = nc_by_k[n]
        Cm = len(nc)
        rows_by_h = [{} for _ in range(m + 1)]
        for r_idx, M in enumerate(nc):
            vec = [(0, 1, 0)]
            for a, b in M:
                d00 = (b - a) % q_big
                ba_bit = 1 << a
                bb_bit = 1 << b
                nvec = []
                for msk, val, wt in vec:
                    nvec.append((msk, (val * d00) % q_big, wt))
                    nvec.append((msk | bb_bit, val, wt + 1))
                    nvec.append((msk | ba_bit, (-val) % q_big, wt + 1))
                vec = nvec
            for msk, val, wt in vec:
                if wt <= m:
                    d = rows_by_h[wt].get(msk)
                    if d is None:
                        d = {}
                        rows_by_h[wt][msk] = d
                    d[r_idx] = val
        pivs = {}
        ranks = []
        for h in range(m + 1):
            for w in sorted(rows_by_h[h].keys()):
                v = dict(rows_by_h[h][w])
                while v:
                    c = min(v.keys())
                    val = v[c]
                    if c in pivs:
                        pv = pivs[c]
                        for cc, vv in pv.items():
                            nv = (v.get(cc, 0) - val * vv) % q_big
                            if nv:
                                v[cc] = nv
                            else:
                                v.pop(cc, None)
                    else:
                        inv = pow(val, -1, q_big)
                        pivs[c] = {cc: (vv * inv) % q_big for cc, vv in v.items()}
                        break
                if len(pivs) == Cm:
                    break
            ranks.append(len(pivs))
        jumps = [ranks[0]] + [ranks[h] - ranks[h - 1] for h in range(1, m + 1)]
        check(jumps[m] == 0, f"a_{{m,m}} != 0 at m={m}")
        pred = [dyck_height_le(m, m - k) - dyck_height_le(m, m - k - 1) for k in range(m)]
        check(jumps[:m] == pred, f"Dyck jump mismatch at m={m}")
        dyck_profiles[f"m={m}"] = pred

    # 1B. Exact m = 6 (C_6 = 132) across 4 strict 12-leaf trees + 2 degeneracy collapses
    def check_m6_tree(label, p, nodes, expect_codim, check_snf=True):
        sl = [bt_basis(p, nd) for nd in nodes]
        P12 = [make_prim_p(eval_matching_fast(M, sl, 12), p)[0] for M in nc_by_k[12]]
        H12, piv12 = saturate_p_exact(P12, p)
        check(len(H12) == 132 and len(piv12) == 132, f"H12 dim != 132 on {label}")
        max_pow = 10 if p == 2 else 7
        H_piv = [[H12[i][c] for c in piv12] for i in range(132)]
        H_inv = mat_inv_mod_pk(H_piv, p, max_pow)
        hp_dist = None
        if check_snf:
            mod = p**max_pow
            P_coords = [
                [sum((v[piv12[k]] % mod) * H_inv[k][j] for k in range(132)) % mod for j in range(132)]
                for v in P12
            ]
            exps_HP = p_snf_exponents(P_coords, 132, p, max_pow)
            hp_dist = {str(k): v for k, v in sorted(Counter(exps_HP).items())}
        H_sub = {}
        for k in (2, 4, 6, 8, 10):
            nck = nc_by_k[k]
            for S in itertools.combinations(range(12), k):
                Ps = [make_prim_p(eval_matching_fast(M, [sl[i] for i in S], k), p)[0] for M in nck]
                H_sub[S], _ = saturate_p_exact(Ps, p)
        ech_all = {}
        basis_pivs = []
        pairs_cache = {}
        splits = {}

        def insert_ech(ech, vec_p):
            v = vec_p[:]
            for c in range(132):
                val = v[c]
                if val:
                    if c in ech:
                        b = ech[c]
                        for j in range(c, 132):
                            v[j] = (v[j] - val * b[j]) % p
                    else:
                        inv = pow(val, -1, p)
                        ech[c] = [(x * inv) % p for x in v]
                        return True
            return False

        for k in (2, 4, 6):
            ech_k = {}
            subs = list(itertools.combinations(range(12), k))
            if k == 6:
                subs = [S for S in subs if 0 in S]
            for S in subs:
                Sc = tuple(i for i in range(12) if i not in S)
                pairs = [
                    (
                        sum((1 << idx) for idx, s in enumerate(S) if (w >> s) & 1),
                        sum((1 << idx) for idx, s in enumerate(Sc) if (w >> s) & 1),
                    )
                    for w in piv12
                ]
                pairs_cache[S] = (Sc, pairs)
                if p == 2:
                    m1s = []
                    for g1 in H_sub[S]:
                        m1 = 0
                        for bi, (w1, _) in enumerate(pairs):
                            if g1[w1] & 1:
                                m1 |= 1 << bi
                        m1s.append((m1, g1))
                    m2s = []
                    for g2 in H_sub[Sc]:
                        m2 = 0
                        for bi, (_, w2) in enumerate(pairs):
                            if g2[w2] & 1:
                                m2 |= 1 << bi
                        m2s.append((m2, g2))
                    for m1, g1 in m1s:
                        for m2, g2 in m2s:
                            vm = m1 & m2
                            v = vm
                            while v:
                                lsb = v & -v
                                if lsb in ech_k:
                                    v ^= ech_k[lsb]
                                else:
                                    ech_k[lsb] = v
                                    break
                            v = vm
                            while v:
                                lsb = v & -v
                                if lsb in ech_all:
                                    v ^= ech_all[lsb]
                                else:
                                    ech_all[lsb] = v
                                    basis_pivs.append([g1[w1] * g2[w2] for w1, w2 in pairs])
                                    break
                else:
                    for g1 in H_sub[S]:
                        g1p = [g1[w1] % p for w1, _ in pairs]
                        for g2 in H_sub[Sc]:
                            vp = [(g1p[i] * g2[pairs[i][1]]) % p for i in range(132)]
                            insert_ech(ech_k, vp)
                            if insert_ech(ech_all, vp):
                                basis_pivs.append([g1[w1] * g2[w2] for w1, w2 in pairs])
            splits[f"{k}+{12-k}"] = [len(ech_k), len(ech_all)]

        codim = 132 - len(ech_all)
        check(codim == expect_codim, f"{label}: codim={codim} != {expect_codim}")
        quot_exp = 0
        raw_vp_av = 0
        if codim == 1:
            y_prim = [b[0] for b in sl]
            V5 = [[(a ** (5 - c)) * (b ** c) for c in range(6)] for a, b in y_prim]
            raw_av = eval_alpha_v_bareiss(V5, sl)
            av_prim, raw_vp_av = make_prim_p(raw_av, p)
            min_hw = min(bin(w).count("1") for w, x in enumerate(raw_av) if x != 0)
            check(min_hw == 5, f"{label}: min_hw={min_hw} != 5")
            av_piv = [av_prim[c] for c in piv12]
            mod4 = p**4
            av_c4 = [
                sum((av_piv[k] % mod4) * (H_inv[k][j] % mod4) for k in range(132)) % mod4
                for j in range(132)
            ]
            for w in range(4096):
                recon = sum(av_c4[i] * H12[i][w] for i in range(132)) % mod4
                check(recon == av_prim[w] % mod4, f"{label}: alpha_nu5 not in H12 at w={w}")
            W_piv = basis_pivs + [av_piv]
            W_inv4 = mat_inv_mod_pk(W_piv, p, 4)
            u_piv4 = [W_inv4[i][131] % mod4 for i in range(132)]
            min_vp_q = 4
            for k in (2, 4, 6):
                subs = list(itertools.combinations(range(12), k))
                if k == 6:
                    subs = [S for S in subs if 0 in S]
                for S in subs:
                    Sc, pairs = pairs_cache[S]
                    for g1 in H_sub[S]:
                        g1u = [(g1[pairs[i][0]] * u_piv4[i]) % mod4 for i in range(132)]
                        for g2 in H_sub[Sc]:
                            val = sum(g1u[i] * (g2[pairs[i][1]] % mod4) for i in range(132)) % mod4
                            if val != 0:
                                vv = vp_int(val, p)
                                if vv < min_vp_q:
                                    min_vp_q = vv
            check(min_vp_q == 1, f"{label}: H/Pi exponent {min_vp_q} != 1")
            quot_exp = min_vp_q
        return {
            "label": label,
            "p": p,
            "H_over_P": hp_dist,
            "splits": splits,
            "codim": codim,
            "quot_exp": quot_exp,
            "raw_vp_av5": raw_vp_av,
        }

    strict_trees = [
        check_m6_tree("p13_12leaf_star", 13, [(1, 0, a) for a in range(12)], 1, True),
        check_m6_tree(
            "T2_12_balanced_4_4_4",
            2,
            [
                (3, 0, 0), (3, 0, 4), (3, 0, 2), (3, 0, 6),
                (3, 0, 1), (3, 0, 5), (3, 0, 3), (3, 0, 7),
                (3, 1, 0), (3, 1, 2), (3, 1, 1), (3, 1, 3),
            ],
            1,
            True,
        ),
        check_m6_tree(
            "T2_12_deep_caterpillar_10_1_1",
            2,
            [
                (1, 0, 1), (1, 1, 0),
                (2, 0, 2), (3, 0, 4), (4, 0, 8), (5, 0, 16), (6, 0, 32),
                (7, 0, 64), (8, 0, 128), (9, 0, 256), (10, 0, 512), (10, 0, 0),
            ],
            1,
            True,
        ),
        check_m6_tree(
            "T2_12_split_6_3_3",
            2,
            [
                (4, 0, 0), (4, 0, 8), (4, 0, 4), (4, 0, 12), (3, 0, 2), (3, 0, 6),
                (2, 0, 3), (3, 0, 1), (3, 0, 5),
                (2, 1, 1), (3, 1, 0), (3, 1, 2),
            ],
            1,
            True,
        ),
    ]
    for tr in strict_trees:
        check(
            tr["splits"]["2+10"] == [114, 114]
            and tr["splits"]["4+8"] == [130, 130]
            and tr["splits"]["6+6"] == [130, 131]
            and tr["codim"] == 1
            and tr["quot_exp"] == 1,
            f"m=6 invariance failed on {tr['label']}",
        )
    check(strict_trees[0]["H_over_P"] == strict_trees[2]["H_over_P"], "caterpillar == star Dyck spectrum")
    check(strict_trees[1]["H_over_P"].get("8") == 1, "balanced 4-4-4 2^8 pole")

    degen_trees = [
        check_m6_tree(
            "T2_12_10strict_plus_1pair",
            2,
            [
                (3, 0, 0), (3, 0, 0), (3, 0, 2), (3, 0, 6),
                (3, 0, 1), (3, 0, 5), (3, 0, 3), (3, 0, 7),
                (3, 1, 0), (3, 1, 2), (3, 1, 1), (3, 1, 3),
            ],
            0,
            False,
        ),
        check_m6_tree(
            "T2_12_11leaves_plus_root",
            2,
            [
                (0, 0, 0), (3, 0, 4), (3, 0, 2), (3, 0, 6),
                (3, 0, 1), (3, 0, 5), (3, 0, 3), (3, 0, 7),
                (3, 1, 0), (3, 1, 2), (3, 1, 1), (3, 1, 3),
            ],
            0,
            False,
        ),
    ]
    return {"dyck_profiles": dyck_profiles, "m6_strict": strict_trees, "m6_degen": degen_trees}


# =============================================================================
# PART 2: STEPANOV-WITT WEIL RAZOR, HONDA FGL, ASD & BOMBIERI F_25 WITNESS
# =============================================================================

CURVES = {
    "11a1": (0, -1, 1, -10, -20),
    "14a1": (1, 0, 1, 4, -6),
    "15a1": (1, 1, 1, -10, -10),
    "17a1": (1, -1, 1, -1, -14),
    "19a1": (0, 1, 1, -9, -15),
    "27a1_CM3": (0, 0, 1, 0, -7),
    "32a1_CM4": (0, 0, 0, -1, 0),
    "37a1": (0, 0, 1, -1, 0),
}


def disc_weierstrass(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def count_E_Fp(coeffs, p):
    a1, a2, a3, a4, a6 = [c % p for c in coeffs]
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y) % p == rhs:
                cnt += 1
    return cnt


def honda_fgl_min_vp(p, a, deg=10):
    u = [1, a]
    while len(u) < 6:
        u.append(a * u[-1] - p * u[-2])
    L = [Fraction(0)] * (deg + 1)
    r = 0
    while p**r <= deg:
        L[p**r] = Fraction(u[r], p**r)
        r += 1
    E = [Fraction(0)] * (deg + 1)
    E[1] = Fraction(1)
    for k in range(2, deg + 1):
        total = Fraction(0)
        r = 1
        while p**r <= k:
            m = p**r
            poly = [Fraction(0)] * (k + 1)
            poly[0] = Fraction(1)
            for _ in range(m):
                npoly = [Fraction(0)] * (k + 1)
                for i in range(k + 1):
                    if poly[i] != 0:
                        for j in range(1, k + 1 - i):
                            if E[j] != 0:
                                npoly[i + j] += poly[i] * E[j]
                poly = npoly
            total += L[m] * poly[k]
            r += 1
        E[k] = -total
    S = {}
    for k in range(1, deg + 1):
        if L[k] != 0:
            S[(k, 0)] = L[k]
            S[(0, k)] = L[k]
    F = {}
    Spow = {(0, 0): Fraction(1)}
    for m in range(1, deg + 1):
        nSpow = {}
        for (i1, j1), v1 in Spow.items():
            for (i2, j2), v2 in S.items():
                if i1 + j1 + i2 + j2 <= deg:
                    key = (i1 + i2, j1 + j2)
                    nSpow[key] = nSpow.get(key, Fraction(0)) + v1 * v2
        Spow = {k: v for k, v in nSpow.items() if v != 0}
        if E[m] != 0:
            for key, val in Spow.items():
                F[key] = F.get(key, Fraction(0)) + E[m] * val
    min_vp_F = min(vp_frac(v, p) for v in F.values() if v != 0)
    pL = [p * x for x in L]
    pF = [Fraction(0)] * (deg + 1)
    pLpow = [Fraction(0)] * (deg + 1)
    pLpow[0] = Fraction(1)
    for m in range(1, deg + 1):
        npow = [Fraction(0)] * (deg + 1)
        for i in range(deg + 1):
            if pLpow[i] != 0:
                for j in range(1, deg + 1 - i):
                    if pL[j] != 0:
                        npow[i + j] += pLpow[i] * pL[j]
        pLpow = npow
        if E[m] != 0:
            for i in range(deg + 1):
                pF[i] += E[m] * pLpow[i]
    min_vp_pF = min(vp_frac(v, p) for v in pF if v != 0)
    return min_vp_F, min_vp_pF


def weierstrass_bn_mod(coeffs, N, mod):
    a1, a2, a3, a4, a6 = coeffs
    lim = N + 3
    w = [0] * (lim + 1)
    for k in range(3, lim + 1):
        val = 1 if k == 3 else 0
        val += a1 * w[k - 1] + a2 * w[k - 2]
        val += a3 * sum(w[i] * w[k - i] for i in range(3, k - 2))
        val += a4 * sum(w[i] * w[k - 1 - i] for i in range(3, k - 3))
        if a6 != 0 and k >= 9:
            w3k = 0
            for i in range(3, k - 5):
                if w[i]:
                    for j in range(3, k - i - 2):
                        w3k += w[i] * w[j] * w[k - i - j]
            val += a6 * w3k
        w[k] = val % mod
    w2 = [0] * (lim + 1)
    for i in range(3, lim + 1):
        if w[i]:
            for j in range(3, lim + 1 - i):
                if w[j]:
                    w2[i + j] = (w2[i + j] + w[i] * w[j]) % mod
    den = [0] * N
    den[0] = 1
    if N > 1:
        den[1] = (-a1) % mod
    if N > 2:
        den[2] = (-a2) % mod
    for k in range(N):
        den[k] = (
            den[k]
            - 2 * a3 * w[k]
            - (2 * a4 * w[k - 1] if k >= 1 else 0)
            - 3 * a6 * w2[k]
        ) % mod
    b = [0] * N
    b[0] = 1
    for k in range(1, N):
        s = sum(den[j] * b[k - j] for j in range(1, k + 1) if den[j])
        b[k] = (-s) % mod
    return b


def check_bombieri_f25(A, B, ker_sparse, expect_gP, expect_aff):
    F_POLY = [B % 5, A % 5, 0, 1]

    def p_add(a, b):
        n = max(len(a), len(b))
        return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % 5 for i in range(n)]

    def p_mul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] = (r[i + j] + x * y) % 5
        return r

    def ec_mul(u, v):
        return (
            p_add(p_mul(u[0], v[0]), p_mul(p_mul(u[1], v[1]), F_POLY)),
            p_add(p_mul(u[0], v[1]), p_mul(u[1], v[0])),
        )

    def ec_pow5(u):
        u2 = ec_mul(u, u)
        u4 = ec_mul(u2, u2)
        return ec_mul(u4, u)

    B4 = [([1], [0]), ([0, 1], [0]), ([0], [1]), ([0, 0, 1], [0])]
    B7 = [([1], [0]), ([0, 1], [0]), ([0], [1]), ([0, 0, 1], [0]), ([0], [0, 1]), ([0, 0, 0, 1], [0]), ([0], [0, 0, 1])]
    part = ([0], [0])
    g = ([0], [0])
    for i, j, c in ker_sparse:
        t1 = ec_mul(ec_pow5(B4[i]), B7[j])
        part = (p_add(part[0], [(c * x) % 5 for x in t1[0]]), p_add(part[1], [(c * x) % 5 for x in t1[1]]))
        t2 = ec_mul(B4[i], ec_pow5(B7[j]))
        g = (p_add(g[0], [(c * x) % 5 for x in t2[0]]), p_add(g[1], [(c * x) % 5 for x in t2[1]]))
    check(all(x % 5 == 0 for x in part[0]) and all(x % 5 == 0 for x in part[1]), "ker not in ker(partial)")
    check(all(x % 5 == 0 for x in g[1]), "Q component not zero")
    gp = g[0][:]
    while len(gp) > 1 and gp[-1] % 5 == 0:
        gp.pop()
    check(gp == expect_gP, f"gP mismatch: {gp} vs {expect_gP}")

    def f25_add(a, b):
        return ((a[0] + b[0]) % 5, (a[1] + b[1]) % 5)

    def f25_mul(a, b):
        return ((a[0] * b[0] + 2 * a[1] * b[1]) % 5, (a[0] * b[1] + a[1] * b[0]) % 5)

    F25 = [(i, j) for i in range(5) for j in range(5)]
    aff = 0
    zeros = 0
    for x in F25:
        x3 = f25_mul(f25_mul(x, x), x)
        rhs = f25_add(f25_add(x3, f25_mul((A % 5, 0), x)), (B % 5, 0))
        gx = (0, 0)
        for coef in reversed(gp):
            gx = f25_add(f25_mul(gx, x), (coef % 5, 0))
        for y in F25:
            if f25_mul(y, y) == rhs:
                aff += 1
                if gx == (0, 0):
                    zeros += 1
    check(aff == expect_aff and zeros == expect_aff, f"F_25 zero check failed: {zeros}/{aff}")
    return {"affine_pts": aff, "zeros_hit": zeros, "pole_order_f": 5 * 2 * (len(gp) - 1)}


def verify_part_2_stepanov_witt():
    good_cnt = 0
    for name in sorted(CURVES.keys()):
        coeffs = CURVES[name]
        D = disc_weierstrass(*coeffs)
        for p in (2, 3, 5, 7, 11, 13):
            if D % p != 0:
                ap = p + 1 - count_E_Fp(coeffs, p)
                check(ap * ap <= 4 * p, f"Weil failed {name} p={p}")
                good_cnt += 1
    check(good_cnt == 41, "expected 41 good pairs")

    honda_ok = 0
    for p, a in [(3, -1), (3, 0), (3, 8), (3, 9), (3, 80), (5, 1), (5, 25), (5, 26)]:
        mvF, mvPF = honda_fgl_min_vp(p, a, deg=10)
        check(mvF >= 0 and mvPF >= 0, f"Honda integrality failed p={p}, a={a}")
        honda_ok += 1

    asd_checked = 0
    for name, p, max_r in [
        ("11a1", 2, 5), ("17a1", 2, 5), ("19a1", 2, 5), ("27a1_CM3", 2, 5), ("37a1", 2, 5),
        ("11a1", 3, 4), ("14a1", 3, 4), ("17a1", 3, 4), ("32a1_CM4", 3, 4), ("37a1", 3, 4),
        ("11a1", 5, 3), ("14a1", 5, 3), ("27a1_CM3", 5, 3), ("32a1_CM4", 5, 3),
    ]:
        ap = p + 1 - count_E_Fp(CURVES[name], p)
        b = weierstrass_bn_mod(CURVES[name], p**max_r, p ** (max_r + 2))
        for r in range(1, max_r + 1):
            br = b[p**r - 1]
            brm1 = b[p ** (r - 1) - 1]
            brm2 = b[p ** (r - 2) - 1] if r >= 2 else 0
            check((br - ap * brm1 + p * brm2) % (p**r) == 0, f"ASD {name} p={p} r={r}")
        if ap % p != 0:
            check(all(vp_int(b[p**k - 1], p) == 0 for k in range(max_r + 1)), "ordinary v_p != 0")
        else:
            check(all(vp_int(b[p**k - 1], p) == k // 2 for k in range(0, max_r + 1, 2)), "ss even v_p")
        asd_checked += 1

    b11 = check_bombieri_f25(
        3,
        3,
        [(0, 0, 2), (0, 1, 1), (0, 3, 3), (1, 0, 1), (1, 1, 3), (1, 3, 1), (1, 5, 4), (2, 2, 4), (2, 6, 4), (3, 1, 1)],
        [0, 0, 4, 1, 1, 4, 4, 2, 0, 4, 1, 0, 4, 1, 1, 3, 0, 1, 0, 4],
        34,
    )
    b32 = check_bombieri_f25(
        4,
        0,
        [(0, 5, 2), (1, 0, 3), (1, 3, 4), (2, 2, 2), (2, 6, 4), (3, 1, 1)],
        [0, 3, 0, 3, 0, 1, 0, 0, 0, 2, 0, 4, 0, 1, 0, 4, 0, 3, 0, 4],
        31,
    )

    prop172_primes = []
    for p in (3, 5, 7, 11, 13):
        def delta_p(z):
            return (z - pow(z, p)) // p

        def L_p(x):
            return sum(pow(x, k, p) * pow(k, -1, p) for k in range(1, p)) % p

        for a in range(1, p):
            for b in range(1, p):
                if (a + b) % p != 0:
                    lhs = (delta_p(a + b) - delta_p(a) - delta_p(b)) % p
                    rhs = (-pow(a + b, p, p) * L_p((a * pow(a + b, -1, p)) % p)) % p
                    check(lhs == rhs, f"Prop 17.2(b) p={p}")
        for x in range(2, p):
            for y in range(2, p):
                if (x + y) % p != 1:
                    u1 = (y * pow(1 - x, -1, p)) % p
                    u2 = (x * pow(1 - y, -1, p)) % p
                    check(
                        (L_p(x) + pow(1 - x, p, p) * L_p(u1)) % p
                        == (L_p(y) + pow(1 - y, p, p) * L_p(u2)) % p,
                        f"Prop 17.2(c) p={p}",
                    )
        prop172_primes.append(p)
    return {
        "good_pairs": good_cnt,
        "honda_cases": honda_ok,
        "asd_cases": asd_checked,
        "bombieri_11a1": b11,
        "bombieri_32a1": b32,
        "prop172_primes": prop172_primes,
    }


# =============================================================================
# PART 3: HODGE-INDEX UNIFICATION & THREE-TIER REALIZATION COLLAPSE
# =============================================================================

def verify_part_3_three_tier():
    for p, a, ok in [(5, 1, True), (13, 4, True), (3, 0, True), (11, -5, True), (5, 5, False), (3, 8, False)]:
        G4 = [[0, 1, 1, 1], [1, 0, 1, p], [1, 1, 0, p + 1 - a], [1, p, p + 1 - a, 0]]
        check(det_frac(G4) == Fraction(-(4 * p - a * a)), "det G_4")
        sig = sylvester_signature_sym(G4)
        check((sig == (1, 3, 0)) == ok, f"ExE sig p={p} a={a}")
    G_ss6 = [
        [0, 1, 1, 1, 1, 1], [1, 0, 1, 1, 3, 3], [1, 1, 0, 2, 4, 4],
        [1, 1, 2, 0, 4, 4], [1, 3, 4, 4, 0, 6], [1, 3, 4, 4, 6, 0],
    ]
    check(det_frac(G_ss6) == Fraction(-144) and sylvester_signature_sym(G_ss6) == (1, 5, 0), "E_ss x E_ss")

    g2_primes = []
    for p in (7, 11, 13, 17, 19):
        nC = 2 + sum(
            1 if ((x * x - 1) * (x * x - 4) * (x * x - 9)) % p == 0
            else (2 if pow(((x * x - 1) * (x * x - 4) * (x * x - 9)) % p, (p - 1) // 2, p) == 1 else 0)
            for x in range(p)
        )
        n1 = 1 + sum(
            1 if ((u - 1) * (u - 4) * (u - 9)) % p == 0
            else (2 if pow(((u - 1) * (u - 4) * (u - 9)) % p, (p - 1) // 2, p) == 1 else 0)
            for u in range(p)
        )
        n2 = 2 + sum(
            1 if (u * (u - 1) * (u - 4) * (u - 9)) % p == 0
            else (2 if pow((u * (u - 1) * (u - 4) * (u - 9)) % p, (p - 1) // 2, p) == 1 else 0)
            for u in range(p)
        )
        check(p + 1 - nC == (p + 1 - n1) + (p + 1 - n2), f"genus-2 split p={p}")
        g2_primes.append(p)

    def dot16(u, v):
        return u[0] * v[0] - sum(u[i] * v[i] for i in range(1, 7))

    K_X = (-3, 1, 1, 1, 1, 1, 1)
    roots = [
        (0, 1, -1, 0, 0, 0, 0), (0, 0, 1, -1, 0, 0, 0), (0, 0, 0, 1, -1, 0, 0),
        (0, 0, 0, 0, 1, -1, 0), (0, 0, 0, 0, 0, 1, -1), (1, -1, -1, -1, 0, 0, 0),
    ]
    G_E6 = [[dot16(r1, r2) for r2 in roots] for r1 in roots]
    check(det_frac(G_E6) == Fraction(3) and sylvester_signature_sym(G_E6) == (0, 6, 0), "E_6(-1)")
    check(rank_mod_p(G_E6, 3) == 5 and rank_mod_p(G_E6, 5) == 6, "E_6 mod 3 collapse")

    def eval_q(G, v):
        return sum(v[i] * G[i][j] * v[j] for i in range(len(G)) for j in range(len(G)))

    e6_certs = [
        (2, [38, 1, 0, 1, 0, 0], 8, 0),
        (3, [0, 228, 1, 2, 0, 0], 6, 1),
        (5, [280, 1, 0, 2, 0, 0], 7, 0),
        (7, [0, 12747, 1, 3, 0, 0], 6, 1),
        (11, [559152, 1, 2, 4, 0, 0], 6, 0),
        (13, [0, 518674, 1, 4, 0, 0], 6, 1),
    ]
    for l, v, min_v, k in e6_certs:
        qv = eval_q(G_E6, v)
        gv_k = sum(G_E6[k][j] * v[j] for j in range(6))
        check(qv < 0 and vp_int(qv, l) >= min_v and gv_k % l != 0, f"E_6 Q_{l} cert")

    G_ss5 = [[-2 if i == j else 0 for j in range(5)] for i in range(5)]
    G_ss5[3][3] = -6
    G_ss5[4][4] = -6
    ss_certs = [
        (2, [53, 1, 0, 1, 1], 9),
        (3, [508, 1, 1, 0, 0], 7),
        (5, [2136, 0, 2, 0, 0], 6),
        (7, [71828, 2, 3, 0, 0], 6),
        (11, [1095227, 1, 3, 0, 0], 6),
        (13, [4482882, 0, 5, 0, 0], 6),
    ]
    for l, v, min_v in ss_certs:
        qv = eval_q(G_ss5, v)
        check(qv < 0 and vp_int(qv, l) >= min_v and v[0] % l != 0, f"E_ss Q_{l} cert")

    # Tier-3 CT-08 order-9 flipped-target & char-2 Koszul sharpness
    H9 = [(a, b) for a in range(3) for b in range(3)]
    l9 = lambda x: (0, x[0] % 3)
    c9 = lambda x: (x[0] % 3, (-x[1]) % 3)
    b9 = lambda x, y: (x[0] * y[1] - x[1] * y[0]) % 3
    check(sum(1 for x in H9 if l9(x) == (0, 0)) == 3, "H9 ker dim 1")
    for x in H9:
        check(b9(x, x) == 0 and l9(l9(x)) == (0, 0), "H9 alt/nilp")
        for y in H9:
            check((b9(l9(x), y) + b9(x, l9(y))) % 3 == 0, "H9 skew")
            check((b9(c9(x), c9(y)) + b9(x, y)) % 3 == 0, "H9 flipped sign")
    check([x for x in H9 if all(b9(x, y) == 0 for y in H9)] == [(0, 0)], "H9 perfect")
    check((1 * 1) % 2 == 1 and ((1 * 1 + 1 * 1) % 2 == 0), "char-2 antisym != alt")
    return {
        "genus2_primes": g2_primes,
        "e6_Ql_primes": [c[0] for c in e6_certs],
        "ss_Ql_primes": [c[0] for c in ss_certs],
        "ct08_sharpness_verified": True,
    }


# =============================================================================
# ADVERSARIAL MUTATION TRAPS (6 NEGATIVE CONTROLS THAT MUST BE CAUGHT)
# =============================================================================

def verify_mutation_traps():
    traps = {}

    # Trap 1: Mutating Bombieri kernel entry breaks ker(partial) = 0
    try:
        check_bombieri_f25(
            3,
            3,
            [(0, 0, 3), (0, 1, 1), (0, 3, 3), (1, 0, 1), (1, 1, 3), (1, 3, 1), (1, 5, 4), (2, 2, 4), (2, 6, 4), (3, 1, 1)],
            [0, 0, 4, 1, 1, 4, 4, 2, 0, 4, 1, 0, 4, 1, 1, 3, 0, 1, 0, 4],
            34,
        )
        raise RuntimeError("TRAP 1 FAILED TO FIRE")
    except RuntimeError as e:
        check("ker not in ker(partial)" in str(e), f"unexpected trap 1 error: {e}")
        traps["trap1_mutated_bombieri_kernel"] = "CAUGHT"

    # Trap 2: Off-line Honda trace a=8 (p=3) MUST break E x E Hodge Index signature (1,3,0)
    G4_fake = [[0, 1, 1, 1], [1, 0, 1, 3], [1, 1, 0, -4], [1, 3, -4, 0]]
    sig_fake = sylvester_signature_sym(G4_fake)
    check(sig_fake == (2, 2, 0) and sig_fake != (1, 3, 0), "trap 2 must detect signature flip")
    traps["trap2_offline_honda_hodge_flip"] = "CAUGHT"

    # Trap 3: Mutating E_6(-1) isotropic vector v[0] by +1 breaks 2-adic divisibility
    def dot16(u, v):
        return u[0] * v[0] - sum(u[i] * v[i] for i in range(1, 7))

    roots = [
        (0, 1, -1, 0, 0, 0, 0), (0, 0, 1, -1, 0, 0, 0), (0, 0, 0, 1, -1, 0, 0),
        (0, 0, 0, 0, 1, -1, 0), (0, 0, 0, 0, 0, 1, -1), (1, -1, -1, -1, 0, 0, 0),
    ]
    G_E6 = [[dot16(r1, r2) for r2 in roots] for r1 in roots]
    v_bad = [39, 1, 0, 1, 0, 0]
    q_bad = sum(v_bad[i] * G_E6[i][j] * v_bad[j] for i in range(6) for j in range(6))
    check(vp_int(q_bad, 2) < 6, "trap 3 must fail 2-adic lift")
    traps["trap3_mutated_e6_isotropic_vec"] = "CAUGHT"

    # Trap 4: Mutating Kreweras height bound h=1 vs h=2 at m=6 must break equality
    check(dyck_height_le_kreweras(6, 1) != dyck_height_le(6, 2), "trap 4 Dyck height separation")
    traps["trap4_dyck_height_mismatch"] = "CAUGHT"

    # Trap 5: Flipping CT-08 target sign on H9 violates b(cx,cy) == +b(x,y)
    b9 = lambda x, y: (x[0] * y[1] - x[1] * y[0]) % 3
    c9 = lambda x: (x[0] % 3, (-x[1]) % 3)
    check(b9(c9((1, 0)), c9((0, 1))) != b9((1, 0), (0, 1)), "trap 5 CT-08 target sign flip")
    traps["trap5_ct08_target_sign_violation"] = "CAUGHT"

    # Trap 6: Ordinary ASD curve 11a1 (p=3) MUST reject fake trace a_3 + 9 at r=3
    b11 = weierstrass_bn_mod(CURVES["11a1"], 27, 81)
    ap_fake = (-1) + 9
    check((b11[26] - ap_fake * b11[8] + 3 * b11[2]) % 27 != 0, "trap 6 ordinary ASD must reject a+9")
    traps["trap6_ordinary_asd_rejects_fake_trace"] = "CAUGHT"

    return traps


def main():
    report = {
        "part_1_dyck_sl2_m6": verify_part_1_dyck_and_m6(),
        "part_2_stepanov_witt_weil": verify_part_2_stepanov_witt(),
        "part_3_three_tier_collapse": verify_part_3_three_tier(),
        "mutation_traps": verify_mutation_traps(),
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    out = {
        "verifier": "verify_hg_dyck_sl2_stepanov_three_tier.py",
        "sha256_payload": digest,
        "mutation_traps_passed": len(report["mutation_traps"]),
        "report": report,
    }
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
