#!/usr/bin/env python3
"""Exact arithmetic verification for:
  1. GuidedFlow carry-degree stratification at p = 5, 7 (D = 1, M = 2).
  2. Multi-level two-centre Witt rank stratified by local carry depth d_carry vs global m
     (testing naive m-independence and top-coordinate dead-weight saturation).
  3. Central-involution spinor transfer on 2T = SL_2(F_3) -> A_4 (primitive Hurwitz order
     rank 4 vs index-2 doubled rank 1, and exact F_2 duality with the 16 order-3 cosets).
  4. Rim-Milnor cyclotomic gluing Smith normal forms for Delta_{p^a}^r = (T - I)^r on
     Z[C_4], Z[C_8], Z[C_9] vs unglued cyclotomic ideal bounds ceil((r - 1) / phi(p^a)).
  5. Linear-defect constant-floor saturation vs bounded-error squeezing and tower2 lower bounds.

Pure Python standard library only. Exact integer and Fraction arithmetic
(no floating-point operations, no bare assert statements).
"""

from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact sparse F_p linear algebra and integer Smith normal form
# ---------------------------------------------------------------------------

def echelon_fp(rows: list[dict[int, int]], p: int) -> dict[int, dict[int, int]]:
    """Exact sparse-row RREF over F_p."""
    pivots: dict[int, dict[int, int]] = {}
    for row in rows:
        cur = {c: v % p for c, v in row.items() if v % p}
        while cur:
            lead = min(cur)
            if lead not in pivots:
                inv = pow(cur[lead], -1, p)
                pivots[lead] = {c: (v * inv) % p for c, v in cur.items()}
                break
            f = cur[lead]
            prow = pivots[lead]
            for c, pv in prow.items():
                nv = (cur.get(c, 0) - f * pv) % p
                if nv:
                    cur[c] = nv
                else:
                    cur.pop(c, None)
    for col in sorted(pivots, reverse=True):
        prow = pivots[col]
        for ocol in list(pivots):
            if ocol < col and col in pivots[ocol]:
                f = pivots[ocol][col]
                orow = pivots[ocol]
                for c, pv in prow.items():
                    nv = (orow.get(c, 0) - f * pv) % p
                    if nv:
                        orow[c] = nv
                    else:
                        orow.pop(c, None)
    return pivots


def nullspace_fp(pivots: dict[int, dict[int, int]], ncols: int, p: int) -> list[dict[int, int]]:
    free = [c for c in range(ncols) if c not in pivots]
    basis: list[dict[int, int]] = []
    for fc in free:
        vec = {fc: 1}
        for pc, prow in pivots.items():
            if fc in prow:
                vec[pc] = (p - prow[fc]) % p
        basis.append(vec)
    return basis


def dense_fp_rank(rows: list[list[int]], ncols: int, p: int) -> int:
    sparse = [{c: v % p for c, v in enumerate(row) if v % p} for row in rows]
    return len(echelon_fp(sparse, p))


def exact_snf_diag(mat: list[list[int]]) -> list[int]:
    """Exact integer Smith normal form invariant factors (positive divisibility chain + zeros)."""
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]

    def find_min_nonzero(k: int) -> tuple[int, int] | None:
        best: tuple[int, int, int] | None = None
        for i in range(k, m):
            for j in range(k, n):
                v = abs(A[i][j])
                if v > 0 and (best is None or v < best[0]):
                    best = (v, i, j)
        return None if best is None else (best[1], best[2])

    limit = min(m, n)
    for k in range(limit):
        while True:
            pos = find_min_nonzero(k)
            if pos is None:
                break
            pi, pj = pos
            if pi != k:
                A[k], A[pi] = A[pi], A[k]
            if pj != k:
                for row in A:
                    row[k], row[pj] = row[pj], row[k]
            if A[k][k] < 0:
                A[k] = [-x for x in A[k]]

            piv = A[k][k]
            changed = False
            for i in range(k + 1, m):
                if A[i][k] != 0:
                    q = A[i][k] // piv
                    for j in range(k, n):
                        A[i][j] -= q * A[k][j]
                    if A[i][k] != 0:
                        changed = True
            if changed:
                continue

            for j in range(k + 1, n):
                if A[k][j] != 0:
                    q = A[k][j] // piv
                    for i in range(k, m):
                        A[i][j] -= q * A[i][k]
                    if A[k][j] != 0:
                        changed = True
            if changed:
                continue

            bad_row: int | None = None
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if A[i][j] % piv != 0:
                        bad_row = i
                        break
                if bad_row is not None:
                    break
            if bad_row is not None:
                for j in range(k, n):
                    A[k][j] += A[bad_row][j]
                continue
            break

    nz = [abs(A[k][k]) for k in range(limit) if A[k][k] != 0]
    for idx in range(len(nz) - 1):
        require(nz[idx + 1] % nz[idx] == 0, f"SNF divisibility broken: {nz}")
    return nz + [0] * (limit - len(nz))


def vp(n: int, p: int) -> int:
    require(n > 0, "vp requires positive integer")
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def ceil_div(num: int, den: int) -> int:
    require(den > 0, "ceil_div requires positive denominator")
    return (num + den - 1) // den


# ---------------------------------------------------------------------------
# Part 1: GuidedFlow carry-degree stratification (p = 5, 7, D = 1, M = 2)
# ---------------------------------------------------------------------------

def choose_int(a: int, i: int) -> int:
    if i < 0 or i > a:
        return 0
    v = 1
    for j in range(i):
        v = v * (a - j) // (j + 1)
    return v


def guidedflow_monoms(p: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for w in range(2 * p + 1):
        for b in range(w // p + 1):
            out.append((w - p * b, b))
    return out


def guidedflow_matrix(p: int, translate: bool) -> list[dict[int, int]]:
    monoms = guidedflow_monoms(p)

    def carry_coeff(i: int) -> int:
        return (p - (choose_int(p, i) // p) % p) % p

    def trans_coeff(a: int, b: int, i: int) -> int:
        if b == 0:
            return choose_int(a, i) % p
        if b == 1:
            return sum(choose_int(a, i - j) * carry_coeff(j) for j in range(i + 1)) % p
        return sum(carry_coeff(i - j) * carry_coeff(j) for j in range(i + 1)) % p

    centre: list[dict[int, int]] = []
    for i in range(p - 1):
        row: dict[int, int] = {}
        for j, (a, b) in enumerate(monoms):
            if translate:
                c = trans_coeff(a, b, i)
            else:
                c = 1 if (a == i and b == 0) else 0
            if c:
                row[j] = c
        centre.append(row)

    ks = list(range(1, p))
    rows: list[dict[int, int]] = []
    for i, row in enumerate(centre):
        mult = sum(1 for k in ks if k * i < (k - 1) * p)
        for _ in range(mult):
            rows.append(dict(row))
    last = len(monoms) - 1
    for k in ks:
        c = (k * k) % p
        if c:
            rows.append({last: c})
    return rows


def check_part1_guidedflow_carry_degree() -> None:
    expected = {
        5: {
            0: (11, 4, 8, 3),
            1: (17, 4, 8, 9),
            2: (18, 5, 9, 9),
        },
        7: {
            0: (15, 6, 12, 3),
            1: (23, 6, 12, 11),
            2: (24, 7, 13, 11),
        },
    }
    for p in (5, 7):
        monoms = guidedflow_monoms(p)
        m0 = guidedflow_matrix(p, False)
        m1 = guidedflow_matrix(p, True)
        mj = m0 + m1
        for bmax in (0, 1, 2):
            cols = [idx for idx, (_, b) in enumerate(monoms) if b <= bmax]
            col_map = {old: new for new, old in enumerate(cols)}
            r0 = [{col_map[c]: v for c, v in row.items() if c in col_map} for row in m0]
            rj = [{col_map[c]: v for c, v in row.items() if c in col_map} for row in mj]
            rk0 = len(echelon_fp(r0, p))
            rkj = len(echelon_fp(rj, p))
            kerj = len(cols) - rkj
            require(
                (len(cols), rk0, rkj, kerj) == expected[p][bmax],
                f"GuidedFlow p={p} b<={bmax}: got {(len(cols), rk0, rkj, kerj)}, "
                f"expected {expected[p][bmax]}",
            )

    # Verify the exact 3 pure b=0 kernel vectors from GuidedFlow.f5PureB0Ker3
    f5_mj = guidedflow_matrix(5, False) + guidedflow_matrix(5, True)
    pure_b0 = [
        [0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ]
    b_ge1_cols = [6, 8, 10, 12, 14, 16, 17]
    for vec in pure_b0:
        require(all(vec[c] == 0 for c in b_ge1_cols), "f5PureB0Ker3 nonzero on b >= 1")
        for row in f5_mj:
            dot = sum(v * vec[c] for c, v in row.items()) % 5
            require(dot == 0, "f5PureB0Ker3 failed kernel equation")
    for idx, pcol in enumerate((9, 13, 15)):
        for row_idx in range(3):
            require(
                pure_b0[row_idx][pcol] == (1 if row_idx == idx else 0),
                "f5PureB0Ker3 identity block mismatch",
            )
    print("PART1_GUIDEDFLOW_CARRY_DEGREE: PASS (p=5: 3->9->9; p=7: 3->11->11; f5PureB0Ker3 exact)")


# ---------------------------------------------------------------------------
# Part 2: Multi-level two-centre Witt rank stratified by d_carry vs global m
# ---------------------------------------------------------------------------

Poly = dict[tuple[int, ...], int]


def padd_mod(A: Poly, B: Poly, mod: int) -> Poly:
    out = dict(A)
    for e, c in B.items():
        v = (out.get(e, 0) + c) % mod
        if v:
            out[e] = v
        else:
            out.pop(e, None)
    return out


def pmul_mod(A: Poly, B: Poly, mod: int) -> Poly:
    if not A or not B:
        return {}
    out: Poly = {}
    for e1, c1 in A.items():
        for e2, c2 in B.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            v = (out.get(e, 0) + c1 * c2) % mod
            if v:
                out[e] = v
            else:
                out.pop(e, None)
    return out


def ppow_mod(A: Poly, n: int, mod: int, nvars: int) -> Poly:
    res: Poly = {(0,) * nvars: 1}
    base = A
    e = n
    while e > 0:
        if e & 1:
            res = pmul_mod(res, base, mod)
        base = pmul_mod(base, base, mod)
        e >>= 1
    return res


def eval_witt_poly(poly: Poly, args: list[Poly], p: int, nvars: int) -> Poly:
    caches: list[dict[int, Poly]] = [{0: {(0,) * nvars: 1}} for _ in args]

    def gpow(i: int, e: int) -> Poly:
        c = caches[i]
        if e not in c:
            if e % 2 == 0:
                h = gpow(i, e // 2)
                c[e] = pmul_mod(h, h, p)
            else:
                c[e] = pmul_mod(gpow(i, e - 1), args[i], p)
        return c[e]

    out: Poly = {}
    for exp, coeff in poly.items():
        term: Poly = {(0,) * nvars: coeff % p}
        for i, e in enumerate(exp):
            if e:
                term = pmul_mod(term, gpow(i, e), p)
        out = padd_mod(out, term, p)
    return out


_WITT_CACHE: dict[tuple[int, int], tuple[list[Poly], list[Poly]]] = {}


def witt_sum_mul_polys(p: int, m: int) -> tuple[list[Poly], list[Poly]]:
    key = (p, m)
    if key in _WITT_CACHE:
        return _WITT_CACHE[key]
    nvars = 2 * (m + 1)
    gx: list[Poly] = []
    gy: list[Poly] = []
    for r in range(m + 1):
        px: Poly = {}
        py: Poly = {}
        for i in range(r + 1):
            ex = [0] * nvars
            ex[i] = p ** (r - i)
            px[tuple(ex)] = p ** i
            ey = [0] * nvars
            ey[m + 1 + i] = p ** (r - i)
            py[tuple(ey)] = p ** i
        gx.append(px)
        gy.append(py)
    sums_z: list[Poly] = []
    muls_z: list[Poly] = []
    for r in range(m + 1):
        mod_r = p ** (r + 1)
        rhs_s = padd_mod(gx[r], gy[r], mod_r)
        rhs_m = pmul_mod(gx[r], gy[r], mod_r)
        for i in range(r):
            pw_s = ppow_mod(sums_z[i], p ** (r - i), mod_r, nvars)
            pw_m = ppow_mod(muls_z[i], p ** (r - i), mod_r, nvars)
            rhs_s = padd_mod(rhs_s, {e: (-(p ** i) * c) % mod_r for e, c in pw_s.items()}, mod_r)
            rhs_m = padd_mod(rhs_m, {e: (-(p ** i) * c) % mod_r for e, c in pw_m.items()}, mod_r)
        div = p ** r
        require(all(c % div == 0 for c in rhs_s.values()), f"S_{r} not divisible by p^{r}")
        require(all(c % div == 0 for c in rhs_m.values()), f"P_{r} not divisible by p^{r}")
        sums_z.append({e: (c // div) % p for e, c in rhs_s.items() if (c // div) % p})
        muls_z.append({e: (c // div) % p for e, c in rhs_m.items() if (c // div) % p})
    _WITT_CACHE[key] = (sums_z, muls_z)
    return sums_z, muls_z


class WittRing:
    def __init__(self, p: int, m: int) -> None:
        self.p = p
        self.m = m
        self.nvars = 2 * (m + 1)
        self.sums, self.muls = witt_sum_mul_polys(p, m)
        self.one: list[Poly] = [{(0,) * self.nvars: 1}] + [{} for _ in range(m)]
        self.u: list[Poly] = [{tuple(1 if j == i else 0 for j in range(self.nvars)): 1} for i in range(m + 1)]
        self.w: list[Poly] = [{tuple(1 if j == m + 1 + i else 0 for j in range(self.nvars)): 1} for i in range(m + 1)]
        self._pow_cache: dict[int, list[Poly]] = {0: self.one, 1: self.u}

    def mul(self, A: list[Poly], B: list[Poly]) -> list[Poly]:
        args = A + B
        return [eval_witt_poly(self.muls[r], args, self.p, self.nvars) for r in range(self.m + 1)]

    def inv_u(self) -> list[Poly]:
        if -1 in self._pow_cache:
            return self._pow_cache[-1]
        p, m, nvars = self.p, self.m, self.nvars
        u0_inv: Poly = {tuple(-1 if j == 0 else 0 for j in range(nvars)): 1}
        v: list[Poly] = [u0_inv]
        for r in range(1, m + 1):
            cur = v + [{} for _ in range(m + 1 - len(v))]
            rest = eval_witt_poly(self.muls[r], self.u + cur, p, nvars)
            u0_neg_pr: Poly = {tuple(-(p ** r) if j == 0 else 0 for j in range(nvars)): p - 1}
            v.append(pmul_mod(u0_neg_pr, rest, p))
        self._pow_cache[-1] = v
        return v

    def power_u(self, k: int) -> list[Poly]:
        if k in self._pow_cache:
            return self._pow_cache[k]
        base = self.inv_u() if k < 0 else self.u
        n = -k if k < 0 else k
        res = self.one
        cur = base
        while n > 0:
            if n & 1:
                res = self.mul(res, cur)
            cur = self.mul(cur, cur)
            n >>= 1
        self._pow_cache[k] = res
        return res


def monomials_of_weight_capped(p: int, m: int, weight: int, d_carry: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(j: int, rem: int, acc: list[int]) -> None:
        if j == 0:
            out.append((rem,) + tuple(acc))
            return
        if j > d_carry:
            rec(j - 1, rem, [0] + acc)
            return
        pj = p ** j
        for a in range(rem // pj + 1):
            rec(j - 1, rem - a * pj, [a] + acc)

    rec(m, weight, [])
    return out


def translation_coords_1_plus_x(p: int, m: int) -> list[Poly]:
    sums, _ = witt_sum_mul_polys(p, m)
    coords: list[Poly] = []
    for r in range(m + 1):
        poly: Poly = {}
        for e, c in sums[r].items():
            if any(e[1:m + 1]):
                continue
            key = e[m + 1:]
            poly[key] = (poly.get(key, 0) + c) % p
        coords.append({e: c for e, c in poly.items() if c})
    return coords


def solve_witt_carry_depth(p: int, m: int, D: int, M: int, d_carry: int) -> tuple[int, int, int, int]:
    """Return (n_vars, rk_centre0, rk_joint, ker_joint) restricted to monomials supported
    on Witt coordinates x_0..x_{d_carry} inside the full length-(m + 1) two-centre system."""
    ring = WittRing(p, m)
    klist = list(range(1, p)) + list(range(-1, -p, -1))
    subs = {k: ring.mul(ring.power_u(k), ring.w) for k in klist}

    def is_bad(exp_u0: int, k: int) -> bool:
        a = D - D * k if k > 0 else D + M * (-k)
        return exp_u0 + a * (p ** m) < 0

    # Centre-0 constraints on the full ambient monomial space (so pullback from centre 1
    # tests against ALL pole conditions of the ambient length-(m + 1) ring).
    readers: dict[tuple[int, ...], list[tuple[int, int]]] = {}
    func_id = 0
    c0_basis_sub: list[dict[tuple[int, ...], int]] = []
    n_vars = 0
    rk0_sub = 0

    for w in range(M * (p ** m) + 1):
        all_monos = monomials_of_weight_capped(p, m, w, m)
        if not all_monos:
            continue
        sub_mask = [all(alpha[j] == 0 for j in range(d_carry + 1, m + 1)) for alpha in all_monos]
        sub_indices = [idx for idx, ok in enumerate(sub_mask) if ok]
        n_vars += len(sub_indices)

        idx_map: dict[tuple[int, tuple[int, ...]], int] = {}
        rows_full: list[dict[int, int]] = []
        for k in klist:
            coords = subs[k]
            caches: list[dict[int, Poly]] = [{0: {(0,) * ring.nvars: 1}} for _ in range(m + 1)]

            def gpow(i: int, e: int) -> Poly:
                c = caches[i]
                if e not in c:
                    c[e] = pmul_mod(gpow(i, e - 1), coords[i], p)
                return c[e]

            for col, alpha in enumerate(all_monos):
                img: Poly = {(0,) * ring.nvars: 1}
                for j, aj in enumerate(alpha):
                    if aj:
                        img = pmul_mod(img, gpow(j, aj), p)
                for e, coeff in img.items():
                    if is_bad(e[0], k):
                        key = (k, e)
                        if key not in idx_map:
                            idx_map[key] = len(rows_full)
                            rows_full.append({})
                        rows_full[idx_map[key]][col] = (rows_full[idx_map[key]].get(col, 0) + coeff) % p

        pivs_full = echelon_fp(rows_full, p)
        for pc in sorted(pivs_full):
            prow = pivs_full[pc]
            for col, coeff in prow.items():
                readers.setdefault(all_monos[col], []).append((func_id, coeff))
            func_id += 1

        if sub_indices:
            old_to_new = {old: new for new, old in enumerate(sub_indices)}
            rows_sub = [{old_to_new[c]: v for c, v in row.items() if c in old_to_new} for row in rows_full]
            pivs_sub = echelon_fp(rows_sub, p)
            rk0_sub += len(pivs_sub)
            for vec in nullspace_fp(pivs_sub, len(sub_indices), p):
                c0_basis_sub.append({all_monos[sub_indices[c]]: v for c, v in vec.items() if v})

    # Pull back ambient centre-0 functionals along x -> 1_W +_W x on c0_basis_sub
    tcoords = translation_coords_1_plus_x(p, m)
    supp = {a for q in c0_basis_sub for a in q}
    tcaches: list[dict[int, Poly]] = [{0: {(0,) * (m + 1): 1}} for _ in range(m + 1)]

    def tgpow(i: int, e: int) -> Poly:
        c = tcaches[i]
        if e not in c:
            c[e] = pmul_mod(tgpow(i, e - 1), tcoords[i], p)
        return c[e]

    tcache: dict[tuple[int, ...], dict[int, int]] = {}
    for alpha in supp:
        img: Poly = {(0,) * (m + 1): 1}
        for j, aj in enumerate(alpha):
            if aj:
                img = pmul_mod(img, tgpow(j, aj), p)
        row: dict[int, int] = {}
        for beta, c in img.items():
            for col, coeff in readers.get(beta, ()):
                nv = (row.get(col, 0) + c * coeff) % p
                if nv:
                    row[col] = nv
                else:
                    row.pop(col, None)
        tcache[alpha] = row

    cond_rows: dict[int, dict[int, int]] = {}
    for j_idx, q in enumerate(c0_basis_sub):
        for alpha, c in q.items():
            for cond_col, v in tcache[alpha].items():
                rdict = cond_rows.setdefault(cond_col, {})
                nv = (rdict.get(j_idx, 0) + c * v) % p
                if nv:
                    rdict[j_idx] = nv
                else:
                    rdict.pop(j_idx, None)
    pivs2 = echelon_fp(list(cond_rows.values()), p)
    ker_joint = len(c0_basis_sub) - len(pivs2)
    rk_joint = n_vars - ker_joint
    return n_vars, rk0_sub, rk_joint, ker_joint


def check_part2_multilevel_d_carry_vs_m() -> None:
    expected = {
        (3, 1, 1, 2, 0): (7, 2, 4, 3),
        (3, 1, 1, 2, 1): (12, 3, 5, 7),
        (3, 2, 1, 2, 0): (19, 5, 10, 9),
        (3, 2, 1, 2, 1): (70, 18, 28, 42),
        (3, 2, 1, 2, 2): (93, 41, 51, 42),
        (5, 1, 1, 2, 0): (11, 4, 8, 3),
        (5, 1, 1, 2, 1): (18, 5, 9, 9),
        (5, 2, 1, 2, 0): (51, 19, 38, 13),
        (5, 2, 1, 2, 1): (286, 91, 149, 137),
        (5, 2, 1, 2, 2): (368, 173, 231, 137),
        (5, 1, 2, 3, 0): (16, 8, 16, 0),
        (5, 1, 2, 3, 1): (34, 13, 25, 9),
        (5, 2, 2, 3, 0): (76, 38, 76, 0),
        (5, 2, 2, 3, 1): (616, 243, 453, 163),
        (5, 2, 2, 3, 2): (984, 543, 820, 164),
        (7, 1, 1, 2, 0): (15, 6, 12, 3),
        (7, 1, 1, 2, 1): (24, 7, 13, 11),
        (7, 2, 1, 2, 0): (99, 41, 82, 17),
        (7, 2, 1, 2, 1): (750, 254, 420, 330),
        (7, 2, 1, 2, 2): (955, 459, 625, 330),
    }
    got: dict[tuple[int, int, int, int, int], tuple[int, int, int, int]] = {}
    for key, exp_val in expected.items():
        res = solve_witt_carry_depth(*key)
        got[key] = res
        require(res == exp_val, f"Witt carry depth {key}: got {res}, expected {exp_val}")

    # Verify refutation of naive m-independence at fixed d_carry <= 1:
    require(got[(3, 2, 1, 2, 1)][3] > got[(3, 1, 1, 2, 1)][3], "p=3 d_carry<=1 must scale with m")
    require(got[(5, 2, 1, 2, 1)][3] > got[(5, 1, 1, 2, 1)][3], "p=5 d_carry<=1 must scale with m")
    require(got[(7, 2, 1, 2, 1)][3] > got[(7, 1, 1, 2, 1)][3], "p=7 d_carry<=1 must scale with m")

    # Verify top-coordinate dead-weight saturation at D = 1, M = 2 (+0 kerJ when adding x_2):
    for p in (3, 5, 7):
        n1, rk0_1, _, ker1 = got[(p, 2, 1, 2, 1)]
        n2, rk0_2, _, ker2 = got[(p, 2, 1, 2, 2)]
        require(ker2 == ker1, f"top-coordinate x_2 changed kerJ at p={p}, D=1, M=2")
        require(rk0_2 - rk0_1 == n2 - n1, f"top-coordinate x_2 not pure centre-0 dead weight at p={p}")

    # Verify normalized kernel density stability at p=5, D=2, M=3, d_carry<=1:
    d_m1 = Fraction(got[(5, 1, 2, 3, 1)][3], got[(5, 1, 2, 3, 1)][0])  # 9 / 34
    d_m2 = Fraction(got[(5, 2, 2, 3, 1)][3], got[(5, 2, 2, 3, 1)][0])  # 163 / 616
    require(abs(d_m1 - d_m2) < Fraction(1, 5000), f"density drift too large: {d_m1} vs {d_m2}")
    # And adding x_2 at p=5, D=2, M=3 adds +1 kerJ out of +368 variables (pure Frobenius lift):
    require(got[(5, 2, 2, 3, 2)][3] - got[(5, 2, 2, 3, 1)][3] == 1, "expected +1 kerJ at p=5 D=2 M=3")

    print(
        f"PART2_MULTILEVEL_CARRY_DEPTH: PASS "
        f"(naive m-indep refuted: p=5 9->137, p=7 11->330; "
        f"top-coord dead weight +0/23, +0/82, +0/205; D=2,M=3 density {d_m1} vs {d_m2})"
    )


# ---------------------------------------------------------------------------
# Part 3: Central-involution spinor transfer on 2T = SL_2(F_3) -> A_4 (4 == 4)
# ---------------------------------------------------------------------------

def mm3(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a, b, c, d = x
    e, f, g, h = y
    return ((a * e + b * g) % 3, (a * f + b * h) % 3, (c * e + d * g) % 3, (c * f + d * h) % 3)


def hmul(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a, b, c, d = p
    e, f, g, h = q
    return (
        (a * e - b * f - c * g - d * h) // 2,
        (a * f + b * e + c * h - d * g) // 2,
        (a * g - b * h + c * e + d * f) // 2,
        (a * h + b * g - c * f + d * e) // 2,
    )


def check_part3_2t_a4_spinor_transfer() -> None:
    sl2 = [
        (a, b, c, d)
        for a in range(3)
        for b in range(3)
        for c in range(3)
        for d in range(3)
        if (a * d - b * c) % 3 == 1
    ]
    require(len(sl2) == 24, "SL_2(F_3) size != 24")
    mat_i = (1, 0, 0, 1)
    mat_z = (2, 0, 0, 2)
    iso: dict[tuple[int, int, int, int], tuple[int, int, int, int]] = {
        mat_i: (2, 0, 0, 0),
        (0, 2, 1, 0): (0, 2, 0, 0),
        (1, 1, 1, 2): (0, 0, 2, 0),
        (1, 0, 2, 1): (-1, -1, 1, 1),
    }
    changed = True
    while changed:
        changed = False
        for g, hg in list(iso.items()):
            for h, hh in list(iso.items()):
                gh = mm3(g, h)
                hgh = hmul(hg, hh)
                if gh not in iso:
                    iso[gh] = hgh
                    changed = True
                else:
                    require(iso[gh] == hgh, f"homomorphism mismatch at {g} * {h}")
    require(len(iso) == 24 and len(set(iso.values())) == 24, "SL_2(F_3) -> Hurwitz_24 not bijective")

    # Canonical A_4 representatives
    a4_reps: list[tuple[int, int, int, int]] = []
    rep_idx: dict[tuple[int, int, int, int], int] = {}
    for g in sl2:
        ng = mm3(mat_z, g)
        rep = g if sl2.index(g) < sl2.index(ng) else ng
        if rep not in rep_idx:
            rep_idx[rep] = len(a4_reps)
            a4_reps.append(rep)
    require(len(a4_reps) == 12, "|A_4| != 12")

    def cidx(g: tuple[int, int, int, int]) -> int:
        ng = mm3(mat_z, g)
        return rep_idx[g if sl2.index(g) < sl2.index(ng) else ng]

    # Primitive Hurwitz order Z-basis mod 2 vs doubled coordinates mod 2
    prim_rows: list[list[int]] = [[], [], [], []]
    dbl_rows: list[list[int]] = [[], [], [], []]
    for g in a4_reps:
        v0, v1, v2, v3 = iso[g]
        require((v0 - v3) % 2 == 0 and (v1 - v3) % 2 == 0 and (v2 - v3) % 2 == 0, "non-integral Hurwitz")
        prim = ((v0 - v3) // 2, (v1 - v3) // 2, (v2 - v3) // 2, v3)
        for r in range(4):
            prim_rows[r].append(prim[r] % 2)
            dbl_rows[r].append(iso[g][r] % 2)

    rk_prim = dense_fp_rank(prim_rows, 12, 2)
    rk_dbl = dense_fp_rank(dbl_rows, 12, 2)
    require(rk_prim == 4, f"primitive Hurwitz F_2 rank != 4 (got {rk_prim})")
    require(rk_dbl == 1, f"doubled Hurwitz F_2 rank != 1 (got {rk_dbl})")

    # All projected order-3 coset indicators in A_4
    ord3 = [g for g in sl2 if g != mat_i and mm3(mm3(g, g), g) == mat_i]
    sub3 = {frozenset([mat_i, g, mm3(g, g)]) for g in ord3}
    require(len(sub3) == 4, "expected 4 order-3 subgroups")
    cosets = sorted({tuple(sorted({cidx(mm3(x, s)) for s in H})) for H in sub3 for x in sl2})
    require(len(cosets) == 16, "expected 16 projected order-3 cosets")

    coset_rows = [[1 if j in c else 0 for j in range(12)] for c in cosets]
    rk_cosets = dense_fp_rank(coset_rows, 12, 2)
    require(rk_cosets == 8, f"projected order-3 coset rank != 8 (got {rk_cosets})")
    require(12 - rk_cosets == rk_prim == 4, "corank != primitive Hurwitz rank")

    # Exact F_2 orthogonality across all 4 rows x 16 cosets
    for r in range(4):
        for c in cosets:
            require(sum(prim_rows[r][idx] for idx in c) % 2 == 0, f"orthogonality fail r={r}, c={c}")

    print(
        "PART3_2T_A4_SPINOR_TRANSFER: PASS "
        "(SL_2(F_3)~=Hurwitz_24 on 576 pairs; prim rank=4 vs doubled rank=1; "
        "16 order-3 cosets rank=8, corank=4 == 4, exact F_2 orthogonality)"
    )


# ---------------------------------------------------------------------------
# Part 4: Rim-Milnor cyclotomic gluing SNF on Z[C_{p^a}] vs unglued bounds
# ---------------------------------------------------------------------------

def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def delta_pow(n: int, r: int) -> list[list[int]]:
    delta = [
        [(1 if j == (i + 1) % n else 0) - (1 if j == i else 0) for j in range(n)]
        for i in range(n)
    ]
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(r):
        res = mat_mul_int(res, delta)
    return res


def check_part4_rim_milnor_snf() -> None:
    # Check C_4 (p=2, a=2), C_8 (p=2, a=3), C_9 (p=3, a=2) for r = 1..5
    cases = [
        (2, 2, 4, 2),   # p, a, N=p^a, phi(N)
        (2, 3, 8, 4),
        (3, 2, 9, 6),
    ]
    top_map: dict[tuple[int, int], int] = {}
    for p, a, N, phi_n in cases:
        for r in range(1, 6):
            diag = exact_snf_diag(delta_pow(N, r))
            require(diag[-1] == 0, f"Delta_{N}^{r} must have rank N - 1")
            nz = diag[:-1]
            require(all(d > 0 for d in nz), f"Delta_{N}^{r} unexpected zero entry")
            sum_vp = sum(vp(d, p) for d in nz)
            require(sum_vp == (r - 1) * a, f"C_{N} r={r}: sum v_p={sum_vp} != {(r - 1) * a}")
            top_vp = vp(nz[-1], p)
            unglued = 0 if r == 1 else ceil_div(r - 1, phi_n)
            if r >= 2:
                require(
                    top_vp - unglued >= a - 1,
                    f"C_{N} r={r}: gluing jump {top_vp - unglued} < {a - 1}",
                )
            top_map[(N, r)] = nz[-1]

    # Exact cross-seam milestones matching CyclotomicGluing.lean & S5HermitianUnitCerts.lean
    require(top_map[(4, 2)] == 4, "C_4 r=2 top factor != 4 (d_2 = 2 OFF)")
    require(top_map[(8, 2)] == 8, "C_8 r=2 top factor != 8 (d_2 = 3 ON)")
    require(top_map[(8, 4)] == 32, "C_8 r=4 top factor != 32")
    require(top_map[(8, 2)] * top_map[(8, 4)] == 256, "8 * 32 != 2^8 Brauer floor")
    require(top_map[(9, 2)] == 9, "C_9 r=2 top factor != 9")
    require(top_map[(9, 4)] == 27, "C_9 r=4 top factor != 27 (3^3 Brauer floor)")

    print(
        "PART4_RIM_MILNOR_SNF: PASS "
        "(C_4, C_8, C_9 r=1..5: sum v_p = (r-1)*a; "
        "C_4 r=2 top=4 OFF -> C_8 r=2 top=8 ON (+2 jump); C_9 r=4 top=27)"
    )


# ---------------------------------------------------------------------------
# Part 5: Linear-defect constant-floor saturation & tower2 sequential cutoffs
# ---------------------------------------------------------------------------

def tower2(m: int) -> int:
    v = 1
    for _ in range(m):
        v = 1 << v
    return v


def check_part5_saturation_and_tower() -> None:
    # Linear error W >= c0 * p * W' - k_err * p leaves floor k_err / c0 > 0 for ALL p
    for c_num, c_den, k_err in ((1, 3, 1), (2, 5, 1), (1, 1, 2)):
        c0 = Fraction(c_num, c_den)
        floor_w = Fraction(k_err, 1) / c0
        for p in (1, 2, 10, 1000, 1000000):
            require(c0 * p * floor_w - k_err * p == 0, "linear-error floor must saturate identically")

    # Bounded error E0 drives W' < 1 / N at finite p0 = c_den * N * (A + E0) + 1
    for c_num, c_den, A, E0, N in ((1, 3, 2, 5, 10), (2, 7, 0, 4, 100)):
        c0 = Fraction(c_num, c_den)
        p0 = c_den * N * (A + E0) + 1
        upper = Fraction(A + E0, 1) / (c0 * p0)
        require(upper < Fraction(1, N), f"bounded-error squeeze failed: {upper} >= 1/{N}")

    # Tower2 exact values matching TowerObstruction.lean
    require([tower2(m) for m in range(5)] == [1, 2, 4, 16, 65536], "tower2 mismatch")
    print("PART5_SATURATION_AND_TOWER: PASS (linear-defect floor exact vs bounded squeeze; tower2(4)=65536)")


def main() -> None:
    check_part1_guidedflow_carry_degree()
    check_part2_multilevel_d_carry_vs_m()
    check_part3_2t_a4_spinor_transfer()
    check_part4_rim_milnor_snf()
    check_part5_saturation_and_tower()
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
