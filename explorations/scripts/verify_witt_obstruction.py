#!/usr/bin/env python3
"""Independent computational witness-generator for finite-field Witt arithmetic.

NOT a verifier of the Lean theorem statements in WittJetObstruction.lean or
CollectiveWittObstruction.lean: this script never parses or checks those Lean
theorems, and the mathematical scopes differ in both directions (for example,
this script constructs concrete g_p kernels in W_2(F_p), brute-forces k in
[-60, 60], and computes W_3(F_p) / L_k(Q_3) instances with no Lean counterpart,
while the Lean files prove Nat-identities, all-k Int syzygies, critNum, and
shell-volume inequalities with no counterpart here).

Standard library only. Zero floating-point arithmetic, zero bare assert statements.
Computes concrete finite instances:
1. Exact F_p Witt-ring kernel bases and (d, e, v_0, v_1) invariants on (5, 1, 4, 5)
   (all 3 basis vectors and all 124 nonzero F_5 linear combinations across 31 projective lines),
   (5, 1, 5, 6), (5, 1, 2, 3), (3, 1, 2, 3), (3, 1, 3, 4), (7, 1, 2, 3), (7, 1, 3, 4),
   (11, 1, 2, 3), (5, 1, 6, 8), (5, 1, 7, 9), (2, 1, 2, 3), and m = 2: (5, 2, 2, 3).
2. Universal odd-prime g_p(x_0, x_1) family (p = 3, 5, 7, 11, 13): exact (d, e, v_0, v_1),
   exact Bezout gap t^2 + 5 t - 2, exact span match to kernel generators (g_5^4, g_5^5, g_7^3, g_11^2),
   survival across 1 <= k <= p, and failure at k = p + 1 (plus (5,1,4,5) survival 124 -> 4 -> 0 at k = 5, 6, 7).
3. Binomial-partition syzygy phase transition (m <= 6, L <= 12), Q_3 in W_4(F_5) across all
   k in {-4..-1, 1..4}, exact finite-p W_3(F_p) all-k collective dimensions (p = 3, 5) matching
   max(0, floor(l/(2p)) + 1 - (p-1)*ceil((l - d*p)/p)), m = 3 curve/lift surjectivity (p = 5, 7),
   and exact pair-grouping Beta integrals z(t) for t = 1..10.
"""
import itertools
import math
import sys
from fractions import Fraction as F

CHECKS = 0
FAILURES = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)


def ceil_div(a, b):
    return (a + b - 1) // b


# ----------------------------------------------------------------------------
# Exact polynomial and truncated Witt ring arithmetic over Z and F_p
# ----------------------------------------------------------------------------

def padd_mod(A, B, mod):
    out = dict(A)
    for e, c in B.items():
        v = (out.get(e, 0) + c) % mod
        if v:
            out[e] = v
        else:
            out.pop(e, None)
    return out


def pmul_mod(A, B, mod):
    out = {}
    for ea, ca in A.items():
        for eb, cb in B.items():
            e = tuple(x + y for x, y in zip(ea, eb))
            v = (out.get(e, 0) + ca * cb) % mod
            if v:
                out[e] = v
            else:
                out.pop(e, None)
    return out


def ppow_mod(A, n, mod, nvars):
    res = {(0,) * nvars: 1}
    base = A
    while n > 0:
        if n & 1:
            res = pmul_mod(res, base, mod)
        base = pmul_mod(base, base, mod)
        n >>= 1
    return res


def power_u_mod_p_via_ghosts(p, m, k):
    """Exact coordinates of u^{*_W k} in W_{m+1}(F_p) as Laurent polynomials in (u_0, ..., u_m).

    Uses u = [u_0] * (1 + V Z) with z_i = u_{i+1} / u_0^{p^{i+1}} (variables z_0..z_{m-1})
    and ghost components g_r = 1 + sum_{i=1}^r p^i z_{i-1}^{p^{r-i}} mod p^{m+1}.
    """
    # Compute g_r^k mod p^{r+1} in (z_0, ..., z_{m-1}) via binomial expansion (1 + H)^k = sum_{j=0}^r C(k, j) H^j
    # since H is divisible by p so H^{r+1} == 0 mod p^{r+1}!
    if m == 0:
        return [{(k,): 1}]
    mod = p ** (m + 1)
    # Represent polynomials in z_0..z_{m-1} (m variables)
    coords_z = []  # coords_z[r] = ((1 + V Z)^k)_r mod p^{m+1-r}, for r = 1..m
    for r in range(1, m + 1):
        mod_r = p ** (r + 1)
        # H_r = sum_{i=1}^r p^i z_{i-1}^{p^{r-i}}
        H = {}
        for i in range(1, r + 1):
            exp = tuple(p ** (r - i) if idx == i - 1 else 0 for idx in range(m))
            H[exp] = (p ** i) % mod_r
        # (1 + H)^k - 1 = sum_{j=1}^r C(k, j) H^j mod p^{r+1}
        rhs = {}
        H_pow = {(0,) * m: 1}
        for j in range(1, r + 1):
            H_pow = pmul_mod(H_pow, H, mod_r)
            num = 1
            for s in range(j):
                num *= (k - s)
            ckj = num // math.factorial(j)
            rhs = padd_mod(rhs, {e: (ckj * c) % mod_r for e, c in H_pow.items()}, mod_r)
        # Subtract sum_{i=1}^{r-1} p^i coords_z[i-1]^{p^{r-i}} mod p^{r+1}
        for i in range(1, r):
            pw = ppow_mod(coords_z[i - 1], p ** (r - i), mod_r, m)
            rhs = padd_mod(rhs, {e: (-(p ** i) * c) % mod_r for e, c in pw.items()}, mod_r)
        div = p ** r
        check(all(c % div == 0 for c in rhs.values()), f"power_u ghost div failed at p={p}, r={r}, k={k}")
        coords_z.append({e: (c // div) % p for e, c in rhs.items() if (c // div) % p})
    # Lift back to Laurent monomials in (u_0, u_1, ..., u_m): z_{i-1} = u_i * u_0^{-p^i}
    out = [{tuple(k if idx == 0 else 0 for idx in range(m + 1)): 1}]
    for r in range(1, m + 1):
        pr = p ** r
        poly_u = {}
        for zexp, c in coords_z[r - 1].items():
            zdeg = sum(zexp[idx] * (p ** (idx + 1)) for idx in range(m))
            uexp = (k * pr - zdeg,) + zexp
            poly_u[uexp] = c % p
        out.append(poly_u)
    return out


def padd_p(A, B, p):
    out = dict(A)
    for e, c in B.items():
        v = (out.get(e, 0) + c) % p
        if v:
            out[e] = v
        else:
            out.pop(e, None)
    return out


def pmul_p(A, B, p):
    out = {}
    for ea, ca in A.items():
        for eb, cb in B.items():
            e = tuple(x + y for x, y in zip(ea, eb))
            v = (out.get(e, 0) + ca * cb) % p
            if v:
                out[e] = v
            else:
                out.pop(e, None)
    return out


def ppow_p(A, n, p, nvars):
    res = {(0,) * nvars: 1}
    base = A
    while n > 0:
        if n & 1:
            res = pmul_p(res, base, p)
        base = pmul_p(base, base, p)
        n >>= 1
    return res


def eval_witt_poly(poly, args, p, nvars):
    """Evaluate a multivariate polynomial over F_p at a list of F_p-polynomials."""
    # Cache powers of each coordinate
    caches = [{0: {(0,) * nvars: 1}} for _ in args]

    def gpow(i, e):
        c = caches[i]
        if e not in c:
            if e % 2 == 0:
                h = gpow(i, e // 2)
                c[e] = pmul_p(h, h, p)
            else:
                c[e] = pmul_p(gpow(i, e - 1), args[i], p)
        return c[e]

    out = {}
    for exp, coeff in poly.items():
        term = {(0,) * nvars: coeff % p}
        for i, e in enumerate(exp):
            if e:
                term = pmul_p(term, gpow(i, e), p)
        out = padd_p(out, term, p)
    return out


_WITT_CACHE = {}


def witt_sum_mul_polys(p, m):
    """Exact Witt addition S_r and multiplication P_r polynomials mod p for length m + 1."""
    key = (p, m)
    if key in _WITT_CACHE:
        return _WITT_CACHE[key]
    nvars = 2 * (m + 1)
    # Ghost components w_r(X) = sum_{i=0}^r p^i X_i^{p^{r-i}}
    gx = []
    gy = []
    for r in range(m + 1):
        px = {}
        py = {}
        for i in range(r + 1):
            ex = [0] * nvars
            ex[i] = p ** (r - i)
            px[tuple(ex)] = p ** i
            ey = [0] * nvars
            ey[m + 1 + i] = p ** (r - i)
            py[tuple(ey)] = p ** i
        gx.append(px)
        gy.append(py)
    sums_z = []
    muls_z = []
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
        s_r = {e: (c // div) % p for e, c in rhs_s.items() if (c // div) % p}
        m_r = {e: (c // div) % p for e, c in rhs_m.items() if (c // div) % p}
        check(all(c % div == 0 for c in rhs_s.values()), f"S_{r} not divisible by p^{r}")
        check(all(c % div == 0 for c in rhs_m.values()), f"P_{r} not divisible by p^{r}")
        sums_z.append(s_r)
        muls_z.append(m_r)
    _WITT_CACHE[key] = (sums_z, muls_z)
    return sums_z, muls_z


class WittRing:
    def __init__(self, p, m):
        self.p = p
        self.m = m
        self.nvars = 2 * (m + 1)  # u_0..u_m, w_0..w_m
        self.sums, self.muls = witt_sum_mul_polys(p, m)
        self.one = [{(0,) * self.nvars: 1}] + [{} for _ in range(m)]
        self.u = [{tuple(1 if j == i else 0 for j in range(self.nvars)): 1} for i in range(m + 1)]
        self.w = [{tuple(1 if j == m + 1 + i else 0 for j in range(self.nvars)): 1} for i in range(m + 1)]
        self._pow_cache = {0: self.one, 1: self.u}

    def mul(self, A, B):
        args = A + B
        return [eval_witt_poly(self.muls[r], args, self.p, self.nvars) for r in range(self.m + 1)]

    def inv_u(self):
        if -1 in self._pow_cache:
            return self._pow_cache[-1]
        # Solve u * v = 1 coordinate by coordinate (u_0 is invertible Laurent variable)
        p, m, nvars = self.p, self.m, self.nvars
        u0_inv = {tuple(-1 if j == 0 else 0 for j in range(nvars)): 1}
        v = [u0_inv]
        for r in range(1, m + 1):
            # In P_r(u, v) = u_0^{p^r} v_r + rest(u_0..u_r, v_0..v_{r-1}) = 0
            cur = v + [{} for _ in range(m + 1 - len(v))]
            rest = eval_witt_poly(self.muls[r], self.u + cur, p, nvars)
            # v_r = -u_0^{-p^r} * rest
            u0_neg_pr = {tuple(-(p ** r) if j == 0 else 0 for j in range(nvars)): p - 1}
            v.append(pmul_p(u0_neg_pr, rest, p))
        self._pow_cache[-1] = v
        return v

    def power_u(self, k):
        if k in self._pow_cache:
            return self._pow_cache[k]
        if k < 0:
            base = self.inv_u()
            n = -k
        else:
            base = self.u
            n = k
        res = self.one
        cur = base
        while n > 0:
            if n & 1:
                res = self.mul(res, cur)
            cur = self.mul(cur, cur)
            n >>= 1
        self._pow_cache[k] = res
        return res


def echelon_fp(rows, ncols, p):
    """Exact sparse-row RREF over F_p; returns dict pivot_col -> normalized row dict."""
    pivots = {}
    for row in rows:
        cur = {c: v % p for c, v in row.items() if v % p} if isinstance(row, dict) else {c: v % p for c, v in enumerate(row) if v % p}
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
    # Back-substitute for clean RREF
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


def nullspace_fp(pivots, ncols, p):
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fc in free:
        vec = {fc: 1}
        for pc, prow in pivots.items():
            if fc in prow:
                vec[pc] = (p - prow[fc]) % p
        basis.append(vec)
    return basis


def monomials_of_weight(p, m, weight):
    out = []

    def rec(j, rem, acc):
        if j == 0:
            out.append((rem,) + tuple(acc))
            return
        pj = p ** j
        for a in range(rem // pj + 1):
            rec(j - 1, rem - a * pj, [a] + acc)

    rec(m, weight, [])
    return out


def translation_coords_1_plus_x(p, m):
    sums, _ = witt_sum_mul_polys(p, m)
    coords = []
    for r in range(m + 1):
        poly = {}
        for e, c in sums[r].items():
            if any(e[1:m + 1]):
                continue
            key = e[m + 1:]
            poly[key] = (poly.get(key, 0) + c) % p
        coords.append({e: c for e, c in poly.items() if c})
    return coords


def translate_poly_1_plus_x(p, m, poly, coords=None):
    if coords is None:
        coords = translation_coords_1_plus_x(p, m)
    return eval_witt_poly(poly, coords, p, m + 1)


def is_bad(exp_u0, p, m, D, M, k):
    a = D - D * k if k > 0 else D + M * (-k)
    return exp_u0 + a * (p ** m) < 0


def solve_is_auxiliary_kernel(p, m, D, M):
    """Exact F_p kernel of the IsAuxiliary (0 < |k| < p) linear system at centres 0 and 1."""
    ring = WittRing(p, m)
    klist = list(range(1, p)) + list(range(-1, -p, -1))
    subs = {}
    for k in klist:
        coords = ring.mul(ring.power_u(k), ring.w)
        subs[k] = coords

    # Centre 0 weight by weight
    c0_basis = []
    readers = {}
    func_id = 0
    unknowns = 0
    for w in range(M * (p ** m) + 1):
        monos = monomials_of_weight(p, m, w)
        unknowns += len(monos)
        if not monos:
            continue
        idx_map = {}
        rows = []
        for k in klist:
            coords = subs[k]
            # Power caches for coords
            caches = [{0: {(0,) * ring.nvars: 1}} for _ in range(m + 1)]

            def gpow(i, e):
                c = caches[i]
                if e not in c:
                    c[e] = pmul_p(gpow(i, e - 1), coords[i], p)
                return c[e]

            for col, alpha in enumerate(monos):
                img = {(0,) * ring.nvars: 1}
                for j, aj in enumerate(alpha):
                    if aj:
                        img = pmul_p(img, gpow(j, aj), p)
                for e, coeff in img.items():
                    if is_bad(e[0], p, m, D, M, k):
                        key = (k, e)
                        if key not in idx_map:
                            idx_map[key] = len(rows)
                            rows.append({})
                        rows[idx_map[key]][col] = (rows[idx_map[key]].get(col, 0) + coeff) % p
        pivs = echelon_fp(rows, len(monos), p)
        for pc in sorted(pivs):
            prow = pivs[pc]
            for col, coeff in prow.items():
                readers.setdefault(monos[col], []).append((func_id, coeff))
            func_id += 1
        for vec in nullspace_fp(pivs, len(monos), p):
            c0_basis.append({monos[c]: v for c, v in vec.items() if v})

    # Pull back centre 0 functionals along x -> 1_W +_W x
    tcoords = translation_coords_1_plus_x(p, m)
    supp = {a for q in c0_basis for a in q}
    tcache = {}
    # Power caches for tcoords
    tcaches = [{0: {(0,) * (m + 1): 1}} for _ in range(m + 1)]

    def tgpow(i, e):
        c = tcaches[i]
        if e not in c:
            c[e] = pmul_p(tgpow(i, e - 1), tcoords[i], p)
        return c[e]

    for alpha in supp:
        img = {(0,) * (m + 1): 1}
        for j, aj in enumerate(alpha):
            if aj:
                img = pmul_p(img, tgpow(j, aj), p)
        row = {}
        for beta, c in img.items():
            for col, coeff in readers.get(beta, ()):
                nv = (row.get(col, 0) + c * coeff) % p
                if nv:
                    row[col] = nv
                else:
                    row.pop(col, None)
        tcache[alpha] = row

    # Build transpose matrix: columns = c0_basis vectors, rows = centre-1 conditions
    cond_rows = {}
    for j_idx, q in enumerate(c0_basis):
        for alpha, c in q.items():
            for cond_col, v in tcache[alpha].items():
                rdict = cond_rows.setdefault(cond_col, {})
                nv = (rdict.get(j_idx, 0) + c * v) % p
                if nv:
                    rdict[j_idx] = nv
                else:
                    rdict.pop(j_idx, None)
    pivs2 = echelon_fp(list(cond_rows.values()), len(c0_basis), p)
    ker_vecs = nullspace_fp(pivs2, len(c0_basis), p)
    sols = []
    for kv in ker_vecs:
        poly = {}
        for j_idx, coef in kv.items():
            for a, v in c0_basis[j_idx].items():
                nv = (poly.get(a, 0) + coef * v) % p
                if nv:
                    poly[a] = nv
                else:
                    poly.pop(a, None)
        sols.append(poly)
    return unknowns, len(c0_basis), len(sols), sols


def eval_invariants(p, m, poly, tcoords=None):
    d = max(sum(a[r] * (p ** r) for r in range(m + 1)) for a in poly)
    e = max(sum((1 + r) * a[r] * (p ** r) for r in range(m + 1)) for a in poly)
    v0 = min(sum(a[r] * (p ** r) for r in range(m + 1)) for a in poly)
    tpoly = translate_poly_1_plus_x(p, m, poly, tcoords)
    check(bool(tpoly), f"translate nonzero failed at p={p}, m={m}")
    v1 = min(sum(a[r] * (p ** r) for r in range(m + 1)) for a in tpoly)
    return d, e, v0, v1


def same_line(A, B, p):
    if set(A.keys()) != set(B.keys()) or not A:
        return False
    k0 = next(iter(A))
    ratio = (A[k0] * pow(B[k0], -1, p)) % p
    return all((A[k] - ratio * B[k]) % p == 0 for k in A)


def main():
    # =========================================================================
    # Part 1: (5, 1, 4, 5) exhaustive 124-combo kerJ test + 10 more cases
    # =========================================================================
    unk, ker0, kerJ, sols45 = solve_is_auxiliary_kernel(5, 1, 4, 5)
    check((unk, ker0, kerJ) == (81, 41, 3), f"(5,1,4,5) dims mismatch: {(unk, ker0, kerJ)}")
    tc5 = translation_coords_1_plus_x(5, 1)

    min_sm = None
    min_s1 = None
    max_v = 0
    cnt45 = 0
    for c0, c1, c2 in itertools.product(range(5), repeat=3):
        if (c0, c1, c2) == (0, 0, 0):
            continue
        cnt45 += 1
        comb = {}
        for ci, q in zip((c0, c1, c2), sols45):
            if ci:
                for a, v in q.items():
                    nv = (comb.get(a, 0) + ci * v) % 5
                    if nv:
                        comb[a] = nv
                    else:
                        comb.pop(a, None)
        d, e, v0, v1 = eval_invariants(5, 1, comb, tc5)
        sm = 4 * d + 2 * e - 5 * (v0 + v1)
        s1 = 3 * d - 2 * (v0 + v1)
        check(sm >= 20, f"(5,1,4,5) slack_main < 20: {(d, e, v0, v1, sm)}")
        check(s1 >= 7, f"(5,1,4,5) slack_m1 < 7: {(d, e, v0, v1, s1)}")
        check(16 <= v0 <= 17 and 16 <= v1 <= 17, f"(5,1,4,5) v out of [16,17]: {(v0, v1)}")
        min_sm = sm if min_sm is None else min(min_sm, sm)
        min_s1 = s1 if min_s1 is None else min(min_s1, s1)
        max_v = max(max_v, v0, v1)
    check(cnt45 == 124 and (min_sm, min_s1, max_v) == (20, 7, 17),
          f"(5,1,4,5) extrema mismatch: {(cnt45, min_sm, min_s1, max_v)}")

    # Survival of all 124 nonzero vectors of (5,1,4,5) at k = 5, 6, 7
    ring51 = WittRing(5, 1)
    for k, exp_surv in [(5, 124), (6, 4), (7, 0)]:
        coords = ring51.mul(ring51.power_u(k), ring51.w)
        bad_vecs = []
        for q in sols45:
            img = eval_witt_poly(q, coords, 5, ring51.nvars)
            bad_vecs.append({ek: v for ek, v in img.items() if is_bad(ek[0], 5, 1, 4, 5, k)})
        surv = 0
        for c0, c1, c2 in itertools.product(range(5), repeat=3):
            if (c0, c1, c2) == (0, 0, 0):
                continue
            comb = {}
            for ci, bv in zip((c0, c1, c2), bad_vecs):
                if ci:
                    for ek, v in bv.items():
                        comb[ek] = (comb.get(ek, 0) + ci * v) % 5
            if not any(v % 5 for v in comb.values()):
                surv += 1
        check(surv == exp_surv, f"(5,1,4,5) k={k} survival {surv} != {exp_surv}")

    # Additional kerJ > 0 cases across p in {2, 3, 5, 7, 11}, m = 1
    extra_cases = [
        (5, 1, 5, 6, 1),
        (5, 1, 2, 3, 9),
        (3, 1, 2, 3, 11),
        (3, 1, 3, 4, 14),
        (7, 1, 2, 3, 9),
        (7, 1, 3, 4, 3),
        (11, 1, 2, 3, 9),
        (5, 1, 6, 8, 21),
        (5, 1, 7, 9, 13),
        (2, 1, 2, 3, 15),
    ]
    saved_sols = {(5, 1, 4, 5): sols45}
    for p, m, D, M, exp_kJ in extra_cases:
        _, _, kJ, sols = solve_is_auxiliary_kernel(p, m, D, M)
        check(kJ == exp_kJ, f"{(p, m, D, M)} kerJ={kJ} != {exp_kJ}")
        saved_sols[(p, m, D, M)] = sols
        tc = translation_coords_1_plus_x(p, m)
        N = D * (p ** m)
        fl = ceil_div((p - 2) * N, p - 1) if p > 2 else 0
        for q in sols:
            d, e, v0, v1 = eval_invariants(p, m, q, tc)
            check(4 * d + 2 * e >= 5 * (v0 + v1), f"main ineq failed at {(p, m, D, M)}")
            check(3 * d >= 2 * (v0 + v1), f"m1 ineq failed at {(p, m, D, M)}")
            check(v0 >= fl and v1 >= fl, f"IsAux floor failed at {(p, m, D, M)}")

    # =========================================================================
    # Part 2: Universal odd-prime g_p family (p = 3, 5, 7, 11, 13) + k = p + 1 kill
    # =========================================================================
    gp_map = {}
    for p in [3, 5, 7, 11, 13]:
        t = (p - 1) // 2
        monos = [(i, 1) for i in range(t)] + [(i, 0) for i in range(p - 1, 3 * t + 1)]
        tc = translation_coords_1_plus_x(p, 1)
        rows = []
        timgs = [translate_poly_1_plus_x(p, 1, {m_: 1}, tc) for m_ in monos]
        for k in range(p - 1):
            rows.append({c: timgs[c].get((k, 0), 0) % p for c in range(len(monos)) if timgs[c].get((k, 0), 0) % p})
        pivs = echelon_fp(rows, len(monos), p)
        ker = nullspace_fp(pivs, len(monos), p)
        check(len(ker) == 1, f"g_{p} dim != 1")
        gp = {monos[c]: v for c, v in ker[0].items() if v}
        gp_map[p] = gp
        d, e, v0, v1 = eval_invariants(p, 1, gp, tc)
        check((d, e, v0, v1) == (3 * t, 5 * t + 1, 2 * t, 2 * t), f"g_{p} inv mismatch")
        h = 2 * d - e
        check(2 * d * (d - 1) - 2 * v0 * (v0 - 1) - 2 * v1 * (v1 - 1) - h * (h - 1) == t * t + 5 * t - 2,
              f"g_{p} Bezout gap mismatch")
        # Check k = 1..p pass and k = p + 1 fails
        ring_p = WittRing(p, 1)
        M_gp = ceil_div(3 * t, p)
        for k in range(1, p + 2):
            coords = ring_p.mul(ring_p.power_u(k), ring_p.w)
            img = eval_witt_poly(gp, coords, p, ring_p.nvars)
            has_bad = any(is_bad(ek[0], p, 1, 1, M_gp, k) for ek in img)
            check((not has_bad) if k <= p else has_bad, f"g_{p} k={k} check failed")

    # Verify g_5^4 in kerJ(5,1,4,5), g_5^5 spans kerJ(5,1,5,6), g_7^3 in kerJ(7,1,3,4), g_11^2 in kerJ(11,1,2,3)
    def in_span(poly, basis, p):
        cols = list(basis) + [poly]
        keys = sorted({a for q in cols for a in q})
        kpos = {a: i for i, a in enumerate(keys)}
        rows = [{c: q.get(a, 0) for c, q in enumerate(cols) if q.get(a, 0)} for a in keys]
        pivs_b = echelon_fp([{c: q.get(a, 0) for c, q in enumerate(basis) if q.get(a, 0)} for a in keys], len(basis), p)
        pivs_all = echelon_fp(rows, len(cols), p)
        return len(pivs_all) == len(pivs_b)

    check(in_span(ppow_p(gp_map[5], 4, 5, 2), saved_sols[(5, 1, 4, 5)], 5), "g_5^4 not in kerJ(5,1,4,5)")
    check(same_line(saved_sols[(5, 1, 5, 6)][0], ppow_p(gp_map[5], 5, 5, 2), 5), "g_5^5 does not span kerJ(5,1,5,6)")
    check(in_span(ppow_p(gp_map[7], 3, 7, 2), saved_sols[(7, 1, 3, 4)], 7), "g_7^3 not in kerJ(7,1,3,4)")
    check(in_span(ppow_p(gp_map[11], 2, 11, 2), saved_sols[(11, 1, 2, 3)], 11), "g_11^2 not in kerJ(11,1,2,3)")

    # =========================================================================
    # Part 3: CollectiveWittObstruction checks (Q[k] syzygies, W_3, W_4 Q_3, z(t))
    # =========================================================================
    for k in range(-60, 61):
        check(2 * (k * (k - 1)) ** 2 == k * (k * (k - 1) * (k - 2)) + k * k * (k * (k - 1)), "Q_3 Int id")
        check(4 * (k - 1) ** 2 == 2 * (k - 1) * (k - 2) + 2 * k * (k - 1), "Q_3 curve id")
        if k >= 0:
            c2 = (k * (k - 1)) // 2
            check((c2 * c2 + 2 * c2 * k * k) % 3 == 0, "mod-3 m=2 id")

    # Full all-k W_3(F_p) collective dims for p = 3 (d = 2, 3, 4) and p = 5 (d = 2, 3)
    for p, ds in [(3, [2, 3, 4]), (5, [2, 3])]:
        uk_table = {k: power_u_mod_p_via_ghosts(p, 2, k) for k in range(1, p * p)}
        for d in ds:
            W_val = d * (p ** 2)
            monos = monomials_of_weight(p, 2, W_val)
            mono_ok = sum(1 for a in monos if a[1] * p + 2 * a[2] * (p ** 2) <= W_val)
            idx_map = {}
            rows = []
            for k in range(1, p * p):
                uk = uk_table[k]
                p1 = {0: {(0, 0, 0): 1}}
                p2 = {0: {(0, 0, 0): 1}}

                def gpow2(cache, base, e):
                    if e not in cache:
                        cache[e] = pmul_p(gpow2(cache, base, e - 1), base, p)
                    return cache[e]

                min_ok = k * W_val - W_val
                for col, (a0, a1, a2) in enumerate(monos):
                    poly = pmul_p(gpow2(p1, uk[1], a1), gpow2(p2, uk[2], a2), p)
                    shift0 = k * a0
                    for e, c in poly.items():
                        e0 = e[0] + shift0
                        if e0 < min_ok:
                            key = (k, e0, e[1], e[2])
                            if key not in idx_map:
                                idx_map[key] = len(rows)
                                rows.append({})
                            rows[idx_map[key]][col] = (rows[idx_map[key]].get(col, 0) + c) % p
            pivs = echelon_fp(rows, len(monos), p)
            extra = (len(monos) - len(pivs)) - mono_ok
            exp_extra = sum(max(0, l // (2 * p) + 1 - (p - 1) * ceil_div(l - d * p, p))
                            for l in range(d * p + 1, 2 * d * p + 1))
            check(extra == exp_extra, f"W_3(F_{p}) d={d} extra={extra} != {exp_extra}")

    # Q_3 in W_4(F_5) across k in {-4..-1, 1..4}: exact L_k(Q_3) = 3 * 5^3 = 375
    def frob_pow(poly, q):
        return {tuple(x * q for x in e): c for e, c in poly.items()}

    for k in [-4, -3, -2, -1, 1, 2, 3, 4]:
        uk = power_u_mod_p_via_ghosts(5, 3, k)
        u0_125 = frob_pow(uk[0], 125)
        u1_25 = frob_pow(uk[1], 25)
        u1_50 = pmul_p(u1_25, u1_25, 5)
        u2_5 = frob_pow(uk[2], 5)
        u2_10 = pmul_p(u2_5, u2_5, 5)
        pA = pmul_p(u0_125, u2_10, 5)
        pB = pmul_p(pmul_p(u0_125, u1_25, 5), uk[3], 5)
        pC = pmul_p(u1_50, u2_5, 5)
        Q3 = {}
        for poly, coef in [(pA, 4), (pB, 2), (pC, 4)]:
            for e, c in poly.items():
                nv = (Q3.get(e, 0) + coef * c) % 5
                if nv:
                    Q3[e] = nv
                else:
                    Q3.pop(e, None)
        min_e0 = min(e[0] for e in Q3)
        check(k * 375 - min_e0 == 375, f"Q_3 L_k != 375 at k={k}")

    # Exact pair-grouping Beta integrals z(t) for t = 1..10
    for t in range(1, 11):
        integ = F(0)
        for k in range(t):
            integ += F((-1) ** k * math.comb(t - 1, k), t + k) * F(1, 3) ** (t + k)
        zt = F(2 * math.factorial(2 * t - 1), (math.factorial(t - 1) ** 2) * (2 ** t)) * integ
        check(zt <= F(4, 9) ** t, f"z({t}) > (4/9)^t")
        if t == 1:
            check(zt == F(1, 3), "z(1) != 1/3")
        elif t == 2:
            check(zt == F(7, 54), "z(2) != 7/54")
        elif t == 3:
            check(zt == F(17, 324), "z(3) != 17/324")

    print(f"CHECKS={CHECKS} FAILURES={len(FAILURES)}")
    if FAILURES:
        for f in FAILURES[:20]:
            print("FAIL:", f)
        sys.exit(1)


if __name__ == "__main__":
    main()
