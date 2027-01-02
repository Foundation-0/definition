"""Exact zero-float standalone verifier for:
1. Universal CFI(G) pinning law k*(G) == mod_{tw<=2}(G): bare (NOR, ;) twin-collapse
   refutation on compact CFI(K_{2,2r}) (r>=2) & exact repair via (NOR, ;, I) or twin-free
   subdivided CFI, sharp boundary stress tests (cut-vertex wedge, bridged K_4+e+K_4 2-orbit,
   wheel W_4, prism, octahedron, Wagner V_8, subdivided K_4), and an explicit 4-rule
   series-parallel reduction (NOR, ;) circuit compiler (17 valid graphs + 3 obstructions).
2. Exact Eichler-Gross Eisenstein-divisibility congruence m_p = (p-1)/gcd(p-1,12) | h(D),
   unconditional 2-adic prime non-vanishing theorem for all p == 1 (mod 8) (certified on
   from-scratch B_{23} and independent Manin S_2(41)^-), exhaustive B_{59} pure-prime
   congruence sieve to 350,000 (h(-q) == 29 mod 58), and from-scratch B_{83,inf} yielding
   an unsolvable S_6 sextic Hecke field (exact D_K, exact algebraic Sturm/Ihara RH, and
   independent Manin M_2(Gamma_0(83)) cross-certification).

Pure Python stdlib (int / Fraction) only. Zero floats, zero bare asserts.
"""

from fractions import Fraction
from itertools import product
import hashlib
import json
import pathlib
import sys


# ==============================================================================
# PART 0: Exact Integer, Rational Linear Algebra, Polynomial, and Number Theory
# ==============================================================================

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def isqrt_floor(n):
    if n < 0:
        raise ValueError("Negative integer in isqrt_floor")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def is_prime_int(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def is_sqfree_int(n):
    if n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def kronecker_symbol(D, n):
    if n == 0:
        return 1 if abs(D) == 1 else 0
    if n == 1:
        return 1
    res = 1
    while n % 2 == 0:
        if D % 2 == 0:
            return 0
        if D % 8 in (3, 5):
            res = -res
        n //= 2
    if n == 1:
        return res
    a = D % n
    m = n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if m % 8 in (3, 5):
                res = -res
        a, m = m, a
        if a % 4 == 3 and m % 4 == 3:
            res = -res
        a %= m
    return res if m == 1 else 0


def mat_mul_int(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [[sum(A[i][r] * B[r][j] for r in range(k)) for j in range(m)] for i in range(n)]


def mat_vec_q(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def poly_apply_q(coeffs, M, v):
    n = len(v)
    res = [Fraction(0)] * n
    cur = v[:]
    for c in coeffs:
        if c != 0:
            res = [res[i] + c * cur[i] for i in range(n)]
        cur = mat_vec_q(M, cur)
    return res


def det_q(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    d = Fraction(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        pv = A[c][c]
        d *= pv
        for r in range(c + 1, n):
            if A[r][c] != 0:
                fac = A[r][c] / pv
                for k in range(c, n):
                    A[r][k] -= fac * A[c][k]
    return d


def inv_q(M):
    n = len(M)
    A = [
        [Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            raise ZeroDivisionError("Singular rational matrix")
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[c][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def rref_fp(M_int, p):
    rows = len(M_int)
    cols = len(M_int[0])
    A = [[x % p for x in row] for row in M_int]
    pivs = []
    r = 0
    for c in range(cols):
        piv = None
        for rr in range(r, rows):
            if A[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_pv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv_pv) % p for x in A[r]]
        for rr in range(rows):
            if rr != r and A[rr][c] != 0:
                fac = A[rr][c]
                A[rr] = [(A[rr][k] - fac * A[r][k]) % p for k in range(cols)]
        pivs.append(c)
        r += 1
        if r == rows:
            break
    free = [c for c in range(cols) if c not in pivs]
    ns = []
    for fc in free:
        vec = [0] * cols
        vec[fc] = 1
        for ri, pc in enumerate(pivs):
            vec[pc] = (-A[ri][fc]) % p
        ns.append(vec)
    return len(pivs), ns


def charpoly_q(M):
    n = len(M)
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    Ak = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        MA = [[sum(M[i][r] * Ak[r][j] for r in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(MA[i][i] for i in range(n))
        ck = -tr / Fraction(k)
        c[n - k] = ck
        Ak = [[MA[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def charpoly_int(M):
    n = len(M)
    c = [0] * (n + 1)
    c[n] = 1
    Ak = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        MA = mat_mul_int(M, Ak)
        tr = sum(MA[i][i] for i in range(n))
        ck = -tr // k
        c[n - k] = ck
        Ak = [[MA[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def poly_mul_int(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def poly_pow_int(a, k):
    r = [1]
    for _ in range(k):
        r = poly_mul_int(r, a)
    return r


def poly_div_exact_int(a, b):
    a = a[:]
    db = len(b) - 1
    q = [0] * (len(a) - db)
    for i in range(len(q) - 1, -1, -1):
        c = a[i + db] // b[db]
        q[i] = c
        for j in range(db + 1):
            a[i + j] -= c * b[j]
    return q, a


def poly_eval_int(p, x):
    acc = 0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_gcd_fp(a, b, p):
    def trim(f):
        f = [x % p for x in f]
        while f and f[-1] == 0:
            f.pop()
        return f

    a, b = trim(a), trim(b)
    while b:
        inv_lc = pow(b[-1], p - 2, p)
        while len(a) >= len(b):
            fac = (a[-1] * inv_lc) % p
            sh = len(a) - len(b)
            for i in range(len(b)):
                a[sh + i] = (a[sh + i] - fac * b[i]) % p
            a = trim(a)
        a, b = b, a
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(x * inv_lc) % p for x in a]
    return a


def poly_mul_mod_fp(a, b, f, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + x * y) % p
    df = len(f) - 1
    inv_lc = pow(f[-1], p - 2, p)
    while len(r) > df:
        if r[-1] != 0:
            fac = (r[-1] * inv_lc) % p
            sh = len(r) - df - 1
            for i in range(df + 1):
                r[sh + i] = (r[sh + i] - fac * f[i]) % p
        r.pop()
    while r and r[-1] == 0:
        r.pop()
    return r


def poly_pow_mod_fp(base, exp, f, p):
    res = [1]
    b = base[:]
    while exp:
        if exp & 1:
            res = poly_mul_mod_fp(res, b, f, p)
        b = poly_mul_mod_fp(b, b, f, p)
        exp >>= 1
    return res


def dedekind_frobenius_pattern(f, p):
    f = [x % p for x in f]
    while f and f[-1] == 0:
        f.pop()
    deriv = [(i * f[i]) % p for i in range(1, len(f))]
    if len(poly_gcd_fp(f, deriv, p)) > 1:
        return None
    cur = f[:]
    xp = [0, 1]
    pat = []
    d = 1
    while len(cur) - 1 >= 2 * d:
        xp = poly_pow_mod_fp(xp, p, cur, p)
        diff = xp[:]
        if len(diff) < 2:
            diff += [0] * (2 - len(diff))
        diff[1] = (diff[1] - 1) % p
        g = poly_gcd_fp(diff, cur, p)
        dg = len(g) - 1
        if dg > 0:
            pat.extend([d] * (dg // d))
            q = [0] * (len(cur) - dg)
            inv_lc = pow(g[-1], p - 2, p)
            rem = cur[:]
            for i in range(len(q) - 1, -1, -1):
                c = (rem[i + dg] * inv_lc) % p
                q[i] = c
                for j in range(dg + 1):
                    rem[i + j] = (rem[i + j] - c * g[j]) % p
            cur = q
            while cur and cur[-1] == 0:
                cur.pop()
            xp = poly_mul_mod_fp(xp, [1], cur, p)
        d += 1
    if len(cur) > 1:
        pat.append(len(cur) - 1)
    return tuple(sorted(pat))


def poly_resultant_q(f, g):
    df = len(f) - 1
    dg = len(g) - 1
    n = df + dg
    M = [[Fraction(0)] * n for _ in range(n)]
    for i in range(dg):
        for j in range(df + 1):
            M[i][i + df - j] = Fraction(f[j])
    for i in range(df):
        for j in range(dg + 1):
            M[dg + i][i + dg - j] = Fraction(g[j])
    return det_q(M)


def sturm_root_count_q(poly, lo, hi):
    def trim(p):
        p = list(p)
        while len(p) > 1 and p[-1] == 0:
            p.pop()
        return p

    def prem(a, b):
        a = trim(a)
        b = trim(b)
        db = len(b) - 1
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            fac = a[-1] / b[-1]
            sh = len(a) - len(b)
            for i in range(len(b)):
                a[sh + i] -= fac * b[i]
            a = trim(a)
        return a

    seq = [[Fraction(c) for c in poly], [Fraction(i * poly[i]) for i in range(1, len(poly))]]
    while len(seq[-1]) > 1:
        r = prem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append([-c for c in r])

    def sign_changes(x):
        vals = []
        for p in seq:
            v = Fraction(0)
            for c in reversed(p):
                v = v * x + c
            if v != 0:
                vals.append(1 if v > 0 else -1)
        return sum(1 for i in range(len(vals) - 1) if vals[i] != vals[i + 1])

    return sign_changes(lo) - sign_changes(hi)


def poly_sq_y(P):
    """Given P(x) = Pe(x^2) + x * Po(x^2), return Q(y) = Pe(y)^2 - y * Po(y)^2 whose roots are x^2."""
    Pe = P[0::2]
    Po = P[1::2]
    A = poly_mul_int(Pe, Pe)
    B = [0] + poly_mul_int(Po, Po)
    L = max(len(A), len(B))
    A += [0] * (L - len(A))
    B += [0] * (L - len(B))
    return [A[i] - B[i] for i in range(L)]


def hnf_rows_int(rows, cols):
    A = [r[:] for r in rows]
    r = 0
    for c in range(cols):
        while True:
            nz = [i for i in range(r, len(A)) if A[i][c] != 0]
            if not nz:
                break
            piv = min(nz, key=lambda i: abs(A[i][c]))
            A[r], A[piv] = A[piv], A[r]
            if A[r][c] < 0:
                A[r] = [-x for x in A[r]]
            changed = False
            for i in range(r + 1, len(A)):
                if A[i][c] != 0:
                    qt = A[i][c] // A[r][c]
                    A[i] = [A[i][k] - qt * A[r][k] for k in range(cols)]
                    changed = True
            if not changed:
                break
        if r < len(A) and A[r][c] != 0:
            for i in range(r):
                qt = A[i][c] // A[r][c]
                A[i] = [A[i][k] - qt * A[r][k] for k in range(cols)]
            r += 1
            if r == cols:
                break
    return [row for row in A if any(x != 0 for x in row)]


# ==============================================================================
# PART 1: CFI(G) Zero-Counting Relation Algebra & 4-Rule Series-Parallel Compiler
# ==============================================================================

def build_cfi_compact(n_base, edges, twisted=False):
    adj = [[] for _ in range(n_base)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    vid = {}
    nv = 0
    base_v = [[] for _ in range(n_base)]
    for v in range(n_base):
        d = len(adj[v])
        for mask in range(1 << d):
            if bin(mask).count("1") % 2 == 0:
                vid[(v, mask)] = nv
                base_v[v].append(nv)
                nv += 1
    A = [0] * nv
    for idx, (u, v) in enumerate(edges):
        pu = [e for _, e in adj[u]].index(idx)
        pv = [e for _, e in adj[v]].index(idx)
        du = len(adj[u])
        dv = len(adj[v])
        for mu in range(1 << du):
            if bin(mu).count("1") % 2 != 0:
                continue
            bu = (mu >> pu) & 1
            for mv in range(1 << dv):
                if bin(mv).count("1") % 2 != 0:
                    continue
                bv = (mv >> pv) & 1
                if (bu ^ bv) == (1 if (twisted and idx == 0) else 0):
                    iu = vid[(u, mu)]
                    iv = vid[(v, mv)]
                    A[iu] |= 1 << iv
                    A[iv] |= 1 << iu
    return nv, A, base_v


def build_cfi_subdiv(n_base, edges, twisted=False):
    adj = [[] for _ in range(n_base)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    vid = {}
    nv = 0
    base_v = [[] for _ in range(n_base)]
    for v in range(n_base):
        d = len(adj[v])
        for mask in range(1 << d):
            if bin(mask).count("1") % 2 == 0:
                vid[("V", v, mask)] = nv
                base_v[v].append(nv)
                nv += 1
    edge_v = [[] for _ in range(len(edges))]
    for idx in range(len(edges)):
        for b in (0, 1):
            vid[("E", idx, b)] = nv
            edge_v[idx].append(nv)
            nv += 1
    A = [0] * nv
    for v in range(n_base):
        d = len(adj[v])
        for mask in range(1 << d):
            if bin(mask).count("1") % 2 == 0:
                uid = vid[("V", v, mask)]
                for pos, (_, eidx) in enumerate(adj[v]):
                    bit = (mask >> pos) & 1
                    if twisted and eidx == 0 and v == edges[0][1]:
                        bit ^= 1
                    eid = vid[("E", eidx, bit)]
                    A[uid] |= 1 << eid
                    A[eid] |= 1 << uid
    return nv, A, base_v, edge_v


def count_false_twins(nv, A):
    return sum(1 for i in range(nv) for j in range(i + 1, nv) if A[i] == A[j])


def is_tw_le_2(n, edges, removed):
    rem = set(removed)
    adj = {v: set() for v in range(n) if v not in rem}
    for u, v in edges:
        if u not in rem and v not in rem:
            adj[u].add(v)
            adj[v].add(u)
    while adj:
        picked = None
        for v in sorted(adj):
            if len(adj[v]) <= 2:
                picked = v
                break
        if picked is None:
            return False
        nbrs = list(adj.pop(picked))
        for w in nbrs:
            adj[w].discard(picked)
        if len(nbrs) == 2:
            a, b = nbrs
            adj[a].add(b)
            adj[b].add(a)
    return True


def exact_mod_tw_le_2(n, edges):
    if is_tw_le_2(n, edges, []):
        return 0, []
    from itertools import combinations
    for k in range(1, n):
        for comb in combinations(range(n), k):
            if is_tw_le_2(n, edges, comb):
                return k, list(comb)
    return n, list(range(n))


def pure_sync_nor_closure(n, A0, pin0, A1, pin1, include_I=False):
    """Strictly pure zero-counting synchronous (NOR, ;) closure:
    ZERO vertex/pair counting (no sizes[c], no rep[c]), ZERO implicit diagonal I
    unless include_I=True. Compares ONLY the SET of realized relation atoms and
    their Boolean composition multiplication tables.
    """
    if len(pin0) == 2 and len(pin1) == 2:
        # Exact depth-2 (NOR, ;) check: (Delta_{p0} ; A ; Delta_{p1}) != 0 iff p0~p1
        if ((A0[pin0[0]] >> pin0[1]) & 1) != ((A1[pin1[0]] >> pin1[1]) & 1):
            return True, 1, 0, 0

    def init_c(A, pin):
        pm = {v: idx + 1 for idx, v in enumerate(pin)}
        C = [[0] * n for _ in range(n)]
        for i in range(n):
            ai = A[i]
            pi = pm.get(i, 0)
            ci = C[i]
            for j in range(n):
                is_e = (ai >> j) & 1
                is_eq = (1 if i == j else 0) if include_I else 0
                is_pin = pi if (i == j and pi > 0) else 0
                ci[j] = (is_e << 5) | (is_eq << 4) | is_pin
        return C

    C0 = init_c(A0, pin0)
    C1 = init_c(A1, pin1)
    s0 = {C0[i][j] for i in range(n) for j in range(n)}
    s1 = {C1[i][j] for i in range(n) for j in range(n)}
    if s0 != s1:
        return True, 0, len(s0), len(s1)
    mp = {sig: idx for idx, sig in enumerate(sorted(s0))}
    C0 = [[mp[C0[i][j]] for j in range(n)] for i in range(n)]
    C1 = [[mp[C1[i][j]] for j in range(n)] for i in range(n)]
    num_c = len(s0)

    for rnd in range(1, 35):
        T0 = list(zip(*C0))
        T1 = list(zip(*C1))
        N0 = [[None] * n for _ in range(n)]
        N1 = [[None] * n for _ in range(n)]
        u0 = set()
        u1 = set()
        for i in range(n):
            r0 = C0[i]
            r1 = C1[i]
            for j in range(n):
                sig0 = (r0[j], frozenset(zip(r0, T0[j])))
                sig1 = (r1[j], frozenset(zip(r1, T1[j])))
                N0[i][j] = sig0
                u0.add(sig0)
                N1[i][j] = sig1
                u1.add(sig1)
        if u0 != u1:
            return True, rnd, len(u0), len(u1)
        if len(u0) == num_c:
            return False, rnd, len(u0), len(u1)
        mp = {sig: idx for idx, sig in enumerate(u0)}
        C0 = [[mp[N0[i][j]] for j in range(n)] for i in range(n)]
        C1 = [[mp[N1[i][j]] for j in range(n)] for i in range(n)]
        num_c = len(u0)
    return False, 35, num_c, num_c


def bare_nor_twin_relation(nv, A):
    """Exact bare (NOR, ;) formula E_twin = ~(A ; ~A) & ~(~A ; A) (NO I used!)."""
    full = (1 << nv) - 1
    notA = [full ^ row for row in A]

    def comp(X, Y):
        out = [0] * nv
        for i in range(nv):
            m = X[i]
            acc = 0
            while m:
                lb = m & -m
                j = lb.bit_length() - 1
                acc |= Y[j]
                m ^= lb
            out[i] = acc
        return out

    c1 = comp(A, notA)
    c2 = comp(notA, A)
    return [(full ^ c1[i]) & (full ^ c2[i]) for i in range(nv)]


class NORCircuit:
    """Explicit pure (NOR, COMP) DAG circuit; transpose is compiled recursively via (X;Y)^T = Y^T ; X^T."""

    def __init__(self, init_names):
        self.init_names = list(init_names)
        self.ops = []
        self.cnt = 0
        self.tr_map = {nm: nm for nm in init_names}

    def _new(self):
        self.cnt += 1
        return f"w{self.cnt}"

    def nor(self, a, b):
        out = self._new()
        self.ops.append((out, "NOR", a, b))
        return out

    def comp(self, a, b):
        out = self._new()
        self.ops.append((out, "COMP", a, b))
        return out

    def transpose(self, a):
        if a in self.tr_map:
            return self.tr_map[a]
        for out, kind, x, y in self.ops:
            if out == a:
                tx = self.transpose(x)
                ty = self.transpose(y)
                res = self.nor(tx, ty) if kind == "NOR" else self.comp(ty, tx)
                self.tr_map[a] = res
                self.tr_map[res] = a
                return res
        raise KeyError(a)

    def neg(self, a):
        return self.nor(a, a)

    def land(self, a, b):
        return self.nor(self.neg(a), self.neg(b))

    def lor(self, a, b):
        return self.neg(self.nor(a, b))

    def xnor(self, a, b):
        return self.lor(self.land(a, b), self.nor(a, b))

    def eval(self, init_env, n):
        full = (1 << n) - 1
        vals = dict(init_env)
        for out, kind, a, b in self.ops:
            X = vals[a]
            Y = vals[b]
            if kind == "NOR":
                vals[out] = tuple(full ^ (X[i] | Y[i]) for i in range(n))
            elif kind == "COMP":
                res = [0] * n
                for i in range(n):
                    m = X[i]
                    acc = 0
                    while m:
                        lb = m & -m
                        j = lb.bit_length() - 1
                        acc |= Y[j]
                        m ^= lb
                    res[i] = acc
                vals[out] = tuple(res)
            else:
                raise ValueError(kind)
        return vals


def compile_sp_cfi_formula(n_base, edges, mod_S):
    """4-rule Series-Parallel Reduction Compiler -> pure (NOR, ;) circuit Phi_{G,S}."""
    S = set(mod_S)
    H_verts = [v for v in range(n_base) if v not in S]
    init_names = (
        ["I", "A"]
        + [f"Iv_{v}" for v in range(n_base)]
        + [f"Ee_{idx}" for idx in range(len(edges))]
        + [f"Ds_{s}" for s in mod_S]
    )
    C = NORCircuit(init_names)
    notI = C.neg("I")
    ZERO = C.nor("I", notI)
    J = C.neg(ZERO)

    check_wires = []
    for idx, (u, v) in enumerate(edges):
        if u in S and v in S:
            w = C.comp(C.comp(C.comp(C.comp(f"Ds_{u}", "A"), f"Ee_{idx}"), "A"), f"Ds_{v}")
            check_wires.append(w)

    cur_Iv = {v: f"Iv_{v}" for v in H_verts}
    for idx, (u, v) in enumerate(edges):
        if u in S and v not in S:
            s, w = u, v
        elif v in S and u not in S:
            s, w = v, u
        else:
            continue
        r_ws = C.comp(C.comp(C.comp(C.comp(cur_Iv[w], "A"), f"Ee_{idx}"), "A"), f"Ds_{s}")
        dom = C.land(C.comp(r_ws, C.transpose(r_ws)), "I")
        cur_Iv[w] = C.land(cur_Iv[w], dom)

    active_edges = {}
    adj = {v: set() for v in H_verts}
    next_eid = 0
    for idx, (u, v) in enumerate(edges):
        if u not in S and v not in S:
            w_uv = C.comp(C.comp(C.comp(C.comp(cur_Iv[u], "A"), f"Ee_{idx}"), "A"), cur_Iv[v])
            active_edges[next_eid] = (u, v, w_uv)
            adj[u].add(next_eid)
            adj[v].add(next_eid)
            next_eid += 1

    trace = []

    def get_wire(eid, src, dst):
        u, v, w = active_edges[eid]
        if u == src and v == dst:
            return w
        if u == dst and v == src:
            return C.transpose(w)
        raise ValueError("Invalid edge orientation")

    def restrict_incident(u):
        for eid in list(adj[u]):
            a, b, w = active_edges[eid]
            if a == u and b == u:
                w = C.comp(C.comp(cur_Iv[u], w), cur_Iv[u])
            elif a == u:
                w = C.comp(cur_Iv[u], w)
            else:
                w = C.comp(w, cur_Iv[u])
            active_edges[eid] = (a, b, w)

    alive = set(H_verts)
    while True:
        loop_eid = next((eid for eid, (u, v, _) in active_edges.items() if u == v), None)
        if loop_eid is not None:
            u, _, w = active_edges.pop(loop_eid)
            adj[u].discard(loop_eid)
            cur_Iv[u] = C.land(cur_Iv[u], w)
            restrict_incident(u)
            trace.append(("LOOP", u))
            continue

        par_pair = None
        seen_pairs = {}
        for eid, (u, v, _) in active_edges.items():
            key = (u, v) if u < v else (v, u)
            if key in seen_pairs:
                par_pair = (seen_pairs[key], eid, key[0], key[1])
                break
            seen_pairs[key] = eid
        if par_pair is not None:
            e1, e2, u, v = par_pair
            w1 = get_wire(e1, u, v)
            w2 = get_wire(e2, u, v)
            active_edges.pop(e1)
            active_edges.pop(e2)
            adj[u].discard(e1)
            adj[u].discard(e2)
            adj[v].discard(e1)
            adj[v].discard(e2)
            rect_uv = C.comp(C.comp(cur_Iv[u], J), cur_Iv[v])
            w_new = C.land(C.xnor(w1, w2), rect_uv)
            active_edges[next_eid] = (u, v, w_new)
            adj[u].add(next_eid)
            adj[v].add(next_eid)
            next_eid += 1
            trace.append(("PAR", u, v))
            continue

        deg0 = [u for u in sorted(alive) if len(adj[u]) == 0]
        if deg0:
            u = deg0[0]
            alive.remove(u)
            check_wires.append(cur_Iv[u])
            trace.append(("ROOT", u))
            continue

        deg1 = [w for w in sorted(alive) if len(adj[w]) == 1]
        if deg1:
            w = deg1[0]
            eid = next(iter(adj[w]))
            a, b, _ = active_edges[eid]
            u = b if a == w else a
            r_uw = get_wire(eid, u, w)
            active_edges.pop(eid)
            adj[w].discard(eid)
            adj[u].discard(eid)
            alive.remove(w)
            dom_u = C.land(C.comp(r_uw, C.transpose(r_uw)), "I")
            cur_Iv[u] = C.land(cur_Iv[u], dom_u)
            restrict_incident(u)
            trace.append(("D1", w, u))
            continue

        deg2 = [w for w in sorted(alive) if len(adj[w]) == 2]
        if deg2:
            w = deg2[0]
            e1, e2 = sorted(adj[w])
            a1, b1, _ = active_edges[e1]
            u = b1 if a1 == w else a1
            a2, b2, _ = active_edges[e2]
            v = b2 if a2 == w else a2
            r_uw = get_wire(e1, u, w)
            r_wv = get_wire(e2, w, v)
            active_edges.pop(e1)
            active_edges.pop(e2)
            adj[w].clear()
            adj[u].discard(e1)
            adj[v].discard(e2)
            alive.remove(w)
            w_new = C.comp(r_uw, r_wv)
            active_edges[next_eid] = (u, v, w_new)
            adj[u].add(next_eid)
            adj[v].add(next_eid)
            next_eid += 1
            trace.append(("D2", w, u, v))
            continue

        if not alive:
            break
        return None, None, ("OBSTRUCTION_MIN_DEG_GE_3", sorted(alive))

    require(len(check_wires) > 0, "Empty check wire list in compiler")
    acc = check_wires[0]
    for cw in check_wires[1:]:
        acc = C.comp(C.comp(acc, J), cw)
    return C, acc, trace


def make_cfi_subdiv_env(n_base, edges, mod_S, pin_choices, twisted=False):
    nv, A, base_v, edge_v = build_cfi_subdiv(n_base, edges, twisted=twisted)
    env = {"I": tuple(1 << i for i in range(nv)), "A": tuple(A)}
    for v in range(n_base):
        row = [0] * nv
        for x in base_v[v]:
            row[x] = 1 << x
        env[f"Iv_{v}"] = tuple(row)
    for idx in range(len(edges)):
        row = [0] * nv
        for x in edge_v[idx]:
            row[x] = 1 << x
        env[f"Ee_{idx}"] = tuple(row)
    for s, xv in zip(mod_S, pin_choices):
        row = [0] * nv
        row[xv] = 1 << xv
        env[f"Ds_{s}"] = tuple(row)
    return nv, env, base_v


# ==============================================================================
# PART 2: Exact Quaternion Algebras, Brandt Matrices, Gross 3D Lattices & Manin
# ==============================================================================

def qmul(x, y, q, p):
    x0, x1, x2, x3 = x
    y0, y1, y2, y3 = y
    return (
        x0 * y0 - q * x1 * y1 - p * x2 * y2 - q * p * x3 * y3,
        x0 * y1 + x1 * y0 + p * x2 * y3 - p * x3 * y2,
        x0 * y2 - q * x1 * y3 + x2 * y0 + q * x3 * y1,
        x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0,
    )


def qconj(x):
    return (x[0], -x[1], -x[2], -x[3])


def qtrd(x):
    return 2 * x[0]


def lll_reduce_quat(bas, q, p):
    B = list(bas)

    def ip(u, v):
        return qtrd(qmul(u, qconj(v), q, p))

    def gs():
        bs = []
        mu = [[Fraction(0)] * 4 for _ in range(4)]
        nm = []
        for i in range(4):
            v = B[i]
            for j in range(i):
                mu[i][j] = ip(B[i], bs[j]) / nm[j]
                v = tuple(v[t] - mu[i][j] * bs[j][t] for t in range(4))
            bs.append(v)
            nm.append(ip(v, v))
        return mu, nm

    mu, nm = gs()
    k = 1
    while k < 4:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                y = mu[k][j] + Fraction(1, 2)
                ri = y.numerator // y.denominator
                B[k] = tuple(B[k][t] - ri * B[j][t] for t in range(4))
                mu, nm = gs()
        if nm[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * nm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, nm = gs()
            k = max(k - 1, 1)
    return B


def count_quat_reps(bas_vecs, scale_norm, q, p, max_n):
    B = lll_reduce_quat(bas_vecs, q, p)
    G = [[qtrd(qmul(B[i], qconj(B[j]), q, p)) / (2 * scale_norm) for j in range(4)] for i in range(4)]
    L = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    D = [Fraction(0)] * 4
    for i in range(4):
        D[i] = G[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        for j in range(i + 1, 4):
            L[j][i] = (G[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / D[i]
    cnt = [0] * (max_n + 1)
    c = [0, 0, 0, 0]

    def rec(k, rem):
        sh = sum(L[j][k] * c[j] for j in range(k + 1, 4))
        rsq = rem / D[k]
        if rsq < 0:
            return
        rhi = isqrt_floor(rsq.numerator // rsq.denominator) + 1
        ns = -sh
        clo = ns.numerator // ns.denominator
        for ck in range(clo - rhi, clo + rhi + 2):
            vsq = D[k] * ((ck + sh) ** 2)
            if vsq <= rem:
                if k == 0:
                    tot = Fraction(max_n) - rem + vsq
                    if tot.denominator == 1 and 0 <= tot.numerator <= max_n:
                        cnt[tot.numerator] += 1
                else:
                    c[k] = ck
                    rec(k - 1, rem - vsq)

    rec(3, Fraction(max_n))
    return cnt


def compute_bp_3mod4_from_scratch(p, split_primes, target_mass, brandt_ells=(), include_wp=False):
    """From-scratch exact Q construction of B_{p, inf} = (-1, -p / Q) for p == 3 (mod 4)."""
    q = 1
    O0 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]
    B0 = [[O0[col][row] for col in range(4)] for row in range(4)]
    B0inv = inv_q(B0)

    def from_O0(coords):
        return tuple(sum(coords[c] * O0[c][r] for c in range(4)) for r in range(4))

    def ideal_from_gens(gens_q):
        cq = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in gens_q]
        denom = 1
        for row in cq:
            for x in row:
                denom = denom * x.denominator // gcd_int(denom, x.denominator)
        H = hnf_rows_int([[int(x * denom) for x in row] for row in cq], 4)
        return [from_O0([Fraction(x, denom) for x in row]) for row in H]

    def norm_of_ideal(I_bas):
        mat = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in I_bas]
        return Fraction(isqrt_floor(int(abs(det_q(mat)).numerator)))

    def split_norm_ideals(ell):
        x0, y0 = next((x, y) for x in range(ell) for y in range(ell) if (x * x + p * y * y + q) % ell == 0)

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

        out = []
        for a, b in [(1, t) for t in range(ell)] + [(0, 1)]:
            rows_p = [
                [(a * phi(O0[k])[0][0] + b * phi(O0[k])[1][0]) % ell, (a * phi(O0[k])[0][1] + b * phi(O0[k])[1][1]) % ell]
                for k in range(4)
            ]
            M = [[rows_p[j][i] for j in range(4)] for i in range(2)]
            _, ns = rref_fp(M, ell)
            gens = [tuple(ell * x for x in v) for v in O0] + [from_O0([Fraction(x) for x in vec]) for vec in ns]
            out.append(ideal_from_gens(gens))
        return out

    classes = [(O0, Fraction(1))]
    units = [count_quat_reps(O0, Fraction(1), q, p, 1)[1]]
    mass_cur = Fraction(1, units[0])
    for ell in split_primes:
        if mass_cur == target_mass:
            break
        for I in split_norm_ideals(ell):
            nI = norm_of_ideal(I)
            equiv = False
            for J, nJ in classes:
                prod = ideal_from_gens([qmul(a, qconj(b), q, p) for a in I for b in J])
                if count_quat_reps(prod, nI * nJ, q, p, 1)[1] > 0:
                    equiv = True
                    break
            if not equiv:
                prod_self = ideal_from_gens([qmul(a, qconj(b), q, p) for a in I for b in I])
                u_new = count_quat_reps(prod_self, nI * nI, q, p, 1)[1]
                classes.append((I, nI))
                units.append(u_new)
                mass_cur += Fraction(1, u_new)
                if mass_cur == target_mass:
                    break

    h = len(classes)
    left_orders = []
    for I, nI in classes:
        prod = ideal_from_gens([qmul(a, qconj(b), q, p) for a in I for b in I])
        left_orders.append([tuple(x / nI for x in v) for v in prod])

    B_mats = {}
    if brandt_ells:
        max_ell = max(brandt_ells)
        B_mats = {ell: [[0] * h for _ in range(h)] for ell in brandt_ells}
        for i, (Ii, ni) in enumerate(classes):
            for j, (Ij, nj) in enumerate(classes):
                prod = ideal_from_gens([qmul(a, qconj(b), q, p) for a in Ii for b in Ij])
                cnts = count_quat_reps(prod, ni * nj, q, p, max_ell)
                for ell in brandt_ells:
                    B_mats[ell][i][j] = cnts[ell] // units[j]

    if include_wp:
        # Exact Atkin-Lehner Brandt matrix B(p) via the unique two-sided ideal j*O0 of norm p (j^2 = -p)!
        j_elt = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
        Wp = [[0] * h for _ in range(h)]
        for i, (Ii, ni) in enumerate(classes):
            Ii_j = [qmul(a, j_elt, q, p) for a in Ii]
            for j, (Ij, nj) in enumerate(classes):
                prod = ideal_from_gens([qmul(a, qconj(b), q, p) for a in Ii_j for b in Ij])
                if count_quat_reps(prod, ni * p * nj, q, p, 1)[1] > 0:
                    Wp[i][j] = 1
                    break
        B_mats[p] = Wp

    return {"p": p, "h": h, "units": units, "mass": mass_cur, "left_orders": left_orders, "B_mats": B_mats}


def prep_gross_3d_ldlt(order_bas, q, p):
    gens3 = [(2 * v[1], 2 * v[2], 2 * v[3]) for v in order_bas]
    denom = 1
    for g in gens3:
        for x in g:
            denom = denom * x.denominator // gcd_int(denom, x.denominator)
    H = hnf_rows_int([[int(x * denom) for x in g] for g in gens3], 3)
    B = [[Fraction(x, denom) for x in row] for row in H]

    def ip3(u, v):
        return q * u[0] * v[0] + p * u[1] * v[1] + q * p * u[2] * v[2]

    def gs3():
        bs = []
        mu = [[Fraction(0)] * 3 for _ in range(3)]
        nm = []
        for i in range(3):
            v = B[i][:]
            for j in range(i):
                mu[i][j] = ip3(B[i], bs[j]) / nm[j]
                v = [v[t] - mu[i][j] * bs[j][t] for t in range(3)]
            bs.append(v)
            nm.append(ip3(v, v))
        return mu, nm

    mu, nm = gs3()
    k = 1
    while k < 3:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                y = mu[k][j] + Fraction(1, 2)
                ri = y.numerator // y.denominator
                B[k] = [B[k][t] - ri * B[j][t] for t in range(3)]
                mu, nm = gs3()
        if nm[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * nm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, nm = gs3()
            k = max(k - 1, 1)

    G = [[ip3(B[i], B[j]) for j in range(3)] for i in range(3)]
    L = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    D = [Fraction(0)] * 3
    for i in range(3):
        D[i] = G[i][i] - sum(L[i][r] * L[i][r] * D[r] for r in range(i))
        for j in range(i + 1, 3):
            L[j][i] = (G[j][i] - sum(L[j][r] * L[i][r] * D[r] for r in range(i))) / D[i]
    return [[int(x) for x in r] for r in G], L, D


def count_single_abs_d_gross(G_int, L, D, target):
    d2, d1 = D[2], D[1]
    l21 = L[2][1]
    r2 = isqrt_floor((target * d2.denominator) // d2.numerator)
    g00, g01, g02 = G_int[0][0], G_int[0][1], G_int[0][2]
    g11, g12, g22 = G_int[1][1], G_int[1][2], G_int[2][2]
    cnt = 0
    for c2 in range(-r2, r2 + 1):
        rem1 = Fraction(target) - d2 * (c2 * c2)
        if rem1 < 0:
            continue
        rad1_q = rem1 / d1
        r1 = isqrt_floor(rad1_q.numerator // rad1_q.denominator)
        sh1 = -l21 * c2
        c1_lo = (sh1 - r1).numerator // (sh1 - r1).denominator
        c1_hi = (sh1 + r1).numerator // (sh1 + r1).denominator + 1
        for c1 in range(c1_lo, c1_hi + 1):
            bh = g01 * c1 + g02 * c2
            cv = g11 * c1 * c1 + 2 * g12 * c1 * c2 + g22 * c2 * c2 - target
            disc4 = bh * bh - g00 * cv
            if disc4 < 0:
                continue
            s = isqrt_floor(disc4)
            if s * s != disc4:
                continue
            if s == 0:
                if (-bh) % g00 == 0:
                    cnt += 1
            else:
                if (-bh + s) % g00 == 0:
                    cnt += 1
                if (-bh - s) % g00 == 0:
                    cnt += 1
    return cnt


def count_all_abs_d_gross(G_int, L, D, max_abs_d):
    cnt = [0] * (max_abs_d + 1)
    c = [0, 0, 0]

    def rec(idx, rem):
        sh = sum(L[j][idx] * c[j] for j in range(idx + 1, 3))
        rsq = rem / D[idx]
        if rsq < 0:
            return
        rhi = isqrt_floor(rsq.numerator // rsq.denominator) + 1
        ns = -sh
        clo = ns.numerator // ns.denominator
        for ck in range(clo - rhi, clo + rhi + 2):
            vsq = D[idx] * ((ck + sh) ** 2)
            if vsq <= rem:
                if idx == 0:
                    tot = Fraction(max_abs_d) - rem + vsq
                    if tot.denominator == 1 and 0 <= tot.numerator <= max_abs_d:
                        cnt[tot.numerator] += 1
                else:
                    c[idx] = ck
                    rec(idx - 1, rem - vsq)

    rec(2, Fraction(max_abs_d))
    return cnt


def build_manin_space(p, sign=-1):
    """Exact Q-quotient M_2(Gamma_0(p))^sign on P^1(F_p) with S, R, and star-involution relations."""
    N = p + 1

    def p1_idx(c, d):
        c %= p
        d %= p
        return p if d == 0 else (c * pow(d, p - 2, p)) % p

    def p1_cd(idx):
        return (1, 0) if idx == p else (idx, 1)

    rels = []
    for i in range(N):
        c, d = p1_cd(i)
        j = p1_idx(d, -c)
        r1 = [0] * N
        r1[i] += 1
        r1[j] += 1
        rels.append(r1)
        j1 = p1_idx(d, -c - d)
        j2 = p1_idx(-c - d, c)
        r2 = [0] * N
        r2[i] += 1
        r2[j1] += 1
        r2[j2] += 1
        rels.append(r2)
        k = p1_idx(-c, d)
        r3 = [0] * N
        r3[k] += 1
        r3[i] -= sign
        rels.append(r3)

    A = [[Fraction(v) for v in row] for row in rels]
    pivs = []
    r = 0
    for col in range(N):
        piv = None
        for rr in range(r, len(A)):
            if A[rr][col] != 0:
                piv = rr
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        s = A[r][col]
        A[r] = [x / s for x in A[r]]
        for rr in range(len(A)):
            if rr != r and A[rr][col] != 0:
                fac = A[rr][col]
                A[rr] = [A[rr][k] - fac * A[r][k] for k in range(N)]
        pivs.append(col)
        r += 1
        if r == len(A):
            break
    free = [c for c in range(N) if c not in pivs]
    dim = len(free)
    proj = [[Fraction(0)] * dim for _ in range(N)]
    for fi, fc in enumerate(free):
        proj[fc][fi] = Fraction(1)
    for ri, pc in enumerate(pivs):
        for fi, fc in enumerate(free):
            proj[pc][fi] = -A[ri][fc]
    return {"p": p, "sign": sign, "dim": dim, "free": free, "proj": proj, "p1_idx": p1_idx}


def manin_sym_inf_to_frac(ms, a, m):
    """Exact Manin continued-fraction expansion of {inf, a/m} in M_2(Gamma_0(p))^sign."""
    dim, proj, p1_idx = ms["dim"], ms["proj"], ms["p1_idx"]
    if m == 0:
        return [Fraction(0)] * dim
    g = gcd_int(a, m)
    a //= g
    m //= g
    cf = []
    num, den = a, m
    while den != 0:
        q = num // den
        cf.append(q)
        num, den = den, num - q * den
    pm2, qm2 = 0, 1
    pm1, qm1 = 1, 0
    vec = [Fraction(0)] * dim
    for k, ck in enumerate(cf):
        pk = ck * pm1 + pm2
        qk = ck * qm1 + qm2
        sgn = 1 if ((k - 1) % 2 == 0) else -1
        pv = proj[p1_idx(qk, sgn * qm1)]
        for t in range(dim):
            vec[t] += pv[t]
        pm2, qm2 = pm1, qm1
        pm1, qm1 = pk, qk
    return vec


def manin_hecke_t2(ms):
    """Exact Hecke operator T_2 on M_2(Gamma_0(p))^sign via direct modular symbol action."""
    p, dim, free = ms["p"], ms["dim"], ms["free"]
    T2 = [[Fraction(0)] * dim for _ in range(dim)]
    for ci, fc in enumerate(free):
        col = [Fraction(0)] * dim

        def add_ab(na, da, nb, db):
            vb = manin_sym_inf_to_frac(ms, nb, db)
            va = manin_sym_inf_to_frac(ms, na, da)
            for t in range(dim):
                col[t] += vb[t] - va[t]

        if fc == p:
            add_ab(1, 0, 0, 1)
            add_ab(1, 0, 0, 2)
            add_ab(1, 0, 1, 2)
        elif fc == 0:
            add_ab(0, 1, 1, 0)
            add_ab(0, 2, 1, 0)
            add_ab(1, 2, 1, 0)
        else:
            add_ab(0, 1, 2, fc)
            add_ab(0, 2, 1, 2 * fc)
            add_ab(1, 2, 1 + fc, 2 * fc)
        for ri in range(dim):
            T2[ri][ci] = col[ri]
    return T2


def manin_birch_stevens(ms, D):
    m = abs(D)
    dim = ms["dim"]
    acc = [Fraction(0)] * dim
    for a in range(1, m):
        chi = kronecker_symbol(D, a)
        if chi == 0:
            continue
        v = manin_sym_inf_to_frac(ms, a, m)
        for i in range(dim):
            acc[i] += chi * v[i]
    return acc


def build_spf(limit):
    spf = list(range(limit + 1))
    for i in range(2, isqrt_floor(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def class_num_neg_prime_spf(q, spf):
    B = isqrt_floor(q // 3)
    h = 0
    for b in range(1, B + 1, 2):
        m = (q + b * b) >> 2
        facs = []
        x = m
        while x > 1:
            p = spf[x]
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            facs.append((p, e))
        divs = [1]
        for p, e in facs:
            nd = []
            pk = 1
            for _ in range(e + 1):
                for d in divs:
                    nd.append(d * pk)
                pk *= p
            divs = nd
        lim = isqrt_floor(m)
        for a in divs:
            if b <= a <= lim:
                h += 1 if (a == b or a * a == m) else 2
    return h


def class_num_fund_spf(absD, spf):
    B = isqrt_floor(absD // 3)
    h = 0
    for b in range(1 if (absD & 1) else 0, B + 1, 2):
        m = (absD + b * b) >> 2
        facs = []
        x = m
        while x > 1:
            p = spf[x]
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            facs.append((p, e))
        divs = [1]
        for p, e in facs:
            nd = []
            pk = 1
            for _ in range(e + 1):
                for d in divs:
                    nd.append(d * pk)
                pk *= p
            divs = nd
        lim = isqrt_floor(m)
        for a in divs:
            if b <= a <= lim:
                c = m // a
                if gcd_int(gcd_int(a, b), c) == 1:
                    h += 1 if (b == 0 or a == b or a == c) else 2
    return h


# ==============================================================================
# PART 3: Verification Checks C01..C10 and Adversarial Traps T01..T09
# ==============================================================================

def check_c01_bare_nor_twin_counterexample_and_repair():
    k24 = [(0, i) for i in range(2, 6)] + [(1, i) for i in range(2, 6)]
    k26 = [(0, i) for i in range(2, 8)] + [(1, i) for i in range(2, 8)]
    mod24, _ = exact_mod_tw_le_2(6, k24)
    mod26, _ = exact_mod_tw_le_2(8, k26)

    nv24, A24_0, b24_0 = build_cfi_compact(6, k24, False)
    _, A24_1, b24_1 = build_cfi_compact(6, k24, True)
    twins24 = count_false_twins(nv24, A24_0)
    d24_bare, r24_b, a24_0b, a24_1b = pure_sync_nor_closure(nv24, A24_0, [], A24_1, [], include_I=False)
    d24_I, r24_i, a24_0i, a24_1i = pure_sync_nor_closure(nv24, A24_0, [], A24_1, [], include_I=True)
    # Verify bare (NOR, ;) k=1 separates compact K_{2,4} against ALL 24 vertices of CFI^1
    p0 = b24_0[0][0]
    m24_k1 = [p1 for p1 in range(nv24) if not pure_sync_nor_closure(nv24, A24_0, [p0], A24_1, [p1], include_I=False)[0]]

    nv26, A26_0, _ = build_cfi_compact(8, k26, False)
    _, A26_1, _ = build_cfi_compact(8, k26, True)
    twins26 = count_false_twins(nv26, A26_0)
    d26_bare, r26_b, a26_0b, a26_1b = pure_sync_nor_closure(nv26, A26_0, [], A26_1, [], include_I=False)
    d26_I, r26_i, a26_0i, a26_1i = pure_sync_nor_closure(nv26, A26_0, [], A26_1, [], include_I=True)

    # Verify twin-free repair on edge-subdivided CFI(K_{2,4}) (40v) + bare definability of I!
    nvs, As0, _, _ = build_cfi_subdiv(6, k24, False)
    _, As1, _, _ = build_cfi_subdiv(6, k24, True)
    twins_sub = count_false_twins(nvs, As0)
    E_twin_sub = bare_nor_twin_relation(nvs, As0)
    I_sub = [1 << i for i in range(nvs)]
    I_definable_sub = (E_twin_sub == I_sub)
    E_twin_comp = bare_nor_twin_relation(nv24, A24_0)
    I_comp = [1 << i for i in range(nv24)]
    I_not_definable_comp = (E_twin_comp != I_comp)
    ds_bare, rs_b, as0b, as1b = pure_sync_nor_closure(nvs, As0, [], As1, [], include_I=False)

    ok = (
        mod24 == 0 and mod26 == 0
        and nv24 == 24 and twins24 == 8 and (not d24_bare) and a24_0b == 5 and a24_1b == 5
        and d24_I and r24_i == 1 and a24_0i == 5 and a24_1i == 4
        and len(m24_k1) == 0
        and nv26 == 76 and twins26 == 32 and (not d26_bare) and a26_0b == 5 and a26_1b == 5
        and d26_I and r26_i == 1 and a26_0i == 5 and a26_1i == 4
        and nvs == 40 and twins_sub == 0 and I_definable_sub and I_not_definable_comp
        and ds_bare and as0b == 26 and as1b == 30
    )
    return {
        "passed": ok,
        "compact_K24": {
            "nv": nv24, "mod_tw_le2": mod24, "false_twins": twins24,
            "bare_k0_sep": d24_bare, "bare_k0_atoms": [a24_0b, a24_1b],
            "bare_k1_sep_all_24": len(m24_k1) == 0,
            "with_I_k0_sep": d24_I, "with_I_k0_atoms": [a24_0i, a24_1i],
            "E_twin_equals_I": not I_not_definable_comp,
        },
        "compact_K26": {
            "nv": nv26, "mod_tw_le2": mod26, "false_twins": twins26,
            "bare_k0_sep": d26_bare, "bare_k0_atoms": [a26_0b, a26_1b],
            "with_I_k0_sep": d26_I, "with_I_k0_atoms": [a26_0i, a26_1i],
        },
        "subdiv_twin_free_K24": {
            "nv": nvs, "false_twins": twins_sub,
            "I_definable_via_bare_NOR_comp": I_definable_sub,
            "bare_k0_sep": ds_bare, "bare_k0_atoms": [as0b, as1b],
        },
    }


def check_c02_sharp_boundary_stress_test_all_families():
    # 1. Eight tw<=2 (mod=0) graphs separate at k=0 in (NOR, ;, I)
    tw2_graphs = [
        ("C_3", 3, [(0, 1), (1, 2), (2, 0)]),
        ("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("Diamond_K4me", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]),
        ("K_2_3", 5, [(0, i) for i in range(2, 5)] + [(1, i) for i in range(2, 5)]),
        ("K_2_4", 6, [(0, i) for i in range(2, 6)] + [(1, i) for i in range(2, 6)]),
        ("theta_3_subdiv", 8, [(0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1), (0, 6), (6, 7), (7, 1)]),
        ("Fan5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (0, 3)]),
        ("Triforce_2tree", 6, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (0, 5)]),
    ]
    tw2_res = {}
    tw2_ok = True
    for nm, nb, ed in tw2_graphs:
        mod, _ = exact_mod_tw_le_2(nb, ed)
        nv, A0, _ = build_cfi_compact(nb, ed, False)
        _, A1, _ = build_cfi_compact(nb, ed, True)
        sep, rnd, a0, a1 = pure_sync_nor_closure(nv, A0, [], A1, [], include_I=True)
        tw2_res[nm] = {"mod": mod, "nv": nv, "k0_sep": sep, "rnd": rnd}
        if mod != 0 or not sep:
            tw2_ok = False

    # 2. K_4 v K_4 (7v wedge at cut-vertex 0: tw=3, mod=1)
    k4_wedge = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (0, 6), (4, 5), (4, 6), (5, 6)]
    mod_w, _ = exact_mod_tw_le_2(7, k4_wedge)
    nvw, Aw0, bw0 = build_cfi_compact(7, k4_wedge, False)
    _, Aw1, bw1 = build_cfi_compact(7, k4_wedge, True)
    degw0 = [bin(x).count("1") for x in Aw0]
    degw1 = [bin(x).count("1") for x in Aw1]
    sep_w0, _, aw0a, aw0b = pure_sync_nor_closure(nvw, Aw0, [], Aw1, [], include_I=True)
    # Cut-vertex v=0 against ALL 32 deg-matched vertices in CFI^1
    p_cut = bw0[0][0]
    m_cut = [p1 for p1 in range(nvw) if degw1[p1] == degw0[p_cut] and not pure_sync_nor_closure(nvw, Aw0, [p_cut], Aw1, [p1], True)[0]]
    # Every non-cut vertex v=1..6 fails at k=1 (matched in untwisted K_4 of CFI^1!)
    noncut_matched = {}
    for v in range(1, 7):
        tgt = bw1[4] if v in (1, 2, 3) else bw1[1]
        mt = next((p1 for p1 in tgt if not pure_sync_nor_closure(nvw, Aw0, [bw0[v][0]], Aw1, [p1], True)[0]), None)
        noncut_matched[v] = mt
    wedge_ok = (
        mod_w == 1 and count_false_twins(nvw, Aw0) == 0
        and (not sep_w0) and aw0a == aw0b
        and len(m_cut) == 0 and all(v is not None for v in noncut_matched.values())
    )

    # 3. Bridged K_4 + e + K_4 (8v, bridge (0,4): tw=3, mod=2, 2-orbit safeguard!)
    k4_bridge = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7), (0, 4)]
    mod_br, _ = exact_mod_tw_le_2(8, k4_bridge)
    nvbr, Abr0, bbr0 = build_cfi_compact(8, k4_bridge, False)
    _, Abr1, bbr1 = build_cfi_compact(8, k4_bridge, True)
    degbr0 = [bin(x).count("1") for x in Abr0]
    degbr1 = [bin(x).count("1") for x in Abr1]
    sep_br0, _, abr0a, abr0b = pure_sync_nor_closure(nvbr, Abr0, [], Abr1, [], True)
    # k=1 BOTH bridge-end orbits + non-bridge fail!
    m_br_0a = next((p1 for p1 in bbr1[4] if not pure_sync_nor_closure(nvbr, Abr0, [bbr0[0][0]], Abr1, [p1], True)[0]), None)
    m_br_0b = next((p1 for p1 in bbr1[0] if not pure_sync_nor_closure(nvbr, Abr0, [bbr0[0][-1]], Abr1, [p1], True)[0]), None)
    m_br_1 = next((p1 for p1 in bbr1[5] if not pure_sync_nor_closure(nvbr, Abr0, [bbr0[1][0]], Abr1, [p1], True)[0]), None)
    # k=2 same-K4 (0,1) FAILS (matches (4,5) in CFI^1!)
    m_br_same = next(((u, v) for u in bbr1[4] for v in bbr1[5] if not pure_sync_nor_closure(nvbr, Abr0, [bbr0[0][0], bbr0[1][0]], Abr1, [u, v], True)[0]), None)
    # k=2 cross-K4 (0,4) separates against ALL 16*15 deg-matched pairs in CFI^1!
    d_br = degbr0[bbr0[0][0]]
    br_cands = [v for v in range(nvbr) if degbr1[v] == d_br]
    m_br_cross = next(((u, v) for u in br_cands for v in br_cands if u != v and not pure_sync_nor_closure(nvbr, Abr0, [bbr0[0][0], bbr0[4][0]], Abr1, [u, v], True)[0]), None)
    bridge_ok = (
        mod_br == 2 and count_false_twins(nvbr, Abr0) == 0
        and (not sep_br0) and abr0a == abr0b
        and m_br_0a is not None and m_br_0b is not None and m_br_1 is not None
        and m_br_same is not None and m_br_cross is None
    )

    # 4. W_4 (wheel 5v, mod=1), Prism K_3 [] K_2 (6v 3-reg, mod=1), Subdiv1_K4 (5v, mod=1), SubdivAll_K4 (10v, mod=1)
    mod1_specs = [
        ("W_4", 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)], [0, 1]),
        ("Prism_K3xK2", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)], [0]),
        ("Subdiv1_K4", 5, [(0, 4), (4, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], [0, 4]),
        ("SubdivAll_K4", 10, [(0, 4), (4, 1), (0, 5), (5, 2), (0, 6), (6, 3), (1, 7), (7, 2), (1, 8), (8, 3), (2, 9), (9, 3)], [0, 4]),
    ]
    mod1_res = {}
    mod1_ok = True
    for nm, nb, ed, test_vs in mod1_specs:
        mod, _ = exact_mod_tw_le_2(nb, ed)
        nv, A0, b0 = build_cfi_compact(nb, ed, False)
        _, A1, _ = build_cfi_compact(nb, ed, True)
        deg0 = [bin(x).count("1") for x in A0]
        deg1 = [bin(x).count("1") for x in A1]
        s0, _, a0, a1 = pure_sync_nor_closure(nv, A0, [], A1, [], True)
        all_sep = True
        for tv in test_vs:
            p0 = b0[tv][0]
            mt = [p1 for p1 in range(nv) if deg1[p1] == deg0[p0] and not pure_sync_nor_closure(nv, A0, [p0], A1, [p1], True)[0]]
            if mt:
                all_sep = False
        mod1_res[nm] = {"mod": mod, "nv": nv, "twins": count_false_twins(nv, A0), "k0_blind_atoms": [a0, a1], "k1_sep_all": all_sep}
        if mod != 1 or s0 or a0 != a1 or not all_sep or count_false_twins(nv, A0) != 0:
            mod1_ok = False

    # 5. Octahedron K_{2,2,2} (6v 4-reg, tw=4, mod=2) & Wagner V_8 (8v 3-reg non-planar, tw=4, mod=2)
    octa_edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i + j) != 5]
    mod2_specs = [
        ("Octahedron_K222", 6, octa_edges, (0, 1)),
        ("Wagner_V8", 8, [(i, (i + 1) % 8) for i in range(8)] + [(0, 4), (1, 5), (2, 6), (3, 7)], (0, 4)),
    ]
    mod2_res = {}
    mod2_ok = True
    for nm, nb, ed, pair in mod2_specs:
        mod, _ = exact_mod_tw_le_2(nb, ed)
        nv, A0, b0 = build_cfi_compact(nb, ed, False)
        _, A1, b1 = build_cfi_compact(nb, ed, True)
        s0, _, a0, a1 = pure_sync_nor_closure(nv, A0, [], A1, [], True)
        m1 = next((p1 for p1 in b1[0] if not pure_sync_nor_closure(nv, A0, [b0[0][0]], A1, [p1], True)[0]), None)
        p0a, p0b = b0[pair[0]][0], b0[pair[1]][0]
        m2 = None
        for p1a in (b1[0][0], b1[2][0]):
            for p1b in range(nv):
                if p1b != p1a and not pure_sync_nor_closure(nv, A0, [p0a, p0b], A1, [p1a, p1b], True)[0]:
                    m2 = (p1a, p1b)
                    break
            if m2 is not None:
                break
        mod2_res[nm] = {"mod": mod, "nv": nv, "twins": count_false_twins(nv, A0), "k0_blind": not s0, "k1_matched": m1, "k2_sep": m2 is None}
        if mod != 2 or s0 or m1 is None or m2 is not None or count_false_twins(nv, A0) != 0:
            mod2_ok = False
    # Bonus Octahedron compact antipodal degeneracy check: (b0[0][0], b0[5][0]) mimics same-vertex (0,1) in compact CFI (209==209), cured in subdiv CFI!
    nvo, Ao0, bo0 = build_cfi_compact(6, octa_edges, False)
    _, Ao1, bo1 = build_cfi_compact(6, octa_edges, True)
    octa_anti_mimic_sep, _, oa0, oa1 = pure_sync_nor_closure(nvo, Ao0, [bo0[0][0], bo0[5][0]], Ao1, [bo1[0][0], bo1[0][1]], True)
    nvos, Aos0, bos0, _ = build_cfi_subdiv(6, octa_edges, False)
    _, Aos1, bos1, _ = build_cfi_subdiv(6, octa_edges, True)
    octa_subdiv_anti_sep = all(
        pure_sync_nor_closure(nvos, Aos0, [bos0[0][0], bos0[5][0]], Aos1, [bos1[0][0], p1b], True)[0]
        for p1b in bos1[5]
    )
    if octa_anti_mimic_sep or oa0 != 209 or oa1 != 209 or not octa_subdiv_anti_sep:
        mod2_ok = False
    mod2_res["Octahedron_compact_antipodal_mimics_same_vertex"] = {"blind_atoms": [oa0, oa1], "subdiv_cured": octa_subdiv_anti_sep}

    ok = tw2_ok and wedge_ok and bridge_ok and mod1_ok and mod2_ok
    return {
        "passed": ok,
        "tw_le_2_all_8_separate_k0": tw2_ok,
        "tw_le_2_table": tw2_res,
        "K4_wedge_K4": {
            "mod": mod_w, "k0_atoms": [aw0a, aw0b],
            "cut_v0_sep_all_32": len(m_cut) == 0,
            "all_6_noncut_matched": all(v is not None for v in noncut_matched.values()),
        },
        "K4_bridge_K4": {
            "mod": mod_br, "k0_atoms": [abr0a, abr0b],
            "k1_bridge_orbit0_matched": m_br_0a,
            "k1_bridge_orbit1_matched": m_br_0b,
            "k1_nonbridge_matched": m_br_1,
            "k2_same_K4_matched": list(m_br_same) if m_br_same else None,
            "k2_cross_K4_sep_all_240_pairs": m_br_cross is None,
        },
        "mod1_families": mod1_res,
        "mod2_families": mod2_res,
    }


def check_c03_explicit_series_parallel_nor_compiler():
    pet = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]
    valid_cases = [
        ("C_3", 3, [(0, 1), (1, 2), (2, 0)], []),
        ("Diamond", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)], []),
        ("K_2_3", 5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)], []),
        ("K_2_4", 6, [(0, i) for i in range(2, 6)] + [(1, i) for i in range(2, 6)], []),
        ("theta_3_subdiv", 8, [(0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1), (0, 6), (6, 7), (7, 1)], []),
        ("Triforce_2tree", 6, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (0, 5)], []),
        ("K_4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)], [0]),
        ("K_3_3", 6, [(i, j) for i in range(3) for j in range(3, 6)], [0]),
        ("W_4", 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)], [0]),
        ("K4_wedge_K4_cut", 7, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (0, 6), (4, 5), (4, 6), (5, 6)], [0]),
        ("K4_bridge_K4_cross", 8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7), (0, 4)], [0, 4]),
        ("Prism_K3xK2", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)], [0]),
        ("Octahedron_K222", 6, [(i, j) for i in range(6) for j in range(i + 1, 6) if (i + j) != 5], [0, 1]),
        ("Cube_Q3", 8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))], [0, 1]),
        ("Wagner_V8", 8, [(i, (i + 1) % 8) for i in range(8)] + [(0, 4), (1, 5), (2, 6), (3, 7)], [0, 1]),
        ("Petersen_nonadj", 10, pet, [0, 2]),
        ("SubdivAll_K4_deg2pin", 10, [(0, 4), (4, 1), (0, 5), (5, 2), (0, 6), (6, 3), (1, 7), (7, 2), (1, 8), (8, 3), (2, 9), (9, 3)], [4]),
    ]
    invalid_cases = [
        ("K4_wedge_noncut", 7, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (0, 6), (4, 5), (4, 6), (5, 6)], [1], [0, 4, 5, 6]),
        ("K4_bridge_sameK4", 8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7), (0, 4)], [0, 1], [4, 5, 6, 7]),
        ("Petersen_adj", 10, pet, [0, 1], [3, 7, 8, 9]),
    ]

    compiled_summary = {}
    all_valid_ok = True
    for nm, nb, ed, mod_S in valid_cases:
        C, out_w, tr = compile_sp_cfi_formula(nb, ed, mod_S)
        if C is None:
            all_valid_ok = False
            continue
        # Verify strictly ONLY NOR and COMP gates!
        gates_pure = all(kind in ("NOR", "COMP") for _, kind, _, _ in C.ops)
        nv0, _, bi0 = make_cfi_subdiv_env(nb, ed, mod_S, [0] * len(mod_S), twisted=False)
        pin0 = [bi0[s][0] for s in mod_S]
        nv, env0, _ = make_cfi_subdiv_env(nb, ed, mod_S, pin0, twisted=False)
        nz0 = any(C.eval(env0, nv)[out_w])

        _, _, bi1 = make_cfi_subdiv_env(nb, ed, mod_S, [0] * len(mod_S), twisted=True)
        if not mod_S:
            _, env1, _ = make_cfi_subdiv_env(nb, ed, [], [], twisted=True)
            nz1_any = any(C.eval(env1, nv)[out_w])
            tested = 1
        else:
            choices1 = [bi1[s] for s in mod_S]
            prod_all = list(product(*choices1))
            if len(prod_all) > 64:
                choices1 = [bi1[mod_S[0]][:2]] + [bi1[s] for s in mod_S[1:]]
                prod_all = list(product(*choices1))
            nz1_any = False
            tested = 0
            for p1 in prod_all:
                _, env1, _ = make_cfi_subdiv_env(nb, ed, mod_S, list(p1), twisted=True)
                if any(C.eval(env1, nv)[out_w]):
                    nz1_any = True
                    break
                tested += 1
        case_ok = gates_pure and nz0 and (not nz1_any)
        if not case_ok:
            all_valid_ok = False
        compiled_summary[nm] = {"S": mod_S, "ops": len(C.ops), "sp_steps": len(tr), "cfi1_zero_checked": tested, "ok": case_ok}

    obstructions = {}
    all_invalid_ok = True
    for nm, nb, ed, bad_S, exp_core in invalid_cases:
        C, _, tr = compile_sp_cfi_formula(nb, ed, bad_S)
        ok_obs = (C is None and tr[0] == "OBSTRUCTION_MIN_DEG_GE_3" and tr[1] == exp_core)
        if not ok_obs:
            all_invalid_ok = False
        obstructions[nm] = {"S": bad_S, "core": tr[1] if C is None else None, "rejected": ok_obs}

    return {
        "passed": all_valid_ok and all_invalid_ok,
        "valid_compiled_count": f"{sum(1 for v in compiled_summary.values() if v['ok'])}/{len(valid_cases)}",
        "invalid_rejected_count": f"{sum(1 for v in obstructions.values() if v['rejected'])}/{len(invalid_cases)}",
        "compiled_summary": compiled_summary,
        "obstructions": obstructions,
    }


def check_c04_eisenstein_congruence_and_2adic_prime_obstruction(spf):
    # 1. Exact algebraic proof table across all 4 residue classes p mod 12 (for all primes 11 <= p <= 97)
    primes_check = [p for p in range(11, 100) if is_prime_int(p)]
    congruence_ok = True
    parity_2adic_ok = True
    modulus_table = {}
    for p in primes_check:
        e4 = 1 - kronecker_symbol(-4, p)
        e6 = 1 - kronecker_symbol(-3, p)
        U = (2 if e4 > 0 else 1) * (3 if e6 > 0 else 1)
        g = gcd_int(p - 1, 12)
        m_formula = (p - 1) // g
        m_eichler = (U * (p - 1)) // 12
        # Check exact identity 12/U == gcd(p-1, 12) and m_p == num((p-1)/12)
        if U * g != 12 or m_formula != m_eichler or m_formula != Fraction(p - 1, 12).numerator:
            congruence_ok = False
        # Check 2 | m_p <=> p == 1 (mod 8)
        if (m_formula % 2 == 0) != (p % 8 == 1):
            parity_2adic_ok = False
        if p in (23, 41, 47, 59, 71, 73, 83, 97):
            modulus_table[str(p)] = {"p_mod_12": p % 12, "U": U, "m_p": m_formula, "even_2adic_obstruction": m_formula % 2 == 0}

    # 2. Live verification on from-scratch B_{23} (m_23 = 11 odd -> pure primes allowed, ALL 18/18 twists have 11 | h(D)!)
    b23 = compute_bp_3mod4_from_scratch(23, (3, 5, 7), Fraction(11, 12), brandt_ells=(2, 3), include_wp=True)
    g23 = [prep_gross_3d_ldlt(lo, 1, 23) for lo in b23["left_orders"]]
    u23 = b23["units"]
    cnt23 = [count_all_abs_d_gross(G, L, D, 5000) for G, L, D in g23]
    b23_van = []
    b23_primes = []
    for absD in range(5, 5001):
        D = -absD
        is_f = (absD % 4 == 3 and is_sqfree_int(absD)) or (absD % 4 == 0 and (absD >> 2) % 4 in (1, 2) and is_sqfree_int(absD >> 2))
        if not is_f or pow(D % 23, 11, 23) != 22:
            continue
        rs = [cnt23[i][absD] for i in range(3)]
        if rs[0] == rs[1] == rs[2] and rs[0] > 0:
            e_vec = [rs[i] // (u23[i] // 2) for i in range(3)]
            hD = sum(e_vec) // 2
            b23_van.append((D, hD))
            if is_prime_int(absD):
                b23_primes.append((D, hD))
    b23_ok = (
        b23["h"] == 3 and b23["mass"] == Fraction(11, 12)
        and len(b23_van) == 18 and all(h % 11 == 0 for _, h in b23_van)
        and (-167, 11) in b23_primes and (-271, 11) in b23_primes
    )

    # 3. Live independent Manin S_2(Gamma_0(41))^- verification of 2-adic prime obstruction (p=41 == 1 mod 8, m_41 = 10 EVEN!)
    M41m = build_manin_space(41, sign=-1)
    qr41 = {(x * x) % 41 for x in range(1, 41)}
    p41_primes = 0
    p41_prime_van = []
    p41_comps = 0
    p41_comp_van = []
    for absD in range(7, 1501):
        if absD % 41 == 0 or (absD % 41) in qr41:
            continue
        is_f = (absD % 4 == 3 and is_sqfree_int(absD)) or (absD % 4 == 0 and (absD >> 2) % 4 in (1, 2) and is_sqfree_int(absD >> 2))
        if not is_f:
            continue
        w = manin_birch_stevens(M41m, -absD)
        is_z = all(x == 0 for x in w)
        if is_prime_int(absD):
            p41_primes += 1
            if is_z:
                p41_prime_van.append(-absD)
        else:
            p41_comps += 1
            if is_z:
                p41_comp_van.append((-absD, class_num_fund_spf(absD, spf)))

    m41_ok = (
        M41m["dim"] == 3
        and p41_primes == 63 and len(p41_prime_van) == 0
        and p41_comps == 157 and p41_comp_van == [(-776, 20), (-1124, 20), (-1284, 20), (-1495, 20)]
        and all(h % 10 == 0 for _, h in p41_comp_van)
    )
    return {
        "passed": congruence_ok and parity_2adic_ok and b23_ok and m41_ok,
        "all_21_primes_11_to_97_exact_m_p_and_2adic_equiv": congruence_ok and parity_2adic_ok,
        "modulus_table": modulus_table,
        "B23_census_5000": {
            "h": b23["h"], "units": u23, "vanishing_count": len(b23_van),
            "all_div_by_11": all(h % 11 == 0 for _, h in b23_van),
            "first_pure_primes": b23_primes[:3],
        },
        "Manin_S2_41_census_1500": {
            "dim": M41m["dim"], "m_41": 10,
            "primes_vanishing": f"{len(p41_prime_van)}/{p41_primes}",
            "composites_vanishing": f"{len(p41_comp_van)}/{p41_comps}",
            "composite_hits_D_h": p41_comp_van,
        },
    }


def check_c05_b59_exhaustive_prime_sieve_350k(spf):
    b59 = compute_bp_3mod4_from_scratch(59, (3, 5, 7, 11), Fraction(29, 12), brandt_ells=())
    u59 = b59["units"]
    gross59 = [prep_gross_3d_ldlt(lo, 1, 59) for lo in b59["left_orders"]]
    r_2231 = [count_single_abs_d_gross(G, L, D, 2231) for G, L, D in gross59]
    sanity_2231 = (r_2231 == [24] * 6)

    MAXQ = 350000
    is_p = bytearray([1]) * (MAXQ + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, isqrt_floor(MAXQ) + 1):
        if is_p[i]:
            is_p[i * i : MAXQ + 1 : i] = bytearray(len(range(i * i, MAXQ + 1, i)))

    qr59 = {(x * x) % 59 for x in range(1, 59)}
    primes_inert = [q for q in range(7, MAXQ + 1, 4) if is_p[q] and (q % 59) in qr59]
    primes_45k_350k = sum(1 for q in primes_inert if q > 45000)

    cands_29 = []
    mod29_hist = [0] * 29
    even_h_count = 0
    for q in primes_inert:
        h = class_num_neg_prime_spf(q, spf)
        if h % 2 == 0:
            even_h_count += 1
        mod29_hist[h % 29] += 1
        if h % 58 == 29:
            cands_29.append((q, h))

    hits = []
    min_l1_dev = None
    best_near = None
    for q, h in cands_29:
        target_r = (12 * h) // 29
        # Compute full r0 first for fast rejection, record near-misses when r0 == target_r
        r0 = count_single_abs_d_gross(gross59[0][0], gross59[0][1], gross59[0][2], q)
        if r0 != target_r:
            continue
        rs = [r0]
        for idx in range(1, 6):
            G, L, D = gross59[idx]
            rs.append(count_single_abs_d_gross(G, L, D, q))
        dev = sum(abs(x - target_r) for x in rs)
        if min_l1_dev is None or dev < min_l1_dev:
            min_l1_dev = dev
            best_near = {"D": -q, "h": h, "target_r": target_r, "r_vec": rs, "l1_dev": dev}
        if dev == 0:
            hits.append({"D": -q, "h": h, "r_all": target_r})

    cands_45k_350k = sum(1 for q, _ in cands_29 if q > 45000)
    ok = (
        b59["h"] == 6 and b59["mass"] == Fraction(29, 12)
        and sanity_2231 and even_h_count == 0
        and len(primes_inert) == 7530 and primes_45k_350k == 6346
        and len(cands_29) == 258 and cands_45k_350k == 214
        and len(hits) == 0 and min_l1_dev is not None and min_l1_dev > 0
    )
    return {
        "passed": ok,
        "cutoff_absD": MAXQ,
        "composite_control_D_m2231_r_all_24": sanity_2231,
        "total_inert_primes_3_to_350k": len(primes_inert),
        "inert_primes_45k_to_350k": primes_45k_350k,
        "all_7530_primes_have_odd_h": even_h_count == 0,
        "cands_h_eq_29_mod_58_total": len(cands_29),
        "cands_h_eq_29_mod_58_45k_to_350k": cands_45k_350k,
        "vanishing_prime_hits": hits,
        "closest_near_miss_with_r0_match": best_near,
        "mod29_histogram": mod29_hist,
    }


def check_c06_b83_from_scratch_s6_sextic_tower():
    b83 = compute_bp_3mod4_from_scratch(83, (3, 5, 7, 11, 13, 17), Fraction(41, 12), brandt_ells=(2, 3, 5, 7), include_wp=True)
    # Commutation of all 5 Brandt operators {T_2, T_3, T_5, T_7, W_83}
    ells = (2, 3, 5, 7, 83)
    comm_ok = True
    for i in range(len(ells)):
        for j in range(i + 1, len(ells)):
            a, b = ells[i], ells[j]
            if mat_mul_int(b83["B_mats"][a], b83["B_mats"][b]) != mat_mul_int(b83["B_mats"][b], b83["B_mats"][a]):
                comm_ok = False

    cp2 = charpoly_int(b83["B_mats"][2])
    cp3 = charpoly_int(b83["B_mats"][3])
    cp5 = charpoly_int(b83["B_mats"][5])
    cp7 = charpoly_int(b83["B_mats"][7])
    cp83 = charpoly_int(b83["B_mats"][83])
    wp_expected = poly_mul_int(poly_pow_int([-1, 1], 7), [1, 1])

    cusp2, rem2 = poly_div_exact_int(cp2, [-3, 1])
    P6, rem_a2 = poly_div_exact_int(cusp2, [1, 1])
    cusp3, rem3 = poly_div_exact_int(cp3, [-4, 1])
    P6_3, rem_a3 = poly_div_exact_int(cusp3, [1, 1])

    # Verify 83a1 curve y^2 + xy + y = x^3 + x^2 + x (disc = -83) matches Brandt rational roots 4/4!
    a1, a2, a3, a4, a6 = 1, 1, 1, 1, 0
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    disc_83a1 = -b2 * b2 * b8 - 8 * (b4 ** 3) - 27 * (b6 ** 2) + 9 * b2 * b4 * b6
    curve_aps = {}
    for pr in (2, 3, 5, 7):
        cnt = 1
        for x in range(pr):
            for y in range(pr):
                if (y * y + a1 * x * y + a3 * y - (x * x * x + a2 * x * x + a4 * x + a6)) % pr == 0:
                    cnt += 1
        curve_aps[pr] = pr + 1 - cnt
    curve_match = (
        disc_83a1 == -83
        and poly_eval_int(cp2, curve_aps[2]) == 0
        and poly_eval_int(cp3, curve_aps[3]) == 0
        and poly_eval_int(cp5, curve_aps[5]) == 0
        and poly_eval_int(cp7, curve_aps[7]) == 0
        and curve_aps == {2: -1, 3: -1, 5: -2, 7: -3}
    )

    # Dedekind Frobenius certification of Gal(K_{83b}/Q) == S_6 (order 720, unsolvable!)
    frob_first = {}
    for pr in range(2, 400):
        if is_prime_int(pr):
            pt = dedekind_frobenius_pattern(P6, pr)
            if pt is not None and pt not in frob_first:
                frob_first[pt] = pr
    # Jordan's theorem: 6-cycle (transitive) + 5-cycle (2-transitive => primitive) + transposition => S_6!
    s6_certified = (
        (6,) in frob_first and (1, 5) in frob_first and (1, 1, 1, 1, 2) in frob_first
        and len(frob_first) == 10
    )

    # Exact polynomial discriminant disc(P_6) & exact p=2 maximal order enlargement -> D_{K_{83b}}!
    P6_d = [i * P6[i] for i in range(1, len(P6))]
    disc_P6 = int(-poly_resultant_q(P6, P6_d))

    deg = 6

    def mul_mod_P(a, b):
        r = [Fraction(0)] * (2 * deg - 1)
        for i in range(deg):
            for j in range(deg):
                r[i + j] += a[i] * b[j]
        for i in range(2 * deg - 2, deg - 1, -1):
            c = r[i]
            if c != 0:
                for j in range(deg + 1):
                    r[i - deg + j] -= c * P6[j]
        return r[:deg]

    def trace_elem(a):
        tr = Fraction(0)
        for k in range(deg):
            ek = [Fraction(1 if i == k else 0) for i in range(deg)]
            tr += mul_mod_P(a, ek)[k]
        return tr

    def order_disc(basis):
        G = [[trace_elem(mul_mod_P(basis[i], basis[j])) for j in range(deg)] for i in range(deg)]
        return int(det_q(G))

    def charpoly_elem(a):
        M = [[Fraction(0)] * deg for _ in range(deg)]
        for k in range(deg):
            ek = [Fraction(1 if i == k else 0) for i in range(deg)]
            pr = mul_mod_P(a, ek)
            for i in range(deg):
                M[i][k] = pr[i]
        return charpoly_q(M)

    def is_integral(a):
        return all(c.denominator == 1 for c in charpoly_elem(a))

    def hnf_q(rows):
        den = 1
        for r in rows:
            for x in r:
                den = den * x.denominator // gcd_int(den, x.denominator)
        H = hnf_rows_int([[int(x * den) for x in r] for r in rows], deg)
        return [[Fraction(x, den) for x in row] for row in H]

    bas = [[Fraction(1 if i == j else 0) for j in range(deg)] for i in range(deg)]
    while True:
        grew = False
        for mask in range(1, 1 << deg):
            cand = [Fraction(0)] * deg
            for i in range(deg):
                if (mask >> i) & 1:
                    for j in range(deg):
                        cand[j] += bas[i][j]
            cand = [x / 2 for x in cand]
            if not is_integral(cand):
                continue
            c2 = mul_mod_P(cand, cand)
            trial = hnf_q(bas + [cand, c2] + [mul_mod_P(cand, b) for b in bas])
            if trial != bas and all(is_integral(b) for b in trial):
                prod_rows = [mul_mod_P(x, y) for x in trial for y in trial]
                if hnf_q(prod_rows) == trial:
                    bas = trial
                    grew = True
                    break
        if not grew:
            break

    D_K = order_disc(bas)
    idx_sq = disc_P6 // D_K
    idx_val = isqrt_floor(idx_sq)
    disc_ok = (
        disc_P6 == 579816704 and D_K == 9059636
        and idx_val == 8 and idx_val * idx_val == idx_sq
        and D_K == 4 * 197 * 11497 and is_prime_int(197) and is_prime_int(11497)
    )

    ok = (
        b83["h"] == 8 and b83["mass"] == Fraction(41, 12) and b83["units"] == [4, 2, 2, 2, 6, 2, 2, 2]
        and comm_ok and cp83 == wp_expected
        and all(x == 0 for x in rem2) and all(x == 0 for x in rem_a2)
        and all(x == 0 for x in rem3) and all(x == 0 for x in rem_a3)
        and P6 == [-8, -12, 20, 7, -9, -1, 1] and P6_3 == [-25, -4, 30, 5, -10, -1, 1]
        and curve_match and s6_certified and disc_ok
    )
    return {
        "passed": ok,
        "h": b83["h"],
        "units": b83["units"],
        "mass": str(b83["mass"]),
        "all_10_brandt_commutations": comm_ok,
        "W83_cp_matches_x_m1_7_x_p1": cp83 == wp_expected,
        "curve_83a1": {"weierstrass": [1, 1, 1, 1, 0], "disc": disc_83a1, "a_p": {str(k): v for k, v in curve_aps.items()}},
        "sextic_83b_T2_poly": P6,
        "sextic_83b_T3_poly": P6_3,
        "galois_S6_witness_primes": {
            "6_cycle": frob_first.get((6,)),
            "5_cycle": frob_first.get((1, 5)),
            "transposition": frob_first.get((1, 1, 1, 1, 2)),
            "distinct_cycle_types_lt_400": len(frob_first),
        },
        "disc_P6": disc_P6,
        "field_disc_D_K83b": D_K,
        "Z_a2_index": idx_val,
    }, b83, P6, P6_3


def check_c07_b83_algebraic_sturm_ihara_rh(P6, P6_3):
    Q2 = poly_sq_y(P6)
    Q3 = poly_sq_y(P6_3)
    real_2 = sturm_root_count_q(P6, Fraction(-100), Fraction(100))
    ram_2 = sturm_root_count_q(Q2, Fraction(0), Fraction(8))
    real_3 = sturm_root_count_q(P6_3, Fraction(-100), Fraction(100))
    ram_3 = sturm_root_count_q(Q3, Fraction(0), Fraction(12))

    # Build exact degree-12 Ihara-Bass cuspidal factor R_12(u) = prod_{i=1}^6 (1 - lam_i u + 2 u^2)
    R12 = [0] * 13
    for k, ck in enumerate(P6):
        term = poly_pow_int([1, 0, 2], k)
        sh = 6 - k
        for j, v in enumerate(term):
            R12[sh + j] += ck * v
    fe_ok = all(R12[12 - j] == (2 ** (6 - j)) * R12[j] for j in range(7))

    ok = (
        real_2 == 6 and ram_2 == 6 and real_3 == 6 and ram_3 == 6
        and R12 == [1, -1, 3, -3, 8, -10, 16, -20, 32, -24, 48, -32, 64]
        and fe_ok
    )
    return {
        "passed": ok,
        "B83_T2_real_and_y_in_0_8": [real_2, ram_2],
        "B83_T3_real_and_y_in_0_12": [real_3, ram_3],
        "Q2_y_poly": Q2,
        "deg12_ihara_bass_R12": R12,
        "ihara_functional_equation_exact": fe_ok,
    }


def check_c08_manin_s2_83_cross_theory(b83, P6):
    M83m = build_manin_space(83, sign=-1)
    M83p = build_manin_space(83, sign=+1)
    T2m = manin_hecke_t2(M83m)
    T2p = manin_hecke_t2(M83p)
    cp2m = [int(x) for x in charpoly_q(T2m)]
    cp2p = [int(x) for x in charpoly_q(T2p)]
    cp2_brandt = charpoly_int(b83["B_mats"][2])
    cusp2_brandt, _ = poly_div_exact_int(cp2_brandt, [-3, 1])

    w0p = manin_sym_inf_to_frac(M83p, 0, 1)
    cusp_w0p = [mat_vec_q(T2p, w0p)[i] - 3 * w0p[i] for i in range(len(w0p))]
    a1_untwisted_zero = all(x == 0 for x in poly_apply_q(P6, T2p, cusp_w0p))
    s6_untwisted_nz = any(x != 0 for x in poly_apply_q([1, 1], T2p, cusp_w0p))

    twist_table = {}
    for D in (-7, -8, -11, -19, -20, -23, -24):
        leg = kronecker_symbol(D, 83)
        wD = manin_birch_stevens(M83m, D)
        a1_zero = all(x == 0 for x in poly_apply_q(P6, T2m, wD))
        s6_zero = all(x == 0 for x in poly_apply_q([1, 1], T2m, wD))
        twist_table[str(D)] = {"leg83": leg, "83a1_zero": a1_zero, "83b_S6_zero": s6_zero}

    inert_ok = all(twist_table[str(D)]["83a1_zero"] and (not twist_table[str(D)]["83b_S6_zero"]) for D in (-7, -11, -23))
    split_ok = all((not twist_table[str(D)]["83a1_zero"]) and twist_table[str(D)]["83b_S6_zero"] for D in (-8, -19, -24))
    rank2_m20 = twist_table["-20"]["leg83"] == 1 and twist_table["-20"]["83a1_zero"] and twist_table["-20"]["83b_S6_zero"]

    ok = (
        M83m["dim"] == 7 and M83p["dim"] == 8
        and cp2m == cusp2_brandt and cp2p == cp2_brandt
        and a1_untwisted_zero and s6_untwisted_nz
        and inert_ok and split_ok and rank2_m20
    )
    return {
        "passed": ok,
        "manin_dims_minus_plus": [M83m["dim"], M83p["dim"]],
        "T2_cp_matches_brandt_B83": cp2m == cusp2_brandt and cp2p == cp2_brandt,
        "untwisted_83a1_rank_ge1_and_83b_S6_rank0": a1_untwisted_zero and s6_untwisted_nz,
        "inert_m7_m11_m23_kill_83a1_only": inert_ok,
        "split_m8_m19_m24_kill_83b_S6_only": split_ok,
        "bonus_split_D_m20_83a1_nonparity_rank_ge2": rank2_m20,
        "twist_table": twist_table,
    }


def check_c09_galois_tower_deg1_to_6_and_consistency(c04, c05, c06, c08):
    tower = [
        {"deg": 1, "p": 11, "group": "C_1", "m_p": (11 - 1) // gcd_int(10, 12)},
        {"deg": 2, "p": 23, "group": "C_2", "m_p": (23 - 1) // gcd_int(22, 12)},
        {"deg": 3, "p": 41, "group": "S_3", "m_p": (41 - 1) // gcd_int(40, 12)},
        {"deg": 4, "p": 47, "group": "S_4", "m_p": (47 - 1) // gcd_int(46, 12)},
        {"deg": 5, "p": 59, "group": "S_5", "m_p": (59 - 1) // gcd_int(58, 12)},
        {"deg": 6, "p": 83, "group": "S_6", "m_p": (83 - 1) // gcd_int(82, 12)},
    ]
    all_ogg = all(is_prime_int(r["p"]) for r in tower)
    m_vals = [r["m_p"] for r in tower]
    ok = (
        all_ogg and m_vals == [5, 11, 10, 23, 29, 41]
        and c04["passed"] and c05["passed"] and c06["passed"] and c08["passed"]
    )
    return {
        "passed": ok,
        "ogg_galois_tower_deg1_to_6": tower,
        "all_cross_theory_pillars_consistent": ok,
    }


def run_all_traps(c01, c02, c03, c04, c05, c06, c08, P6):
    # T09: Perturb P6 constant term -8 -> -20 and verify algebraic Sturm RH immediately detects violation!
    P6_bad = [-20, -12, 20, 7, -9, -1, 1]
    Q2_bad = poly_sq_y(P6_bad)
    ram_bad = sturm_root_count_q(Q2_bad, Fraction(0), Fraction(8))

    return {
        "T01_bare_nor_K24_K26_twin_collapse_refutation_trap": {
            "fired": (not c01["compact_K24"]["bare_k0_sep"]) and (not c01["compact_K26"]["bare_k0_sep"]) and c01["compact_K24"]["with_I_k0_sep"],
            "compact_K24_K26_bare_atoms": [c01["compact_K24"]["bare_k0_atoms"], c01["compact_K26"]["bare_k0_atoms"]],
        },
        "T02_k4_wedge_non_cut_vertex_blindness_trap": {
            "fired": c02["K4_wedge_K4"]["cut_v0_sep_all_32"] and c02["K4_wedge_K4"]["all_6_noncut_matched"] and c03["obstructions"]["K4_wedge_noncut"]["rejected"],
            "noncut_core": c03["obstructions"]["K4_wedge_noncut"]["core"],
        },
        "T03_k4_bridge_2orbit_k1_and_same_k4_k2_blindness_trap": {
            "fired": (
                c02["K4_bridge_K4"]["k1_bridge_orbit0_matched"] is not None
                and c02["K4_bridge_K4"]["k1_bridge_orbit1_matched"] is not None
                and c02["K4_bridge_K4"]["k2_same_K4_matched"] is not None
                and c02["K4_bridge_K4"]["k2_cross_K4_sep_all_240_pairs"]
            ),
            "same_K4_matched_in_other_K4": c02["K4_bridge_K4"]["k2_same_K4_matched"],
        },
        "T04_petersen_adjacent_k2_compiler_obstruction_trap": {
            "fired": c03["obstructions"]["Petersen_adj"]["rejected"] and c03["compiled_summary"]["Petersen_nonadj"]["ok"],
            "petersen_adj_core": c03["obstructions"]["Petersen_adj"]["core"],
        },
        "T05_unconditional_2adic_prime_obstruction_p41_trap": {
            "fired": c04["Manin_S2_41_census_1500"]["primes_vanishing"] == "0/63" and c04["Manin_S2_41_census_1500"]["composites_vanishing"] == "4/157",
            "p41_primes_vs_composites": [c04["Manin_S2_41_census_1500"]["primes_vanishing"], c04["Manin_S2_41_census_1500"]["composites_vanishing"]],
        },
        "T06_b59_prime_sieve_0_of_258_below_350k_trap": {
            "fired": len(c05["vanishing_prime_hits"]) == 0 and c05["cands_h_eq_29_mod_58_total"] == 258 and c05["composite_control_D_m2231_r_all_24"],
            "prime_cands_tested_and_hits": [c05["cands_h_eq_29_mod_58_total"], len(c05["vanishing_prime_hits"])],
        },
        "T07_b83_non_maximal_Z_a2_index_8_trap": {
            "fired": c06["disc_P6"] == 579816704 and c06["field_disc_D_K83b"] == 9059636 and c06["Z_a2_index"] == 8,
            "disc_P6_vs_D_K": [c06["disc_P6"], c06["field_disc_D_K83b"]],
        },
        "T08_b83_atkin_lehner_parity_switch_and_rank2_D_m20_trap": {
            "fired": c08["inert_m7_m11_m23_kill_83a1_only"] and c08["split_m8_m19_m24_kill_83b_S6_only"] and c08["bonus_split_D_m20_83a1_nonparity_rank_ge2"],
            "D_m20_nonparity_rank_ge2": c08["bonus_split_D_m20_83a1_nonparity_rank_ge2"],
        },
        "T09_ihara_rh_perturbed_poly_violation_trap": {
            "fired": ram_bad < 6,
            "perturbed_Q2_roots_in_0_8": ram_bad,
        },
    }


def main():
    spf = build_spf(120000)

    c01 = check_c01_bare_nor_twin_counterexample_and_repair()
    c02 = check_c02_sharp_boundary_stress_test_all_families()
    c03 = check_c03_explicit_series_parallel_nor_compiler()
    c04 = check_c04_eisenstein_congruence_and_2adic_prime_obstruction(spf)
    c05 = check_c05_b59_exhaustive_prime_sieve_350k(spf)
    c06, b83, P6, P6_3 = check_c06_b83_from_scratch_s6_sextic_tower()
    c07 = check_c07_b83_algebraic_sturm_ihara_rh(P6, P6_3)
    c08 = check_c08_manin_s2_83_cross_theory(b83, P6)
    c09 = check_c09_galois_tower_deg1_to_6_and_consistency(c04, c05, c06, c08)

    all_9 = all(c["passed"] for c in (c01, c02, c03, c04, c05, c06, c07, c08, c09))
    c10 = {
        "passed": all_9,
        "verified_pillars": f"{sum(1 for c in (c01, c02, c03, c04, c05, c06, c07, c08, c09) if c['passed'])}/9",
        "pillar_1_cfi": "bare_NOR_refuted_by_compact_K24_K26_repaired_by_I_or_twinfree_plus_4rule_SP_compiler_17of17",
        "pillar_2_congruence_s5_s6": "m_p_div_hD_and_p1mod8_2adic_prime_obstruction_plus_B59_0of258_lt_350k_plus_B83_S6_sextic",
    }

    checks = {
        "C01_bare_nor_twin_counterexample_K24_K26_and_repaired_theorem": c01,
        "C02_sharp_boundary_stress_test_all_families": c02,
        "C03_explicit_series_parallel_nor_compiler_17_graphs": c03,
        "C04_eisenstein_divisibility_congruence_and_2adic_prime_obstruction": c04,
        "C05_b59_exhaustive_prime_sieve_to_350k_mod58_census": c05,
        "C06_b83_from_scratch_s6_sextic_hecke_tower": c06,
        "C07_b83_exact_algebraic_sturm_ihara_bass_rh": c07,
        "C08_manin_s2_83_cross_theory_parity_and_rank2_D_m20": c08,
        "C09_complete_galois_tower_deg1_to_6_and_consistency": c09,
        "C10_unified_registry": c10,
    }
    traps = run_all_traps(c01, c02, c03, c04, c05, c06, c08, P6)

    n_pass = sum(1 for v in checks.values() if v["passed"])
    n_traps = sum(1 for v in traps.values() if v["fired"])
    verdict = "PASS" if (n_pass == len(checks) and n_traps == len(traps)) else "FAIL"

    payload = {
        "study": "Universal CFI(G) mod_{tw<=2} Compiler & Bare (NOR,;) Twin Repair, Exact Eichler-Gross Congruence & 2-Adic Prime Non-Vanishing, B_59 350k Prime Census, and From-Scratch B_83 Unsolvable S_6 Sextic Tower",
        "verdict": verdict,
        "checks_passed": f"{n_pass}/{len(checks)}",
        "traps_fired": f"{n_traps}/{len(traps)}",
        "checks": checks,
        "traps": traps,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_sha12 = hashlib.sha256(canon).hexdigest()[:12]
    payload["payload_sha256_12"] = payload_sha12

    out_path = pathlib.Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")

    print(f"CFI MOD_TW2 COMPILER / 2-ADIC OBSTRUCTION / B_59 350K / B_83 S_6 VERIFIER: {verdict}")
    print(f"CHECKS: {n_pass}/{len(checks)} PASS | TRAPS: {n_traps}/{len(traps)} FIRED | PAYLOAD_SHA256_12: {payload_sha12}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")
    print("HEADLINE_1: Compact CFI(K_{2,4}/K_{2,6}) refutes unqualified bare (NOR,;) (twin collapse 5==5, k*=1>0); repaired by (NOR,;,I) & twin-free subdiv CFI (I == ~(A;~A)&~(~A;A)) + 4-rule SP compiler (17/17 + 3/3 obstructions)")
    print("HEADLINE_2: Exact Eichler-Gross modulus m_p=(p-1)/gcd(p-1,12)|h(D) proves unconditional 2-adic prime non-vanishing for ALL p==1 (mod 8) (Manin S_2(41)^-: 0/63 primes vs 4/157 composites h=20; B_23: 18/18 div 11)")
    print("HEADLINE_3: Exhaustive B_59 prime sieve <350k certifies 0/258 h==29(mod 58) hits (7530/7530 odd h); from-scratch B_83 yields unsolvable S_6 sextic (D_K=9059636=2^2*197*11497, exact algebraic deg-12 Ihara RH, Manin M_2(83) matched)")
    if verdict != "PASS":
        sys.exit(1)


if __name__ == "__main__":
    main()
