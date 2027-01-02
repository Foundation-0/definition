#!/usr/bin/env python3
"""Independent certificates for the four-pillar audit. Python 3.10+, no file input.

Read main() for the call order. Unprefixed arithmetic is shared only inside
this standalone verifier. Polynomials use constant coefficient first.
    quaternion, tower2  -- integral ideal multipliers, field and graph tests
    a1_*, root_trace    -- lag-one laws and Lie traces
    h3_*                -- rational inertia, covers and binary codes
    l4_*                -- relational closure and complete finite censuses
"""

from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import gcd, isqrt, comb
from collections import Counter, defaultdict
from functools import cache


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def exact(a, b=1):
    z, r = divmod(a, b)
    check(r == 0, ("nonexact quotient", a, b))
    return int(z)


def eye(n):
    return [[int(r == c) for c in range(n)] for r in range(n)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def mm(A, B):
    cols = list(zip(*B, strict=True))
    return [[dot(row, c) for c in cols] for row in A]


def charpoly(A):
    """Leading blocks by Schur complement with a formal Laurent expansion."""
    c = [1]
    for k, v in enumerate(A):
        col = [row[k] for row in A[:k]]
        t = [1, -v[k]]
        for j in range(k):
            t.append(-dot(v[:k], col))
            if j + 1 < k:
                col = [dot(row[:k], col) for row in A[:k]]
        c = [sum(t[i - r] * c[r] for r in range(min(i, k) + 1)) for i in range(k + 2)]
    return c[::-1]


def determinant(A):
    return (-1) ** len(A) * charpoly(A)[0]


def adj(A):
    return [
        [
            (-1) ** (i + j) * determinant([r[:i] + r[i + 1 :] for r in A[:j] + A[j + 1 :]])
            for j in range(len(A))
        ]
        for i in range(len(A))
    ]


def reduced(rows, p):
    """Canonical basis of a modular row space."""
    v = [[x % p for x in r] for r in rows]
    i = 0
    for j in range(len(rows[0])):
        k = next((k for k in range(i, len(v)) if v[k][j]), None)
        if k is not None:
            v[k], v[i] = v[i], v[k]
            u = pow(v[i][j], -1, p)
            v[i] = [x * u % p for x in v[i]]
            for k, r in enumerate(v):
                if k != i and r[j]:
                    v[k] = [(x - r[j] * y) % p for x, y in zip(r, v[i])]
            i += 1
    return tuple(map(tuple, v[:i]))


def leg(a, p):
    return {0: 0, 1: 1, p - 1: -1}[pow(a, (p - 1) // 2, p)]


def isprime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def quaternion(p):
    """Integral order table, prime-norm left ideals, and multiplier shells."""
    a = 1 if p % 4 == 3 else (2 if p % 8 == 5 else 3)
    check(isprime(p) and leg(-a, p) == -1, "local invariant at p")
    # Rows scaled to a common denominator d in coordinates 1,i,j,ij.
    d, L = {
        1: (2, [[2, 0, 0, 0], [0, 2, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1]]),
        2: (4, [[4, 0, 0, 0], [0, 4, 0, 0], [2, 0, 2, 2], [0, 1, 2, 1]]),
        3: (6, [[6, 0, 0, 0], [3, 3, 0, 0], [0, 0, 3, 3], [0, 2, 0, 2]]),
    }[a]
    D = determinant(L)
    C = list(zip(*adj(L)))
    weights = [1, a, p, a * p]
    gram = [[exact(2 * sum(x * y * w for x, y, w in zip(r, s, weights)), d * d) for r in L] for s in L]
    check(determinant(gram) == p * p, "order discriminant")

    # Crossed product K + K j with K = Q[i].
    def basis_product(u, v):
        x, y, z, w = u
        r, s, t, h = v
        vec = (
            x * r - a * y * s - p * (z * t + a * w * h),
            x * s + y * r - p * (w * t - z * h),
            x * t - a * y * h + z * r + a * w * s,
            x * h + y * t + w * r - z * s,
        )
        return tuple(exact(dot(vec, col), d * D) for col in C)

    table = [list(map(lambda v: basis_product(u, v), L)) for u in L]

    def left(u):
        return [[dot(u, z) for z in zip(*vs)] for vs in zip(*table)]

    def times(u, v):
        return mm([v], left(u))[0]

    E = eye(4)
    check(table[0] == list(map(tuple, E)), "order unit")
    check(
        all(times(times(x, y), z) == times(x, times(y, z)) for x, y, z in product(E, repeat=3)),
        "associativity on basis",
    )

    @cache
    def planes(r):
        found = set()
        for i in range(4):
            for tail in product(range(r), repeat=3 - i):
                v = (0,) * i + (1,) + tail
                if dot(v, [dot(row, v) for row in gram]) % (2 * r):
                    continue
                space = reduced([[dot(t, v) for t in zip(*b)] for b in table], r)
                check(len(space) == 2, "minimal ideal dimension")
                found.add(space)
        check(len(found) == r + 1, ("split ideals", p, r))
        return sorted(found)

    def pivots(H):
        return [next(i for i, x in enumerate(v) if x) for v in H]

    def split_check(r):
        H = planes(r)[0]
        ix = pivots(H)
        action = []
        for u in E:
            full = [times(u, row) for row in H]
            small = [[row[i] % r for i in ix] for row in full]
            check(
                all((x - y) % r == 0 for s, t in zip(full, mm(small, H)) for x, y in zip(s, t)),
                "invariant plane",
            )
            action.append(small[0] + small[1])
        check(len(reduced(action, r)) == 4, "faithful matrix action")
        for i, j in product(range(4), repeat=2):
            A, B = action[i], action[j]
            h = mm([B[:2], B[2:]], [A[:2], A[2:]])
            check(
                all((x - y) % r == 0 for x, y in zip(h[0] + h[1], mm([table[i][j]], action)[0])),
                "matrix multiplication",
            )

    if p in (47, 59, 53, 61):
        for r in (2, 3, 5, 7, 11):
            split_check(r)
        R = reduced(gram, p)
        check(len(R) == 2, "ramified trace rank")
        iv = pivots(R)
        kernel = []
        for j in set(range(4)) - set(iv):
            v = E[j][:]
            for i, row in zip(iv, R):
                v[i] = -row[j]
            kernel.append(v)
        check(
            all(not any(x % p for x in times(u, v)) for u in kernel for v in kernel),
            "ramified radical square",
        )
        check(
            all(not any(dot(row, times(u, v)) % p for row in gram) for u in E for v in kernel),
            "radical stability",
        )

    # Meet two binary forms on an exact norm shell. Work only up to ±1.
    pairs = defaultdict(list)
    last = -1

    @cache
    def shell(n):
        nonlocal last
        limit = n * d * d
        if limit > last:
            for b in range(-isqrt(limit // a), isqrt(limit // a) + 1):
                lo = isqrt(last - a * b * b) + 1 if last >= a * b * b else 0
                for x in range(lo, isqrt(limit - a * b * b) + 1):
                    pairs[x * x + a * b * b].append((x, b))
            last = limit
        out = []
        for h in range(-isqrt(limit // (a * p)), isqrt(limit // (a * p)) + 1):
            k = limit - a * p * h * h
            for z in range(-isqrt(k // p), isqrt(k // p) + 1):
                for x, y in pairs.get(k - p * z * z, ()):
                    if (x, y, z, h) <= (0, 0, 0, 0):
                        continue
                    t = tuple(x * i + y * j + z * b + h * c for i, j, b, c in C)
                    if all(m % D == 0 for m in t):
                        out.append((tuple(m // D for m in t), x))
        return out

    ideals = [(1, E)]

    # x maps J into I after division by n(J) iff all these integer
    # linear forms in x vanish modulo n(J)*det(I).
    @cache
    def tests(i, j):
        _, I = ideals[i]
        b, J = ideals[j]
        m = abs(determinant(I)) * b
        T = []
        for v in J:
            M = mm(left(v), adj(I))
            for col in zip(*M):
                g = gcd(m, *col)
                if g < m:
                    T.append((m // g, *(u // g for u in col)))
        return tuple(sorted(set(T), reverse=True))

    def count(i, j, n, trace=None):
        b = ideals[j][0]
        constraints = tests(i, j)
        total = 0
        for (x, y, z, t), s in shell(n * ideals[i][0] * b):
            if trace is not None and 2 * s != trace * d * b:
                continue
            for m, u, v, w, h in constraints:
                if (u * x + v * y + w * z + h * t) % m:
                    break
            else:
                total += 1 if trace else 2
        return total

    target = exact(F(p - 1, 12) + F(1 - leg(-3, p), 3) + F(1 - leg(-4, p), 4))
    for r in (2, 3, 5, 7, 11, 13, 17):
        if len(ideals) == target:
            break
        if p == r:
            continue
        for plane in planes(r):
            B = list(map(list, plane)) + [
                [r * x for x in row] for k, row in enumerate(E) if k not in pivots(plane)
            ]
            check(abs(determinant(B)) == r * r, "ideal covolume")
            idx = len(ideals)
            ideals.append((r, B))
            if any(count(i, idx, 1) for i in range(idx)):
                ideals.pop()
                tests.cache_clear()
            if len(ideals) == target:
                break
    check(len(ideals) == target, "class enumeration")
    u = [count(i, i, 1) for i in range(target)]
    mass = sum(F(1, t) for t in u)
    check(mass == F(p - 1, 24), "Eichler mass")
    levels = (2, 3, 5, 7, 11) if p == 61 else ((2, 3, 5, 7) if p in (47, 59) else (2, 3, 5))
    tables = {}
    for n in (1, *levels, p):
        A = [[exact(count(i, j, n), u[j]) for j in range(target)] for i in range(target)]
        check(all(sum(v) == (1 if n in (1, p) else n + 1) for v in A), ("row sums", p, n, A))
        check(
            all(A[i][j] * u[j] == A[j][i] * u[i] for i, j in product(range(target), repeat=2)),
            "weighted symmetry",
        )
        check(all(mm(A, M) == mm(M, A) for M in tables.values()), "commutation")
        tables[n] = A
    check(tables[1] == eye(target) and mm(tables[p], tables[p]) == eye(target), "involutions")
    if p in (11, 23, 41, 47, 59):
        check(tables[p] == eye(target), "Ogg involution")
    if p in (47, 59):
        check(
            sorted(u) == [2] * (target - 2) + [4, 6] and tables[2] != list(map(list, zip(*tables[2]))),
            "units and asymmetric adjacency",
        )
    print(
        "level",
        p,
        "norms",
        [x[0] for x in ideals],
        "units",
        u,
        "mass",
        str(mass),
        "Bp",
        [row.index(1) for row in tables[p]],
    )
    if p == 47:
        gross47(count, u, tables[2])
    if p in (53, 61):
        # A witness in the right order that has no ambient reduction at 3.
        k = next(i for i, (b, _) in enumerate(ideals) if b == 3)
        rel = tests(k, k)
        bad = next(
            x
            for x in product(range(9), repeat=4)
            if any(y % 3 for y in x) and all(dot(row, x) % m == 0 for m, *row in rel)
        )
        check(any(c % 3 for c in mm([bad], L)[0]), "genuine local denominator")
        print("right order", p, k, "numerator in O / 3", bad)
        if p == 61:
            B = tables[3]
            subset = [i for i, b in enumerate(B[0]) if b]
            check(
                subset == [0, k] and [sum(B[i][j] for j in subset) for i in subset] == [4, 2],
                "incomplete one-shell truncation",
            )
            check(target == 5 and all(x == 2 for x in u), "61 class count")
            for _ in range(target):
                subset = sorted({j for i in subset for j, c in enumerate(B[i]) if c})
            check(len(subset) == target, "intrinsic 3-neighbors reconnect")
    planes.cache_clear()
    shell.cache_clear()
    tests.cache_clear()
    return tables


def trim2(v):
    while v and not v[-1]:
        v.pop()
    return v


def mul2(f, g):
    b = [0] * (len(f) + len(g) - 1)
    for i, v in enumerate(f):
        for j, w in enumerate(g):
            b[i + j] += v * w
    return trim2(b)


def rem2(f, g):
    a = list(f)
    while len(a) >= len(g):
        d = len(a) - len(g)
        c = a[-1] if g[-1] == 1 else F(a[-1], g[-1])
        for i, v in enumerate(g):
            a[d + i] -= c * v
        trim2(a)
    return a


def take2(f, r):
    q = []
    v = 0
    for c in reversed(f):
        v = v * r + c
        q.append(v)
    check(q.pop() == 0, ("missing linear factor", r))
    return q[::-1]


def sub2(f, g, P):
    a = []
    for c in reversed(f):
        a = rem2(mul2(a, g), P)
        if not a:
            a = [0]
        a[0] += c
        trim2(a)
    return a


def mat2(f, a):
    n = len(f) - 1
    return [(rem2([0] * j + a, f) + [0] * n)[:n] for j in range(n)]


def disc2(f):
    n = len(f) - 1
    return (-1) ** (n * (n - 1) // 2) * determinant(mat2(f, [i * c for i, c in enumerate(f) if i]))


def sturm2(f, a, b):
    """Distinct roots strictly between nonroot endpoints."""
    S = [f, [i * c for i, c in enumerate(f) if i]]
    while S[-1]:
        S.append([-v for v in rem2(S[-2], S[-1])])

    def variations(x):
        vals = [sum(c * x**i for i, c in enumerate(g)) for g in S[:-1]]
        check(vals[0], "Sturm endpoint")
        signs = [v > 0 for v in vals if v]
        return sum(i != j for i, j in zip(signs, signs[1:]))

    return variations(a) - variations(b)


def cycles2(f, r):
    """Orbit sizes from fixed-space dimensions of powers of Frobenius."""
    check(isprime(r) and disc2(f) % r, "inseparable reduction")
    n = len(f) - 1
    check(n >= 2, "Frobenius input degree")
    T = [(rem2([0] * (i * r) + [1], f) + [0] * n)[:n] for i in range(n)]
    T = [[v % r for v in row] for row in T]
    A = eye(n)
    sizes = []
    dims = []
    for d in range(1, n + 1):
        A = [[v % r for v in row] for row in mm(A, T)]
        dim = n - len(
            reduced([[v - (i == j) for j, v in enumerate(row)] for i, row in enumerate(A)], r)
        )
        dims.append(dim)
        x = A[1]
        z = [v - int(j == 1) for j, v in enumerate(x)]
        null = n - len(reduced(mat2(f, z), r))
        sizes.extend([d] * exact(null - sum(m for m in sizes if d % m == 0), d))
    check(
        sum(sizes) == n and dims == [sum(gcd(d, m) for m in sizes) for d in range(1, n + 1)],
        "Frobenius degree",
    )
    return tuple(sizes)


def gross47(count, u, A):
    """All order discriminants. Remove imprimitive vectors by integer content."""
    records, other, primitive = [], [], {}
    for D in range(-3, -100, -1):
        if D % 4 not in (0, 1):
            continue
        m = D if D % 4 else D // 4
        fundamental = (D % 4 == 1 or m % 4 in (2, 3)) and all(
            m % (k * k) for k in range(2, isqrt(-m) + 1)
        )
        h = 0
        for b in range(-isqrt((-D) // 3), isqrt((-D) // 3) + 1):
            for a in range(max(1, abs(b)), isqrt((-D) // 3) + 1):
                c, rem = divmod(b * b - D, 4 * a)
                h += not rem and c >= a and (b >= 0 or a not in (c, -b)) and gcd(a, b, c) == 1
        t = D % 2
        raw = [F(2 * count(i, i, exact(t - D, 4), t), w) for i, w in enumerate(u)]
        smaller = [
            primitive[D // (k * k)]
            for k in range(2, isqrt(-D) + 1)
            if D % (k * k) == 0 and D // (k * k) in primitive
        ]
        e = [v - sum(w[i] for w in smaller) for i, v in enumerate(raw)]
        check(fundamental == (not smaller) and min(e) >= 0 and h > 0, "primitive Gross vectors")
        primitive[D] = e
        wD = {-3: 6, -4: 4}.get(D, 2)
        sign = leg(D, 47)
        check(sum(e) == F(2 * h * (1 - sign), wD), ("embedding identity", D, h, e))
        if D == -11:
            check(sign == h == 1 and not any(e), "split control")
        if D == -12:
            check(sum(raw) == F(8, 3) and sum(e) == 2, "imprimitive -12 control")
        if sign == -1:
            total = sum(F(1, w) for w in u)
            height = sum(w * b * b for w, b in zip(u, e)) - F(sum(e) ** 2, total)
            check(height > 0, "Gross projection")
            v = [b - F(sum(e), total * w) for b, w in zip(e, u)]
            orbit = [v]
            for _ in range(3):
                orbit.extend(mm([orbit[-1]], A))
            check(determinant(orbit + [[F(1, w) for w in u]]), "cyclic cuspidal projection")
            if fundamental:
                records.append((D, h, " ".join(map(str, e)), str(height)))
            else:
                other.append((D, h, str(height)))
    check(len(records) == 15 and len(primitive) == 49, "discriminant census")
    print("Gross47 (D,h,e,height)", records)
    print("additional inert orders (D,h,primitive height)", other)


def bass2(A, q, P, factors):
    """Genuine indexed darts with reverse, including half-loops."""
    n = len(A)
    darts, rev = [], []
    pairs = fixed = 0
    for i in range(n):
        for j in range(i, n):
            a, b = A[i][j], A[j][i]
            check(bool(a) == bool(b), "paired support")
            m = gcd(a, b) if i != j else a // 2
            for _ in range(m):
                k = len(darts)
                rev.extend([k + 1, k])
                darts.extend([(i, j, a // m if i != j else 1), (j, i, b // m if i != j else 1)])
                pairs += 1
            if i == j and a % 2:
                fixed += 1
                rev.append(len(darts))
                darts.append((i, i, 1))
    T = [
        [int(v == x) * b - int(rev[k] == l) for l, (x, y, b) in enumerate(darts)]
        for k, (u, v, a) in enumerate(darts)
    ]
    check(all(min(row) >= 0 and sum(row) == q for row in T), "dart transitions")

    def transform(f):
        # u^deg(f) f(1/u + qu)
        d = len(f) - 1
        out = [0] * (2 * d + 1)
        for j, c in enumerate(f):
            for h in range(j + 1):
                out[d - j + 2 * h] += c * comb(j, h) * q**h
        check(all(out[d + i] == q**i * out[d - i] for i in range(d + 1)), "reciprocity")
        return out

    rhs = [1, -(1 + q), q]
    for f in factors:
        rhs = mul2(rhs, transform(f))
    check(rhs == transform(P), "vertex Bass factors")
    lhs = trim2(charpoly(T)[::-1])
    for _ in range(fixed):
        rhs = mul2(rhs, [1, 1])
    for _ in range(pairs - n):
        rhs = mul2(rhs, [1, 0, -1])
    for _ in range(n - pairs):
        lhs = mul2(lhs, [1, 0, -1])
    check(lhs == rhs, "direct nonbacktracking determinant")
    return (pairs, fixed)


def moments2(f, q):
    """Push a uniform root distribution through t -> t^2/q."""
    M = mat2(f, [0, 0, 1])
    d = len(M)
    powers = eye(d)
    mu = []
    for j in range(13):
        mu.append(F(sum(row[i] for i, row in enumerate(powers)), d * q**j))
        powers = mm(powers, M)
    return charpoly(M), [4 * a - b for a, b in zip(mu[1:], mu[2:])]


def hankel2(s, d):
    return determinant([s[i : i + d] for i in range(d)])


def maxorder2(f, den):
    # One explicit lattice, independently certify both integrality and saturation.
    n = len(f) - 1
    basis = eye(n)
    if den == 4:
        basis[-1] = [F(c, 4) for c in (-1, 2, -1, -1, 1)]
        check(charpoly(mat2(f, basis[-1])) == [1552, 6176, -5172, 1238, -94, 1], "quintic integer")
    disc = exact(disc2(f), den**2)
    tr = [[sum(row[i] for i, row in enumerate(mat2(f, mul2(v, w)))) for v in basis] for w in basis]
    check(determinant(tr) == disc, "trace discriminant")
    for j in range(1, 1 << n):
        x = [F(sum(v for k, v in enumerate(col) if j >> k & 1), 2) for col in zip(*basis)]
        check(any(c.denominator != 1 for c in charpoly(mat2(f, x))), "missed half class")
    check(all(disc % (k * k) for k in range(3, isqrt(disc) + 1, 2)), "remaining odd index")
    return disc


def elliptic61(traces):
    # Point counts including the unique point at infinity.
    cards = {
        p: 1 + sum((y * y + x * y - x**3 + 2 * x - 1) % p == 0 for x, y in product(range(p), repeat=2))
        for p in traces
    }
    check({p: p + 1 - c for p, c in cards.items()} == traces, "elliptic traces")
    check(cards[3] == 6 and cards[5] == 9 and cards[7] == 7, "torsion bound")
    h = [2, -3, 2, 1]
    check(
        disc2(h) == -244 and all(sum(c * x**j for j, c in enumerate(h)) for x in (-2, -1, 1, 2)),
        "descent field",
    )
    check([determinant(mat2(h, [b, 1])) for b in (0, -1, 1)] == [-2, -2, -6], "small ideals")
    g = charpoly(mat2(h, [3, 0, -1]))
    check(g == [64, -32, 1, 1] and disc2(g) == -61 * 256, "two-division polynomial")
    check(
        all(v % 61 == 0 for v in [a - b for a, b in zip(g, mul2([-16, 1], [22**2, -44, 1]))]),
        "bad-prime splitting",
    )
    print("61a1", traces, "rank-one descent data OK")


def resolvent2(f):
    d, c, b, a, _ = f
    return [4 * b * d - a * a * d - c * c, a * c - 4 * d, -b, 1]


def controls2():
    for f, b0, h1 in (
        ([5, 1, -7, -1, 1], F(17, 16), F(-321, 32)),
        ([-11, 4, 15, -5, -3, 1], F(37, 20), F(-831, 200)),
    ):
        R, h = moments2(f, 2)
        n = len(f) - 1
        check(
            sturm2(f, -100, 100) == n
            and sturm2(R, 0, 8) == n - 1
            and (h[0], hankel2(h, 2)) == (b0, h1),
            "fake Ramanujan factor",
        )
    c4 = [5, 0, -5, 0, 1]
    d4 = [2, 0, -5, 0, 1]
    check(
        cycles2(c4, 3) == cycles2(d4, 3) == (4,)
        and all(take2(resolvent2(f), -5) == [-4 * f[0], 0, 1] for f in (c4, d4)),
        "imprimitive quartics",
    )
    conj = [0, -3, 0, 1]
    check(
        not sub2(c4, conj, c4) and sub2(conj, conj, c4) == [0, -1] and cycles2(d4, 13) == (1, 1, 2),
        "C4 versus D4",
    )
    c5 = [1, 3, -3, -4, 1, 1]
    check(
        disc2(c5) == 11**4
        and {cycles2(c5, r) for r in range(2, 48) if isprime(r) and r != 11} == {(5,), (1,) * 5},
        "cyclic quintic",
    )
    # The weakest cubic test passes even a wrong quadratic resolvent field.
    fake = [-8, -3, 8, 1]
    check(disc2(fake) == 148 * 127 and isprime(127), "non-square discriminant quotient")

    def saw(a, b, c):
        d = disc2([a, b, c, 1])
        return (
            a != 0
            and d > 0
            and d % 148 == 0
            and 148 * isqrt(d // 148) ** 2 != d
            and all(x**3 + c * x * x + b * x + a for x in range(-abs(a), abs(a) + 1))
        )

    check(
        saw(*fake[:3]) and not any(saw(*t) for t in product(range(-7, 8), repeat=3)),
        "minimal monic cubic height",
    )
    for r in (2, 3):
        check(pow(r, r - 2, r) == int(r == 2), "invalid Fermat shortcut")
        try:
            pow(r, -1, r)
        except ValueError:
            continue
        check(False, "invalid coordinate reduction")


def tower2(tables):
    controls2()
    for p in range(5, 59):
        if isprime(p):
            genus = F(p - 1, 12) + F(1 - leg(-3, p), 3) + F(1 - leg(-4, p), 4) - 1
            check(genus <= (3 if p < 47 else 4), "first prime-level occurrences")
    # Field discriminant and power-basis indices, never used to generate entries.
    targets = {
        11: (1, [1, 1, 1]),
        23: (5, [1, 2, 2]),
        41: (148, [2, 1, 2]),
        47: (1957, [1, 4, 64, 4]),
        53: (148, [1, 1, 2]),
        59: (138136, [8, 8, 92, 4]),
        61: (148, [1, 2, 2, 1, 1]),
    }
    check(
        8 * 31 * 557 == 138136 and 19 * 103 == 1957 and all(map(isprime, (19, 103, 31, 557, 37))),
        "field factorizations",
    )
    factors = {}
    for p, (D, indices) in targets.items():
        T = tables[p]
        hs = []
        square_traces = set()
        ap = {}
        darts = []
        n = len(T[1])
        if p in (53, 61):
            v = [i for i in range(n) if T[p][i][i] == 0]
            check(len(v) == 2, "unique ramified transposition")
            s = [int(i == v[0]) - int(i == v[1]) for i in range(n)]
            Pi = [[F(x * y, 2) for x in s] for y in s]
            check(
                mm(Pi, Pi) == Pi
                and all(T[p][i][j] == (i == j) - 2 * Pi[i][j] for i, j in product(range(n), repeat=2)),
                "ramified projector",
            )
        for q, idx in zip((q for q in sorted(T) if q not in (1, p)), indices, strict=True):
            A = T[q]
            P = charpoly(A)
            f = take2(P, q + 1)
            pieces = []
            if p in (53, 61):
                ap[q] = dot(A[v[0]], s)
                check(
                    [dot(r, s) for r in A] == [ap[q] * x for x in s] and ap[q] ** 2 < 4 * q,
                    "rational eigenline",
                )
                f = take2(f, ap[q])
                pieces.append([-ap[q], 1])
            factors[p, q] = f
            d = len(f) - 1
            check(disc2(f) == D * idx * idx, ("exact power index", p, q))
            if d >= 2:
                if d == 4:
                    check(
                        cycles2(f, 5) == (4,)
                        and cycles2(f, 3) == (1, 3)
                        and cycles2(resolvent2(f), 3) == (3,),
                        "S4",
                    )
                else:
                    check(cycles2(f, 3) == (d,), "irreducible reduction")
                if d == 5:
                    check(cycles2(f, 13) == (2, 3) and cycles2(f, 7) == (1, 4), "S5")
                if d == 3:
                    check(cycles2(f, 5) == (1, 2), "S3")
            R, h = moments2(f, q)
            distinct = 1 if (p, q) == (23, 3) else d
            check(
                sturm2(f, -100, 100) == d and sturm2(R, 0, 4 * q) == distinct, "strict cuspidal roots"
            )
            check(
                all(hankel2(h, k) > 0 for k in range(1, distinct + 1))
                and hankel2(h, distinct + 1) == 0,
                "signed square moments",
            )
            if p in (47, 59, 61):
                check(h3_profiles(f, q) == ((d, 0, 0),) * 2, "independent signed Sturm")
                if p in (47, 59):
                    powers = eye(d)
                    square_traces.add(F(-R[-2], q))
                    ordinary = []
                    M = mat2(f, [0, 0, 1])
                    for _ in range(2 * d + 1):
                        ordinary.append(sum(row[i] for i, row in enumerate(powers)))
                        powers = mm(powers, M)
                    check(
                        all(hankel2(ordinary, k) > 0 for k in range(1, d + 1))
                        and hankel2(ordinary, d + 1) == 0,
                        "ordinary Hankel",
                    )
            hs.append(h)
            if q in (2, 3, 5):
                darts.append(bass2(A, q, P, pieces + [f]))
            if q == 2 and p in (47, 59):
                check(sum(P[i] * (-1) ** i for i in range(n + 1)) != 0, "wrong Bass sign")
        if p in (47, 59):
            check(len(square_traces) == 4, "pairwise distinct normalized square traces")
            h = [F(sum(v), len(v)) for v in zip(*hs)]
            check(all(hankel2(h, k) > 0 for k in range(1, 7)), "pooled moments")
        if p == 61:
            elliptic61(ap)
        if p in (53, 61):
            check(
                list(ap.values()) == ([-1, -3, 0] if p == 53 else [-1, -2, -3, 1, -5]), "line factors"
            )
        print("Hecke", p, "D", D, "indices", indices, "darts (pairs,fixed)", darts)
        print("factors monic ascending", [(q, f[:-1]) for (k, q), f in factors.items() if p == k])
    for p, q, m in ((41, 3, 1), (47, 2, 1), (53, 2, 1), (59, 7, 4), (61, 2, 1)):
        check(maxorder2(factors[p, q], m) == targets[p][0], "maximal lattice")
    f, g, h = factors[53, 2], factors[41, 3], factors[61, 2]
    X = [0, 1]
    for a, b, u, v in (
        (f, g, [-2, 1, 1], [-3, 1, 1]),
        (f, h, [0, -1], [0, -1]),
        (h, g, [-2, -1, 1], [3, -1, -1]),
    ):
        check(
            not sub2(b, u, a) and not sub2(a, v, b) and sub2(v, u, a) == sub2(u, v, b) == X,
            "two-sided cubic maps",
        )
    check(
        rem2(mul2([-1, 1], [-3, 1, 1]), g) == [1] and sub2(g, [-1, 1, 1], f) == [6, 3],
        "Tschirnhaus shift",
    )
    C = tables[41][3]
    check(
        all(
            b == x - 3 * (i == j) - (1 if j == 0 else 3)
            for i, (s, t) in enumerate(zip(tables[41][2], mm(C, C)))
            for j, (b, x) in enumerate(zip(s, t))
        )
        and not sub2(factors[41, 2], [-3, 0, 1], g),
        "index-two generator",
    )
    print("S1 S2 S3 S4 S5, three maximal cubic orders and negative controls OK")


# Pillar 1. Sparse polynomials over Z in four indeterminates.
class a1_Z:
    def __init__(self, terms):
        if isinstance(terms, int):
            terms = {(0, 0, 0, 0): terms}
        self.data = {p: c for p, c in terms.items() if c}

    def __add__(self, other):
        out = self.data.copy()
        for p, c in a1_terms(other).items():
            out[p] = out.get(p, 0) + c
        return a1_Z(out)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        for p, c in self.data.items():
            for r, b in a1_terms(other).items():
                s = tuple(i + j for i, j in zip(p, r))
                out[s] = out.get(s, 0) + b * c
        return a1_Z(out)

    __rmul__ = __mul__

    def __pow__(self, k):
        val = a1_Z(1)
        for _ in range(k):
            val *= self
        return val

    def __eq__(self, other):
        return self.data == a1_terms(other)


def a1_terms(p):
    return p.data if isinstance(p, a1_Z) else a1_Z(p).data


def a1_vars():
    return tuple(a1_Z({tuple(int(i == j) for i in range(4)): 1}) for j in range(4))


def a1_chain_polynomials():
    n, q, _, _ = a1_vars()

    # 12, 12, 120 times the sums of k^2, k(n-k)/2, k^2(n-k)^2/4.
    def sums(u):
        return (2 * u * (u + 1) * (2 * u + 1), u**3 - u, u**5 - u)

    s2, first, second = sums(n)
    t2, prev, prev2 = sums(n - 1)
    check(sums(0) == (0, 0, 0) and s2 - t2 == 12 * n**2, "P1 square sum")
    check(6 * n * n * (n + 1) - s2 == 2 * first, "P1 tail sum")
    check(2 * (second - prev2) == 10 * (n - 1) * prev + 5 * t2, "P1 squared tail sum")
    h = q - 1
    D = h * n + q + 1
    U = 12 * q + h**2 * (n + 1) * (n + 2) + 6 * h * n
    V = 60 * q * D + 6 * h**2 * (n * n + 1) * D - 5 * h**3 * first
    check(U == h * h * n * n + 3 * (q * q - 1) * n + 2 * (q * q + 4 * q + 1), "P1 KM constant")
    check(
        V
        == h**3 * n**3
        + 6 * h * h * (q + 1) * n * n
        + h * (11 * q * q + 38 * q + 11) * n
        + 6 * (q + 1) * (q * q + 8 * q + 1),
        "P1 KM odd",
    )
    check(U - 6 * q * (q + 1) == h * (n - 1) * (h * (n + 4) + 6), "P1 A >= N")
    check(
        first * V - h * h * n**5 * D
        == h * h * (first * (n + 2) * (n + 3) - n**5) * D
        + 10 * h * h * first * n * (n - 1)
        + 60 * q * D * first,
        "P1 leading-term lower bound",
    )
    m = n + 2
    excess = (m * m - 1) * (m + 2) * (m + 3) - m**4
    check(len(excess.data) == 4 and min(excess.data.values()) > 0, "P1 ST positivity")


def a1_vogel():

    x, t, s, p = a1_vars()
    d = p - 2 * t * s - 4 * t**3  # p times the formal dimension
    f = -t * (3 * x - 2 * t) * (x * x + t * x + s + 2 * t * t) * (x * x - 2 * t * x + s + 2 * t * t)
    # Sums of x^r/P'(x) over the roots of P, by cubic reduction.
    h = [0, 0, 1]
    for _ in range(3, 10):
        h.append(t * h[-1] - s * h[-2] + p * h[-3])

    def divided(g):
        return sum(c * a1_Z({(0, b, u, v): 1}) * h[a] for (a, b, u, v), c in g.data.items())

    check(2 * divided(f * (x * x - t * x + s)) == d * d + p * d - 2 * p * p, "P1 symmetric dimension")
    e = 2 * t**3 - 3 * t * s - 3 * p
    expected = (
        -t * (d + 2 * p),
        t * t * (3 * d - 4 * p),
        t**3 * (d - 8 * p),
        t * e * d - t**4 * (d + 16 * p),
    )
    for j, target in enumerate(expected):
        check(divided(f * x**j) == target, "P1 formal multiplicity moment")
    for k, c in enumerate((2, 9, 33, 103), 1):
        tail = sum(
            comb(k, j) * (L - (-F(1, 2)) ** j)
            for j, L in enumerate((None, 0, 1, -F(1, 4), 0))
            if 0 < j <= k
        )
        check(2**k * (F(1, 2) + tail) == c, "P1 symmetric trace expansion")

    # Compute the L4 difference from the defining-representation eigenvalues.
    def family(n, sign):
        m = 2 * n + int(sign == 1)
        k = m - 2 * sign
        u, v, w = -2 * sign, 4 * sign, m - 4 * sign
        check(u + v + w == k and m * (m - sign) == 2 * n * (2 * n + 1), "P1 classical normalization")
        check(
            (u - 2 * k) * (v - 2 * k) * (w - 2 * k) == n * (2 * n + 1) * u * v * w,
            "P1 classical dimension",
        )
        return 2 * k**3 - 3 * k * (u * v + u * w + v * w) - 3 * u * v * w, k**3

    b, db = family(x, 1)
    c, dc = family(x, -1)
    coeffs = (-15, -61, 8, 52, 16)

    def quartic(n):
        return sum(c * n**j for j, c in enumerate(coeffs))

    check(
        b * dc - c * db == -24 * (x - 2) * quartic(x) and db * dc == 8 * ((2 * x - 1) * (x + 1)) ** 3,
        "P1 B-C identity",
    )
    shifted = quartic(x + 3)
    check(
        shifted == sum(c * x**i for i, c in enumerate((2574, 3119, 1340, 244, 16)))
        and min(shifted.data.values()) > 0,
        "P1 B-C strict sign",
    )
    for n, vals in ((2, (F(1691, 9),) * 2), (3, (F(34227, 125), F(8793, 32)))):
        pair = tuple(8 * n * (2 * n + 1) + 103 + F(*family(n, eps)) for eps in (1, -1))
        check(pair == vals, "P1 B/C test")
    # Recover the sample multiplicities from three low moments, by interpolation.
    grid = [(2, n + 1, n * (n + 2)) for n in range(2, 13)]
    grid += [(v, w, n * (2 * n + 1)) for n in range(2, 13) for v, w in ((4, 2 * n - 3), (1, n + 2))]
    grid += [(4, 2 * n - 4, n * (2 * n - 1)) for n in range(3, 13)]
    grid += [(F(10, 3), F(8, 3), 14), (5, 6, 52), (6, 8, 78), (8, 12, 133), (12, 20, 248)]
    check(len(grid) == 48 and len({tuple(sorted((b, c))) for b, c, _ in grid}) == 46, "P1 label count")
    for b, c, dim in grid + [(7, 11, F(1275, 11))]:
        x, y, z = roots = (F(-2), F(b), F(c))
        tau, sigma, pi = x + y + z, x * y + y * z + z * x, x * y * z
        check(dim * pi == pi - 2 * tau * sigma - 4 * tau**3, "P1 formal dimension")
        m0, m1, m2 = F(dim * (dim + 1), 2) - 1, -tau * (dim + 2), tau * tau * (3 * dim - 4)
        if b == c:
            weights = {x: 300, y: 105}
        else:
            weights = {}
            for i, r in enumerate(roots):
                u, v = roots[i - 1], roots[i - 2]
                weights[r] = F(m2 - (u + v) * m1 + u * v * m0, (r - u) * (r - v))
        for j, moment in enumerate(
            (
                m0,
                m1,
                m2,
                tau**3 * (dim - 8),
                tau * (2 * tau**3 - 3 * tau * sigma - 3 * pi) * dim - tau**4 * (dim + 16),
            )
        ):
            check(sum(w * r**j for r, w in weights.items()) == moment, "P1 low-moment interpolation")
    # Exceptional line (-2, u, 2u-4). At u=4 the two coincident weights combine.
    for u in (F(10, 3), F(4), F(5), F(6), F(8), F(12)):
        dim = F(2 * (3 * u - 5) * (5 * u - 12), u)
        b = F(90 * (u - 2) ** 2 * (3 * u - 5) * (3 * u - 8), u * u * (u + 2))
        a = F(dim * (dim + 1), 2) - 1 - b
        tau = 3 * (u - 2)
        check(a * (-2) + b * u == -tau * (dim + 2), "P1 exceptional aggregate")
        if u == 4:
            check((dim, a, b) == (28, 300, 105), "P1 D4 repeated parameter")


def a1_det(A):
    # Fraction-free integer elimination with no division unless exact.
    m, old, sign = list(map(list, A)), 1, 1
    while len(m) > 1:
        pivot = next((i for i, r in enumerate(m) if r[0]), None)
        if pivot is None:
            return 0
        if pivot:
            sign = -sign
            m[0], m[pivot] = m[pivot], m[0]
        head = m[0]
        out = []
        for r in m[1:]:
            row = []
            for a, b in zip(head[1:], r[1:]):
                val, rem = divmod(head[0] * b - r[0] * a, old)
                check(rem == 0, "P1 exact minors")
                row.append(val)
            out.append(row)
        old, m = head[0], out
    return sign * m[0][0]


def a1_matrices(n, q):
    # q = None is ST. Integer scales keep the product tests cheap.
    I = range(n)
    finite = int(q is not None)
    z = q if finite else 1
    h, D = z - finite, (z - finite) * n + z + finite
    C = 2 * z**n
    G = [
        [C if i == j else -h * z ** (n - abs(i - j)) * (finite or abs(i - j) == 1) for j in I]
        for i in I
    ]
    check(a1_det(G) == D * (z + finite) ** (n - 1) * z ** (n * (n - 1)), "P1 scaled determinant")
    J = [[(h * (1 + min(i, j)) + finite) * (h * (n - max(i, j)) + finite) for j in I] for i in I]
    if finite:
        # Z is q(q+1)D/2 times the candidate inverse.
        Z = [[z * D * (i == j) + h * J[i][j] for j in I] for i in I]
        check(
            all(
                2 * sum(v * b for v, b in zip(G[i], Z[j])) == C * z * (z + 1) * D * (i == j)
                for i in I
                for j in I
            ),
            "P1 KM inverse",
        )
    for i in I:
        edge = int(i == 0) + int(i == n - 1)
        for j in I:

            def act(col, end, off):
                return (
                    (2 * z - end) * col(i)
                    - z * ((col(i - 1) if i else 0) + (col(i + 1) if i + 1 < n else 0))
                    + off * col(i)
                )

            check(act(lambda k: J[k][j], finite * edge, 0) == (i == j) * z * h * D, "P1 Robin kernel")
            if finite:

                def col(k):
                    return z ** (n - 1 - abs(k - j))

                check(z * act(col, edge, 0) == h * G[i][j], "P1 KM product")
                check(act(col, edge, h * h) == (i == j) * (z * z - 1) * z ** (n - 1), "P1 AR precision")
                if i == j == 0:
                    check(z * act(col, 0, 0) != h * G[i][j], "P1 missing endpoint")
            else:
                check(act(lambda k: 1 + min(k, j), int(i == n - 1), 0) == (i == j), "P1 H inverse")
                check(
                    act(lambda k: int(k == j), int(i == n - 1), 0) + (i == j == n - 1) == G[i][j],
                    "P1 endpoint update",
                )


def a1_tail_form(v, a):
    # Weighted variance of suffix sums with two additional endpoint lengths a.
    a = F(a)
    total = linear = quadratic = 0
    for u in reversed(v):
        total += u
        linear += total
        quadratic += total**2
    var = quadratic + a * total**2 - F((linear + a * total) ** 2, len(v) + 1 + 2 * a)
    return F(2 * (a * sum((u * u for u in v)) + F(var, a + 1)), 2 * a + 1)


def a1_odd(n, a, delta):
    # Strip sqrt(delta), and for odd n also cosh(t/2), from the positive half.
    delta = F(delta)
    p, u = (0, 1) if n % 2 else (F(-1, 2), F(1, 2))
    v = []
    for _ in range(n // 2):
        v.append(u)
        p, u = u, (2 + delta) * u - p
    y = [-z for z in reversed(v)] + [0] * (n % 2) + v
    scale = 1 + F(n % 2 * delta, 4)
    return delta * scale * a1_tail_form(y, a)


def a1_thresholds():
    cases = 0
    # q=1, size 2, and the first genuinely dense precision at size 3.
    check(a1_det([[1, 1], [1, 1]]) == a1_det([[1, -1], [-1, 1]]) == 0, "q=1 singular limit")
    check(
        F(2, 1 + 2) * F(1, 2) * F(4, 6) == F(2, 9) and F(1, 16) + F(1, 8) == F(2, 9) * F(27, 32),
        "q=2 N=3 far-corner inverse",
    )
    for q in (None, 2, 3, 4, 5, 7, 11, 47):
        a = F(1, q - 1) if q else F(0)
        for n in range(1, 17 if q is None else 13):
            a1_matrices(n, q)
            c = F(n - 1, 2)
            A = a1_tail_form([1] * n, a)
            Q = a1_tail_form([k - c for k in range(n)], a)
            v = F(n**3 - n, 12)
            check(
                A
                == F(2 * (a * n + F(F(n * (n + 1) * (n + 2), 12) + F(a * n * n, 2), 1 + a)), 1 + 2 * a),
                "P1 constant form",
            )
            check(
                Q
                == F(
                    2 * (a * v + F(F(v * (n * n + 1), 10) - F(v * v, n + 1 + 2 * a), 1 + a)), 1 + 2 * a
                ),
                "P1 odd form",
            )
            if n == 1:
                check(A == 1 and Q == 0, "P1 singleton")
                continue
            for d in (F(1, 5), F(1), F(5)):
                hi = F(d, Q)
                if n == 2:
                    check(hi == d * (3 - F(1, 1 + a) * a) and a1_odd(n, a, hi) == d, "P1 exact root")
                    continue
                low = F(d, Q + F(c * c * A * d, A + d))
                safe = F(d, Q + F(n * (n - 2), 12) * d)
                check(
                    0 < low < safe < hi < F(360 * (a + 1) * (2 * a + 1) * d, n**5)
                    and a1_odd(n, a, safe) < d < a1_odd(n, a, hi),
                    "P1 sandwich",
                )
                cases += 1
            if n == 3 and q in (None, 2):
                failure = 222 if q is None else 72
                for d in range(1, failure + 1):
                    low = F(d, Q + F(A * d, A + d))
                    check((a1_odd(n, a, low) < d) == (d < failure), "P1 small-weight failure")
                check(
                    (low, a1_odd(n, a, low) - d)
                    == (
                        (F(12876, 671), F(221778, 450241))
                        if q is None
                        else (F(37503, 3437), F(3717900, 11812969))
                    ),
                    "P1 failure receipts",
                )
    check(cases == 252, "P1 grid size")
    q6 = a1_tail_form([i - F(5, 2) for i in range(6)], F(0))
    wrong = 8 * q6 + F(a1_tail_form([1] * 6, F(0)), 2)
    right = a1_tail_form([i - F(11, 2) for i in range(12)], F(0))
    check((wrong, right, F(right, wrong)) == (364, 1001, F(11, 4)), "P1 lag-2 control")


def a1_collision(B):

    signs = []
    for q, rank, first, mix in ((5, 8, 11, 11), (3, 6, 11, 11), (4, 6, 4, 5), (5, 6, 3, 4)):
        if rank == 8:
            A = B
        else:
            vertices = [(half, k) for half in range(2) for k in range(q + 2)]

            def edge(v, w):
                i, j = v
                k, l = w
                return int((j != l and max(j, l) >= 2) if i == k else j == l < 2)

            A = [[edge(v, w) for w in vertices] for v in vertices]
        cp = charpoly(A)
        if rank == 6:
            for x in range(len(cp)):
                actual = sum(b * x**i for i, b in enumerate(cp))
                check(
                    actual
                    == (x - q - 1) * (x + 1) ** (2 * q) * (x - 1) * (x * x - (q - 2) * x + 1 - 3 * q),
                    "P1 barbell spectrum",
                )
            check(((q + 1) ** 2 > 4 * q * (q - 2) ** 2) == (q == 3), "P1 spectral cutoff")
        # Remove the Perron root. Form H(z) by pairing f(X) and f(-X).
        rev = [1]
        for b in reversed(cp[1:-1]):
            rev.append(b + (q + 1) * rev[-1])
        check(cp[0] + (q + 1) * rev[-1] == 0, "P1 Perron factor")
        f = rev[::-1]
        m = len(f) - 1
        H = [0] * max(10, 2 * m + 1)
        for i, a in enumerate(f):
            for j, b in enumerate(f):
                if (i + j) % 2 == 0:
                    for k in range(i + j + 1):
                        H[m - (i + j) // 2 + k] += (-1) ** (j + m) * a * b * comb(i + j, k) * q**k
        check(H[0] == 1, "P1 constant coefficient")
        moments = [2 * m]
        for k in range(1, 10):
            moments.append(-k * H[k] - sum(H[j] * moments[k - j] for j in range(1, k)))
        for mixed in (False, True):

            def term(i, j):
                add = (2 * m if i == j else -m * (q - 1)) if mixed else 0
                return q ** (2 * min(i, j)) * (moments[abs(i - j)] + add)

            profile = ""
            for n in range(1, 11):
                value = a1_det([[term(i, j) for j in range(n)] for i in range(n)])
                expected = (
                    (1 if n < mix else -1) if mixed else (0 if n > rank else 1 if n < first else -1)
                )
                check((value > 0) - (value < 0) == expected, "P1 graph determinant")
                if n > 1:
                    profile += {1: "+", 0: "0", -1: "-"}[expected]
            signs.append(profile)
    print("P1 pure,mixed N=2..10 B47(5), bars 3,4,5", *signs)


def pillar1(tables):
    a1_chain_polynomials()
    a1_thresholds()
    print("P1 ST/KM 252 sandwiches, lag2 1001/364, first N=3 reciprocal failures ST 222, q=2 72")
    a1_vogel()
    print(
        "P1 Vogel symbolic moments 0..4, 48 labels + generic, B2=C2 1691/9, B3<C3 34227/125 < 8793/32"
    )
    a1_collision(tables[47][5])


def root_trace(kind, n):
    """Adjoint tensor square from Weyl alternants. No Vogel multiplicity input."""
    norms = [2] * n
    links = [(i, i + 1) for i in range(n - 1)]
    if kind == "B":
        norms = [4] * (n - 1) + [2]
    elif kind == "C":
        norms[-1] = 4
    elif kind == "D":
        links[-1] = (n - 3, n - 1)
    elif kind == "E":
        links[-1] = (2, n - 1)
    elif kind == "F":
        norms = [4, 4, 2, 2]
    elif kind == "G":
        norms = [2, 6]
    G = [[int(i == j) * v for i in range(n)] for j, v in enumerate(norms)]
    for i, j in links:
        G[i][j] = G[j][i] = -max(norms[i], norms[j]) // 2
    Cartan = [[exact(2 * x, v) for x, v in zip(row, norms)] for row in G]

    def labels(u):
        return mm([u], Cartan)[0]

    roots = set(map(tuple, eye(n)))
    todo = list(roots)
    while todo:
        u = todo.pop()
        for i, m in enumerate(labels(u)):
            if m:
                v = list(u)
                v[i] -= m
                w = tuple(v)
                if w not in roots:
                    roots.add(w)
                    todo.append(w)
    pos = [u for u in roots if min(u) >= 0]
    theta = max(pos, key=sum)
    d = len(roots) + n
    check(len(pos) * 2 == len(roots) and min(labels(theta)) >= 0, "positive roots")
    pieces = Counter()
    zero = (0,) * n
    for mu in [*roots, zero]:
        weight = [x + y for x, y in zip(theta, mu)]
        lab = [v + 1 for v in labels(weight)]
        sign = n if mu == zero else 1
        while min(lab) < 0:
            i = lab.index(min(lab))
            weight[i] -= lab[i]
            lab = [x - lab[i] * t for x, t in zip(lab, Cartan[i])]
            sign *= -1
        if 0 not in lab:
            pieces[tuple(weight)] += sign

    def cas(v):
        return dot(v, mm([v], G)[0]) + dot(v, norms)

    total = [F(0)] * 5
    for v, mult in pieces.items():
        check(mult >= 0, "alternant multiplicities")
        if not mult:
            continue
        val = [2 * x + y for x, y in zip(mm([v], G)[0], norms)]
        num = den = 1
        for root in pos:
            num *= dot(val, root)
            den *= dot(norms, root)
        dim = exact(num, den)
        split = F(cas(v), 2 * cas(theta)) - 1
        for j in range(5):
            total[j] += mult * dim * split**j
    check(total[:4] == [d * d, 0, d, F(-d, 4)], "adjoint trace normalization")
    return d, F(total[4], d)


def weyl_check():
    samples = {
        (k, n): b
        for n in range(2, 13)
        for k, b in [("A", (2, n + 1)), ("B", (4, 2 * n - 3)), ("C", (1, n + 2))]
    }
    samples.update({("D", n): (4, 2 * n - 4) for n in range(3, 13)})
    samples.update(
        {
            ("G", 2): (F(10, 3), F(8, 3)),
            ("F", 4): (5, 6),
            ("E", 6): (6, 8),
            ("E", 7): (8, 12),
            ("E", 8): (12, 20),
        }
    )
    for (k, n), (b, c) in samples.items():
        d, L = root_trace(k, n)
        t = b + c - 2
        check(
            -2 * b * c * d == (-2 - 2 * t) * (b - 2 * t) * (c - 2 * t)
            and 16 * t**3 * L == 2 * t**3 - 3 * t * (b * c - 2 * (b + c)) + 6 * b * c,
            ("independent root traces", k, n),
        )
    check(len(samples) == 48, "Weyl checks")
    print("P1 Weyl alternants: 48 adjoint tensor traces agree through degree 4")


# Pillar 3. All polynomial coefficients are in ascending order.


def h3_inertia(a):
    m = [list(map(F, row)) for row in a]
    check(
        all(len(r) == len(m) for r in m) and m == list(map(list, zip(*m))),
        "inertia requires a symmetric rational matrix",
    )
    pos = neg = 0
    while m:
        ind = range(len(m))
        pivot = next((i for i in ind if m[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in ind for j in range(i) if m[i][j]), None)
            if pair is None:
                break
            i, j = pair
            inv = ((0, F(1, m[i][j])), (F(1, m[i][j]), 0))
            pos += 1
            neg += 1
        else:
            pair = (pivot,)
            d = m[pivot][pivot]
            pos += d > 0
            neg += d < 0
            inv = ((F(1, d),),)
        rest = [i for i in ind if i not in pair]
        # Project remaining basis vectors into the orthogonal complement.
        coeff = [[sum(m[i][j] * c for j, c in zip(pair, col)) for col in zip(*inv)] for i in rest]
        m = [
            [m[i][k] - sum(c * m[j][k] for c, j in zip(row, pair)) for k in rest]
            for row, i in zip(coeff, rest)
        ]
    return pos, neg, len(m)


def h3_mul(*ps):
    out = [1]
    for p in ps:
        r = [0] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                r[i + j] += a * b
        out = r
    return out


def h3_square(p):
    t = h3_mul(p, [c * (-1) ** i for i, c in enumerate(p)])
    check(not any(t[1::2]), "odd power in squared-root polynomial")
    return [x * (-1) ** (len(p) - 1) for x in t[::2]]


def h3_der(p):
    return [i * p[i] for i in range(1, len(p))]


def h3_quotrem(p, divisor):
    p = list(map(F, p))
    quot = [0] * (len(p) - len(divisor) + 1)
    while len(p) >= len(divisor):
        j = len(p) - len(divisor)
        quot[j] = F(p[-1], divisor[-1])
        for i, c in enumerate(divisor):
            p[i + j] -= c * quot[j]
        p.pop()
    while p and p[-1] == 0:
        p.pop()
    return quot, p


def h3_sgn(c):
    return (c > 0) - (c < 0)


def h3_sturm(p, s, radical=False):
    # Five cells cut out by [-sqrt(s),sqrt(s)] or [0,s].
    d = h3_der(p)
    g = p
    while d:
        g, d = d, h3_quotrem(g, d)[1]
    sf, rem = h3_quotrem(p, g)
    check(not rem, "square-free division")
    if len(sf) == 1:
        return (0,) * 5
    chain = [sf, h3_der(sf)]
    while len(chain[-1]) > 1:
        rem = h3_quotrem(*chain[-2:])[1]
        check(bool(rem), "non-coprime square-free part and derivative")
        chain.append([-x for x in rem])

    def side_sign(f, side, direction):
        if abs(side) == 2:  # infinities
            return h3_sgn(f[-1]) * h3_sgn(side) ** (len(f) - 1)
        sign = 1
        while f:
            if radical:
                a = sum(x * s**i for i, x in enumerate(f[::2]))
                b = side * sum(x * s**i for i, x in enumerate(f[1::2]))
                v = h3_sgn(a + b) if a * b >= 0 else h3_sgn(a) * h3_sgn(a * a - s * b * b)
            else:
                v = h3_sgn(f[0] if side < 0 else sum(x * s**i for i, x in enumerate(f)))
            if v:
                return sign * v
            sign *= direction
            f = h3_der(f)
        raise ValueError("zero member of Sturm chain")

    def changes(side, direction):
        a = [side_sign(f, side, direction) for f in chain]
        return sum(i != j for i, j in zip(a, a[1:]))

    cuts = [changes(i, j) for i, j in ((-2, 1), (-1, -1), (-1, 1), (1, -1), (1, 1), (2, -1))]
    out = tuple(i - j for i, j in zip(cuts, cuts[1:]))
    check(min(out) >= 0 and sum(out) == len(sf) - 1, ("need all roots real", p, out))
    return out


def h3_moments(p):
    # [t^j](n - t D'(t)/D(t)), D(t) = t^n p(1/t).
    a = p[::-1]
    n = len(a) - 1
    check(a[0] == 1, "monic required")
    seq = []
    for j in range(2 * n + 1):
        t = (n - j) * a[j] if j <= n else 0
        seq.append(t - sum(a[i] * seq[j - i] for i in range(1, min(j, n) + 1)))
    return seq


def h3_profiles(p, q):
    check(q > 0, "q must be positive")
    n, s = len(p) - 1, 4 * q
    out = []
    for poly, shift in ((h3_square(p), 1), (p, 0)):
        m = h3_moments(poly)
        entries = [s * a - b for a, b in zip(m[shift:], m[2:])]
        got = h3_inertia([entries[i : i + n] for i in range(n)])
        left, lo, mid, hi, right = h3_sturm(poly, s, not shift)
        check(got == (mid, left + right, n - mid - left - right), ("Sturm vs inertia", p, got))
        check((not shift or left == 0) and max(lo, hi) <= 1, "Sturm cell counts")
        out.append(got)
    return tuple(out)


def h3_bar(q, r=1):
    # Two cliques, each with the edges among r+1 marked vertices moved across.
    n = q + 2
    labels = [divmod(i, n) for i in range(2 * n)]
    return [[int(i != j and (a != b) == (max(i, j) <= r)) for b, j in labels] for a, i in labels]


def h3_examples():
    check(h3_sturm([-1, 1], 1) == (0, 0, 0, 1, 0), "upper endpoint singleton")
    check(h3_inertia([[0]]) == (0, 0, 1) and h3_inertia([[-1]]) == (0, 1, 0), "zero/negative mass")
    seq = h3_moments([1, 0, 1])
    h = [8 * a - b for a, b in zip(seq, seq[2:])]
    check(h == [18, 0, -18] and h3_inertia([h[:2], h[1:]]) == (1, 1, 0), "nonreal pair")
    check(
        h3_profiles([0, 1], 2) == ((0, 0, 1), (1, 0, 0))
        and h3_profiles([-4, 1], 4) == ((0, 0, 1),) * 2,
        "minimal endpoint controls",
    )
    check(
        h3_inertia([[0, 1], [1, 0]]) == (1, 1, 0)
        and h3_inertia([[0, 0, 1], [0, 2, 0], [1, 0, 0]]) == (2, 1, 0)
        and h3_inertia([[0, -2, 3], [-2, 0, 1], [3, 1, 0]]) == (2, 1, 0),
        "hyperbolic pivots",
    )
    for q, r, scalar in (
        (4, 2, F(9, 16)),
        (6, 3, F(1, 36)),
        (8, 4, F(81, 64)),
        (9, 4, F(160, 81)),
        (11, 5, F(740, 121)),
    ):
        p = [-r * (q - r) - (q + 1 - r) * (r + 1), 2 * r - q, 1]
        expected = h3_mul(p, [-q - 1, 1], *([[1, 1]] * (2 * q - r + 1)), *([[-1, 1]] * r))
        check(list(charpoly(h3_bar(q, r))) == expected, ("clique-deletion spectrum", q, r))
        a, b, c = h3_square(p)
        value = F(a + 4 * q * (b + 4 * q * c), q * q)
        signs = (
            ((1, 0, 1), (2, 0, 0)) if q == 4 else ((0, 1, 1) if q == 2 * r else (0, 2, 0), (0, 2, 0))
        )
        check(value == scalar and h3_profiles(p, q) == signs, ("clique-deletion profiles", q, r))
    synth = (
        (5, (1, 3, 5, 6, 7), (2, 3, 0)),
        (5, (2, 5, 6, 7, 8), (1, 4, 0)),
        (7, (1, 2, 3, 5), (4, 0, 0)),
    )
    for q, roots, prof in synth:
        p = h3_mul(*[[-x, 1] for x in roots])
        val = sum(x * (4 * q) ** j for j, x in enumerate(h3_square(p)))
        check(
            h3_sgn(val) == (-1) ** prof[1] and h3_profiles(p, q) == (prof, prof),
            ("synthetic profile", roots),
        )
    for p, sq, lin in (
        ([1], (0, 0, 0), (0, 0, 0)),
        ([0, 0, 0, 1], (0, 0, 3), (1, 0, 2)),
        (h3_mul([-8, 0, 1], [-8, 0, 1]), (0, 0, 4), (0, 0, 4)),
        (h3_mul([0, 0, 1], [-8, 0, 1], [-3, 1], [-3, 1], [3, 1]), (0, 1, 6), (1, 2, 4)),
        ([-32, 1], (0, 1, 0), (0, 1, 0)),
        ([6, -5, 1], (1, 1, 0), (1, 1, 0)),
        ([1, -8, -1, 1], (2, 1, 0), (2, 1, 0)),
    ):
        check(h3_profiles(p, 2) == (sq, lin), ("special spectrum", p))
    check(
        h3_sturm([0, -1, 1], 1) == (0, 1, 0, 1, 0) and h3_sturm([1, -2, 1], 1, True) == (0, 0, 0, 1, 0),
        "strict endpoints",
    )
    # A one-moment truncation hides the offender at 3 when q=2.
    for sq in (False, True):
        t = sum((8 - x * x) * (x * x if sq else 1) for x in (2, 3))
        check(h3_inertia([[t]]) == (1, 0, 0), "undersized moment trap")
    print(
        "P3 inertia = Sturm | 5 clique deletions, 3 synthetic, 7 controls, strict endpoints, hyperbolic pivots"
    )


def h3_lift(B, bip):
    h = len(B)
    check(
        h == 5 and all(0 <= v <= 3 for row in B for v in row) and B == list(map(list, zip(*B))),
        "symmetric 3-lift data",
    )
    labels = [divmod(i, 3) for i in range(3 * h)]

    def adjacent(i, t, j, u):
        if bip:
            return int((u - t) % 3 < B[i][j])
        if i == j:
            return int(t != u and B[i][j] == 2)
        return int(((u - t) if i < j else (t - u)) % 3 < B[i][j])

    block = [[adjacent(i, t, j, u) for j, u in labels] for i, t in labels]
    for row, (i, t) in zip(block, labels):
        check([sum(row[k : k + 3]) for k in range(0, 3 * h, 3)] == B[i], "local cover degrees")
    if not bip:
        return block
    zeros = [0] * (3 * h)
    return [zeros + r for r in block] + [list(r) + zeros for r in zip(*block)]


def h3_rank(rows):
    # Insert each generator into a triangular basis by its lowest set bit.
    seen = {}
    for x in rows:
        while x:
            p = x & -x
            if p not in seen:
                seen[p] = x
                break
            x ^= seen[p]
    return len(seen)


def h3_transpose(rows, n):
    return [sum(((x >> i) & 1) << j for j, x in enumerate(rows)) for i in range(n)]


def h3_kernel(rows, n):
    # Track dependencies among the parity-check columns.
    cols = h3_transpose(rows, n)
    image = {}
    code = [0]
    for i, col in enumerate(cols):
        witness = 1 << i
        while col:
            lead = col.bit_length()
            if lead not in image:
                image[lead] = (col, witness)
                break
            a, b = image[lead]
            col ^= a
            witness ^= b
        else:
            code += [x ^ witness for x in code]
    k = n - h3_rank(rows)
    check(
        len(set(code)) == 1 << k and all((r & x).bit_count() % 2 == 0 for x in code for r in rows),
        "kernel exhaustion",
    )
    return sorted(code, key=lambda x: (x.bit_count(), x))


def h3_from_graph(G):
    return [sum((x % 2) << i for i, x in enumerate(r)) for r in G]


def h3_tanner(G, labels):
    edges = [(v, w) for v, r in enumerate(G) for w in range(v + 1, len(G)) if r[w]]
    checks = []
    for v in range(len(G)):
        ids = [i for i, e in enumerate(edges) if v in e]
        check(len(ids) == len(labels), "local Tanner arity")
        checks.extend(
            sum(1 << i for i, x in zip(ids, labels) if (x >> j) & 1)
            for j in range(max(labels).bit_length())
        )
    return h3_kernel(checks, len(edges))


def h3_params(code, n):
    return (n, len(code).bit_length() - 1, code[1].bit_count() if len(code) > 1 else None)


def h3_hist(code):
    return {k: sum(x.bit_count() == k for x in code) for k in sorted({x.bit_count() for x in code})}


def h3_expand(G):

    n = len(G)
    adj = h3_from_graph(G)
    best = n
    witness = 0
    for k in range(1, n // 2 + 1):
        for sel in combinations(range(n), k):
            mask = sum(1 << i for i in sel)
            boundary = sum((adj[i] & ~mask).bit_count() for i in sel)
            if boundary < best * k:
                best = F(boundary, k)
                witness = mask
    return best, witness


def h3_order(a, b):

    target = ((0, 0), (0, 1), (0, 2), (2, 1), (0, 2))
    orders = [p for p in permutations(range(5)) if tuple((a[i][i], b[i][i]) for i in p) == target]
    check(len(orders) == 2, "joint diagonal labels")
    pairs = [tuple([[m[i][j] for j in p] for i in p] for m in (a, b)) for p in orders]
    check(pairs[0] == pairs[1], "swapped diagonal twins")
    return pairs[0]


def h3_tensor(rows, other, width):
    return [
        sum(y << (width * i) for i in range(x.bit_length()) if x >> i & 1) for x in rows for y in other
    ]


def h3_css(H):
    rows = h3_from_graph(H)
    n, r = len(H[0]), len(rows)
    T = h3_transpose(rows, n)
    V, W = [1 << i for i in range(n)], [1 << j for j in range(r)]

    def join(x, y):
        check(len(x) == len(y), "block heights")
        return [u | (v << (n * n)) for u, v in zip(x, y)]

    x = join(h3_tensor(rows, V, n), h3_tensor(W, T, r))
    z = join(h3_tensor(V, rows, n), h3_tensor(T, W, r))
    return x, z


def h3_badpairs(X, Z):
    return sum((x & z).bit_count() & 1 for x in X for z in Z)


def h3_hgp(H, expected=None):
    r, n = len(H), len(H[0])
    rows = h3_from_graph(H)
    s = h3_rank(rows)
    X, Z = h3_css(H)
    N = n * n + r * r
    check(len(X) == len(Z) == r * n and h3_badpairs(X, Z) == 0, "CSS check pairs")
    tx, tz = h3_transpose(X, N), h3_transpose(Z, N)
    rx, rz = h3_rank(X), h3_rank(Z)
    K = N - rx - rz
    check(rx == rz == s * (n + r - s) and K == (n - s) ** 2 + (r - s) ** 2, "Kunneth")
    if expected is not None:
        check(rows == h3_transpose(rows, n) and n == r, "symmetric distance case")
        check(
            all(u.bit_count() == 12 for u in X + Z) and all(u.bit_count() == 6 for u in tx + tz),
            "generator weights",
        )
        kernel = h3_kernel(rows, n)
        c = kernel[1]
        d = c.bit_count()
        e = c & -c
        z = h3_tensor([c], [e], n)[0]
        x = h3_tensor([e], [c], n)[0]
        check(
            (x & z).bit_count() == 1
            and z.bit_count() == x.bit_count() == d
            and h3_badpairs(X, [z]) == h3_badpairs([x], Z) == 0
            and h3_rank(X + [x]) == rx + 1
            and h3_rank(Z + [z]) == rz + 1,
            "logical witnesses",
        )
        # Each row records one coordinate of a contraction against a kernel vector.
        basis = []
        for v in kernel:
            if h3_rank(basis + [v]) > len(basis):
                basis.append(v)
        U = [1 << i for i in range(n)]
        projections = h3_tensor(U, basis, n) + [v << (n * n) for v in h3_tensor(basis, U, n)]
        check(
            h3_badpairs(projections, Z) == 0 and h3_rank(X + projections) == rx + K,
            "all non-boundary Z cycles detected by contractions",
        )
        dual = h3_tensor(basis, U, n) + [v << (n * n) for v in h3_tensor(U, basis, n)]
        check(
            h3_badpairs(dual, X) == 0 and h3_rank(Z + dual) == rz + K,
            "all non-boundary X cycles detected by contractions",
        )
        check((N, s, rx, rz, K, d) == expected, ("quantum parameters", n))
        print(
            f"P3 HGP n={n} ranks={s},{rx},{rz} checks={len(X) * len(Z)} bad=0 "
            f"N={N} K={K} dX=dZ={d} min seed={hex(c)} wtX=wtZ=12"
        )
    return N, K, s


def h3_spectral(a, b):
    G = h3_lift(a, False)
    D = h3_lift(b, True)
    L, R = h3_bar(5), h3_bar(7)
    for graph, n, k in ((G, 15, 6), (D, 30, 8), (L, 14, 6), (R, 18, 8)):
        check(
            len(graph) == n
            and graph == list(map(list, zip(*graph)))
            and all(
                len(r) == n and not r[i] and sum(r) == k and set(r) == {0, 1}
                for i, r in enumerate(graph)
            ),
            "simple regularity",
        )
    f, g = [-13, -9, 1, 1], [-7, -6, 1, 1]
    check(
        list(charpoly(G)) == h3_mul([-6, 1], [3, 1], f, [0] * 4 + [1], g, g)
        and h3_sturm(f, F(49, 4), True)[2] == h3_sturm(g, 9, True)[2] == 3
        and sum(x * 3**i for i, x in enumerate(f)) < 0,
        "degree-six spectrum",
    )
    M = [r[15:] for r in D[:15]]
    gram = [[sum(a * b for a, b in zip(x, y)) for y in M] for x in M]
    p, t = [-1, 7, -11, 1], [-19, 64, -20, 1]
    check(
        list(charpoly(gram)) == h3_mul([-64, 1], *([[-1, 1]] * 5), p, t, t)
        and h3_sturm(p, 28)[2] == h3_sturm(t, 28)[2] == 3
        and sum(x * 16**i for i, x in enumerate(t)) < 0,
        "degree-eight spectrum",
    )
    for graph, q in ((L, 5), (R, 7)):
        c = [1 - 3 * q, 2 - q, 1]
        point = F(2 * q + 1, 2)
        check(
            list(charpoly(graph)) == h3_mul([-q - 1, 1], [-1, 1], c, *([[1, 1]] * (2 * q)))
            and sum(x * point**i for i, x in enumerate(c)) < 0
            and point**2 > 4 * q,
            "barbell spectrum",
        )
    hG, wG = h3_expand(G)
    hL, wL = h3_expand(L)
    check(
        hG == 2 and hL == F(2, 7) and hG == 7 * hL and F(5, 4) == F(35, 8) * hL, "edge expansion minima"
    )

    def weak(n, k, d, lam):
        return F(n * d, k * k) * (d - lam)

    check(
        weak(45, 6, 4, F(7, 2)) == F(5, 2) and weak(42, 6, 4, F(11, 2)) < 0,
        "distance-four weak spectral estimates",
    )
    print(
        f"P3 simple lifts | 3 < lambda2(G15) < 7/2, 16 < lambda2(G30)^2 < 28 "
        f"| h={hG},{hL} cuts={hex(wG)},{hex(wL)}"
    )
    return G, D, L, R


def h3_codes(a, b, G, D, L, R):

    l6 = [3, 5, 6, 4, 2, 1]
    l8 = [8 + (i % 8) for i in range(1, 9)]
    l64 = [9, 1, 10, 2, 12, 4]
    for labels, expected in ((l6, (6, 3, 3)), (l8, (8, 4, 4)), (l64, (6, 2, 4))):
        n, k, d = expected
        rows = h3_transpose(labels, n - k)
        check(h3_params(h3_kernel(rows, n), n) == expected, "local parameters")
    check(
        h3_tanner(G, l64) == [0] and h3_params(h3_tanner(L, l64), 42) == (42, 3, 10),
        "distance-four local comparison can be vacuous",
    )
    profiles = []
    for graph, labels, expected in (
        (D, l8, (120, 3, 52)),
        (R, l8, (72, 7, 10)),
        (G, l6, (45, 5, 6)),
        (L, l6, (42, 7, 6)),
    ):
        C = h3_tanner(graph, labels)
        n = len(graph) * len(labels) // 2
        params = h3_params(C, n)
        check(params == expected, ("Tanner", params))
        profiles.append(params)
        if graph is D:
            check(h3_hist(C) == {0: 1, 52: 1, 56: 2, 64: 2, 68: 1, 120: 1}, "weight enumerator")
        if graph is R:
            check(h3_hist(C)[10] == 4, "weight-10 multiplicity")
    # Sensitivity to the five class labels for sorted-neighbor ports.
    count8 = both = 0
    for order in permutations(range(5)):

        def perm(M):
            return [[M[i][j] for j in order] for i in order]

        params = h3_params(h3_tanner(h3_lift(perm(b), True), l8), 120)
        if params == profiles[0]:
            count8 += 1
            both += h3_params(h3_tanner(h3_lift(perm(a), False), l6), 45) == profiles[2]
        if order == (0, 1, 2, 4, 3):
            check(params == (120, 3, 32), "relabeling control")
    check((count8, both) == (20, 2) and F(52, 120) == F(78, 25) * F(10, 72), "Tanner comparison")
    print(
        f"P3 Tanner {profiles} | rel. ratio=78/25 | matching orders / 120: 8-local {count8}, both {both}"
    )
    m, k, _ = h3_hgp(G, (450, 10, 200, 200, 50, 4))
    n, j, _ = h3_hgp(L, (392, 12, 192, 192, 8, 7))
    check(
        F(k * n, m * j) == F(49, 9) and F(k * n * 4**2, m * j * 7**2) == F(16, 9),
        "rate ratio and kd^2/N",
    )
    X, Z = h3_css(a)
    check(h3_badpairs([X[0] ^ 1] + X[1:], Z) == 4, "bit flip must produce four odd pairs")
    H = [[1, 1], [0, 1]]
    I = [1, 2]
    X, Z = h3_css(H)
    bad = [(z & 15) | (r << 4) for z, r in zip(Z, h3_tensor(h3_from_graph(H), I, 2))]
    check(h3_badpairs(X, Z) == 0 and h3_badpairs(X, bad) > 0, "asymmetric transpose test")


def pillar3(b5, b7, tables):
    h3_examples()
    a, b = h3_order(b5, b7)
    G, D, L, R = h3_spectral(a, b)
    h3_codes(a, b, G, D, L, R)
    small = {}
    for p in (37, 43, 61):
        inerts = []
        for ell in (2, 3, 5, 7, 11) if p == 61 else (2, 3, 5):
            B = tables[p][ell]
            cusp, rem = h3_quotrem(charpoly(B), [-1 - ell, 1])
            check(not rem, ("constant class", p, ell))
            sq, lin = h3_profiles(cusp, ell)
            dim = len(B) - 1
            loss = int((p, ell) in ((37, 2), (37, 5), (43, 2), (43, 3)))
            check(sq == (dim - loss, 0, loss) and lin == (dim, 0, 0), ("cusp", p, ell))
            inerts.append(lin)
            if ell == 2 or (p == 61 and ell in (3, 5)):
                small[p, ell] = h3_hgp(B)
        print(f"P3 B{p} cusp linear inertia {inerts}")
    check(
        list(small.values()) == [(18, 2, 2), (32, 2, 3), (50, 0, 5), (50, 18, 2), (50, 2, 4)],
        "mod 2 family",
    )
    print("P3 mod 2 HGP (N,K,rank)", small)


def l4_graph(points, edge):
    return tuple(frozenset(j for j, y in enumerate(points) if edge(x, y)) for x in points)


def l4_diagonal(graph):
    # Complement of the product, as a set of ordered pairs.
    v = range(len(graph))
    return {(x, y) for x in v for y in v if all(y in graph[z] for z in graph[x])}


def l4_identity():

    # Every loopless digraph up through order four, including all simple graphs.
    first = {}
    for n in range(1, 5):
        v = range(n)
        ident = {(x, x) for x in v}
        arcs = [(x, y) for x, y in product(v, repeat=2) if x != y]
        for labels in range(1 << len(arcs)):
            edges = {e for i, e in enumerate(arcs) if labels >> i & 1}
            g = l4_graph(v, lambda x, y: (x, y) in edges)
            symmetric = all((y, x) in edges for x, y in edges)
            antichain = all(not g[x] <= g[y] and not g[y] <= g[x] for x, y in combinations(v, 2))
            good = l4_diagonal(g) == ident
            check(good == (symmetric and antichain), "P4 diagonal criterion")
            if good and n > 1:
                check(all(g), "P4 isolation")
                if any(len(row) == n - 1 for row in g):
                    first.setdefault("universal", n)
            if all(0 < len(row) < n - 1 for row in g):
                if not symmetric and antichain:
                    first.setdefault("directed", n)
                if symmetric and len(set(g)) == n and not good:
                    first.setdefault("strict", n)
                if symmetric and len(set(g)) < n:
                    first.setdefault("twins", n)
    check(
        first == {"universal": 2, "directed": 3, "strict": 4, "twins": 4}, "P4 minimal counterexamples"
    )
    check(l4_diagonal((frozenset(),)) == {(0, 0)}, "P4 singleton convention")
    path = l4_graph(range(4), lambda x, y: abs(x - y) == 1)
    check(
        l4_diagonal(path) == {(x, x) for x in range(4)} | {(0, 2), (3, 1)},
        "P4 surplus diagonal entries",
    )
    cycle = l4_graph(range(4), lambda x, y: (x - y) % 2)
    check(len(l4_diagonal(cycle)) == 8, "P4 C4 false twins")
    wheel = l4_graph(range(6), lambda x, y: x != y and (5 in (x, y) or (x - y) % 5 in (1, 4)))
    check(
        len(l4_diagonal(wheel)) == 6 and len({a | {i} for i, a in enumerate(wheel)}) == 6,
        "P4 irregular universal with distinct closed neighborhoods",
    )
    # Exhaust all one-input terms of cost <= 2 on C5, including shared gates.
    v = range(5)
    j = set(product(v, repeat=2))
    i = {(x, x) for x in v}
    a = {(x, y) for x, y in j if (x - y) % 5 in (1, 4)}

    def ops(b, c):
        return [j - (b | c), {(x, y) for x, z in b for w, y in c if z == w}]

    for t in ops(a, a):
        check(i not in [a, t] + ops(a, t) + ops(t, a) + ops(t, t), "P4 gate lower bound")
    check(j - ops(a, j - a)[1] == i, "P4 three gates suffice on C5")


def l4_cfi(parity):

    # Even subsets of incident edges at each vertex, as sets of neighbors.
    bases = frozenset(range(5))
    flags = [
        (i, frozenset(p))
        for i in sorted(bases)
        for size in (0, 2, 4)
        for p in combinations(sorted(bases - {i}), size)
    ]

    def compatible(r, s):
        i, p = r
        j, q = s
        return i != j and ((j in p) ^ (i in q)) == (parity and {i, j} == {0, 1})

    return l4_graph(flags, compatible)


def l4_sweep(g, twist):

    v = range(40)
    check(len(g) == 40 and all(len(row) == 16 for row in g), "P4 CFI degrees")
    diag = l4_diagonal(g)
    check(diag == {(x, x) for x in v}, "P4 CFI identity")
    outside = {(x, y) for x, y in product(v, repeat=2) if y not in g[x]} - diag
    # A;Delta_p;A is a rectangle. Store each diagonal relation by its support.
    proj = [{x for x, y in diag if p in g[x] and y in g[p]} for p in v]

    def evaluate(u, marks):
        observed = set().union(*(proj[w] for w in marks))
        c = proj[u] & observed
        s = observed - proj[u] - {u}

        def through(mids):
            return {(x, y) for z in mids for x, y in product(g[z] & s, repeat=2) if (x, y) in outside}

        ungated = through(c)
        # J;Delta_u;A;V;J is J or empty.
        gate = bool(marks & g[u])
        return (ungated if gate else set()), ungated, (through(v) if gate else set())

    result = {}
    hits = extras = 0
    for u in v:
        check(not any(evaluate(u, set())), "P4 empty V")
        for w in v:
            r, ungated, weakened = evaluate(u, {w})
            edge = w in g[u]
            check(len(r) == (12 if twist and edge else 0), "P4 Phi pointwise")
            check(len(weakened) == 36 * edge, "P4 weakened common-neighbor test")
            extras += not edge and bool(ungated)
            hits += edge
            result[u, w] = r
    check(
        extras == 880 and hits == 640 and sum(map(bool, result.values())) == 640 * twist,
        "P4 ordered edges, hits and ungated false positives",
    )
    return result


def l4_permutations():
    # Fisher-Yates with deterministic 64-bit xorshift draws and rejection.
    state = 0xA13C15A6D91
    bound = (1 << 64) - 1
    for _ in range(4):
        p = list(range(40))
        for upper in range(40, 1, -1):
            while True:
                state ^= (state << 13) & bound
                state ^= state >> 7
                state ^= (state << 17) & bound
                if state <= bound - bound % upper:
                    break
            k = (state - 1) % upper
            p[upper - 1], p[k] = p[k], p[upper - 1]
        yield tuple(p)


def l4_pebbles():

    # Local defect relocation table after a pebble is lifted.
    v = set(range(5))
    for k in range(4):
        for occupied in combinations(sorted(v), k):
            free = v - set(occupied)
            for a, b in combinations(sorted(v), 2):
                defect = {a, b}
                if not defect & free:
                    continue
                if not defect <= free:
                    base = min(defect & free)
                    neighbor = min(free - {base})
                    toggled = defect ^ {base, neighbor}
                    check(
                        base not in occupied and len(toggled) == 2 and base not in toggled,
                        "P4 illegal fiber translation",
                    )
                    defect = {base, neighbor}
                check(all(not defect <= set(occupied) | {i} for i in v), "P4 game move")
    perms = list(l4_permutations())
    check(
        len(set(perms)) == 4 and all(sorted(p) == list(range(40)) for p in perms),
        "P4 permutation construction",
    )
    for twist in (0, 1):
        g = l4_cfi(twist)
        raw = l4_sweep(g, twist)
        for p in perms:
            relabeled = [None] * len(g)
            for u, neighbors in enumerate(g):
                relabeled[p[u]] = frozenset(p[w] for w in neighbors)
            moved = l4_sweep(relabeled, twist)
            check(
                all(
                    moved[p[u], p[w]] == {(p[x], p[y]) for x, y in value}
                    for (u, w), value in raw.items()
                ),
                "P4 equivariance",
            )


def l4_srg(g, n, degree, lam, mu):

    return (
        len(g) == n
        and all(len(row) == degree and i not in row and row <= set(range(n)) for i, row in enumerate(g))
        and all(
            (x in g[y]) == (y in g[x]) and len(g[x] & g[y]) == (lam if x in g[y] else mu)
            for x, y in combinations(range(n), 2)
        )
    )


def l4_designs():

    points = range(13)
    # Develop two multiplicative cosets of the cube roots of unity.
    cyclic = [frozenset((a * h + b) % 13 for h in (1, 3, 9)) for a in (1, 2) for b in points]
    # Exact cover of all 78 pairs by triangles of K13.
    edges = list(combinations(points, 2))
    covers = {p: [] for p in edges}
    for t in combinations(points, 3):
        mask = frozenset(combinations(t, 2))
        for p in mask:
            covers[p].append((mask, frozenset(t)))

    def partition(unused):
        if not unused:
            yield []
            return
        for mask, block in covers[min(unused)]:
            if mask <= unused:
                for rest in partition(unused - mask):
                    yield [block] + rest

    def disjoint_graph(blocks):
        return l4_graph(blocks, lambda x, y: len(x | y) == 6)

    other = next(
        design for design in partition(frozenset(edges)) if l4_cliques(disjoint_graph(design))[0] % 13
    )
    for design in (cyclic, other):
        check(
            len(design) == 26
            and all(len(block) == 3 for block in design)
            and all(sum(x in block and y in block for block in design) == 1 for x, y in edges),
            "P4 Steiner system",
        )
        yield disjoint_graph(design)


def l4_switch(g, cut):
    v = range(len(g))
    return l4_graph(v, lambda x, y: (x in g[y]) ^ (x in cut) ^ (y in cut))


def l4_seeds():

    cells = list(product(range(5), repeat=2))
    paley = l4_graph(
        cells, lambda a, b: a != b and ((a[0] - b[0]) ** 2 - 2 * (a[1] - b[1]) ** 2) % 5 in (1, 4)
    )

    # Prolong an idempotent Latin square of order four.
    def sym(x, y):
        if x == y:
            return 4
        if 4 in (x, y):
            return min(x, y)
        return (0, 2, 3, 1)[x] ^ (0, 3, 1, 2)[y]

    check(
        all(
            {sym(i, j) for j in range(5)} == {sym(j, i) for j in range(5)} == set(range(5))
            for i in range(5)
        ),
        "P4 Latin property",
    )
    latin = l4_graph(
        cells, lambda a, b: a != b and (a[0] == b[0] or a[1] == b[1] or sym(*a) == sym(*b))
    )
    yield paley
    yield latin
    for g in l4_designs():
        check(l4_srg(g, 26, 10, 3, 4), "P4 block disjointness graph")
        child = l4_switch(g, g[25])
        check(not child[25], "P4 isolated vertex")
        yield child[:25]


def l4_cuts(g):
    # Solve (A+3I)s = 6*1. Hex digits never carry, row sums <= 15.
    unit = [1 << (4 * i) for i in range(25)]
    columns = [3 * unit[i] + sum(unit[j] for j in row) for i, row in enumerate(g)]
    goal = 6 * sum(unit)

    def sums(indices):
        pairs = [(0, frozenset())]
        for i in indices:
            pairs += [(value + columns[i], cut | {i}) for value, cut in pairs]
        return pairs

    left = {}
    for value, cut in sums(range(12)):
        left.setdefault(value, []).append(cut)
    for value, right in sums(range(12, 25)):
        for a in left.get(goal - value, ()):
            cut = a | right
            check(
                len(cut) == 10
                and all(len(row & cut) == (3 if i in cut else 6) for i, row in enumerate(g)),
                "P4 switch",
            )
            yield cut


def l4_cliques(g):
    # Count K4 and maximal independent sets of size four.
    full = (1 << len(g)) - 1
    adj = [sum(1 << y for y in row) for row in g]
    closed = [a | (1 << x) for x, a in enumerate(adj)]

    def bit_positions(bits):
        while bits:
            i = bits.bit_length() - 1
            bits -= 1 << i
            yield i, bits

    four = 0
    maximal = 0
    for a, rest in bit_positions(full):
        for b, tail in bit_positions(rest & adj[a]):
            for c, suffix in bit_positions(tail & adj[b]):
                four += (adj[c] & suffix).bit_count()
        for b, tail in bit_positions(rest & ~adj[a]):
            ab = closed[a] | closed[b]
            for c, suffix in bit_positions(tail & ~adj[b]):
                abc = ab | closed[c]
                for d, _ in bit_positions(suffix & ~adj[c]):
                    maximal += (abc | closed[d]) == full
    return four, maximal


def l4_atoms(g, pins):
    # Color 0 = nonedge, 1 = edge, 2 = unpinned diagonal.
    n = len(g)
    v = range(n)
    p = [[int(y in g[x]) for y in v] for x in v]
    for x in v:
        p[x][x] = 2
    for c, x in enumerate(pins, start=3):
        p[x][x] = c
    m = 3 + len(pins)
    while True:
        # Distinct sets of outgoing atoms isolate all sources via R;J.
        # Transposition gives the corresponding target partition.
        if len({frozenset(row) for row in p}) == n:
            return n * n
        bits = [[1 << x for x in row] for row in p]
        refined = []
        names = {}
        for row in p:
            # For each left atom, union its intermediate vertices' entire rows
            # in parallel, storing one bit per right atom at each destination.
            groups = {}
            for z, left in enumerate(row):
                if left not in groups:
                    groups[left] = bits[z].copy()
                else:
                    acc = groups[left]
                    for j, mask in enumerate(bits[z]):
                        acc[j] |= mask
            support = tuple(sorted(groups))
            dest = zip(*(groups[a] for a in support))
            new = []
            for j, products in enumerate(dest):
                code = row[j], support, products
                new.append(names.setdefault(code, len(names)))
            refined.append(new)
        if len(names) == m:
            return m
        check(m < len(names) <= n * n, "P4 refinement monotonicity")
        m, p = len(names), refined


def l4_maps(g, h):
    """Enumerate isomorphisms between two cubic-neighborhood SRGs."""
    v = range(26)

    def recur(a, b, num):
        while True:
            # Refine simultaneously by neighbor color histograms (base 16).
            names = {}

            def step(rows, colors):
                weights = [1 << (4 * c) for c in colors]
                values = [(colors[i], sum(weights[x] for x in row)) for i, row in enumerate(rows)]
                return [names.setdefault(k, len(names)) for k in values]

            a = step(g, a)
            b = step(h, b)
            if sorted(a) != sorted(b):
                return
            if len(names) == num:
                break
            num = len(names)
        if num == 26:
            p = tuple(b.index(i) for i in a)
            check(all({p[j] for j in g[i]} == h[p[i]] for i in v), "P4 graph bijection")
            yield p
            return
        sizes = [a.count(c) for c in range(num)]
        _, color = min((size, c) for c, size in enumerate(sizes) if size > 1)
        a[a.index(color)] = num
        for i in v:
            if b[i] == color:
                w = b.copy()
                w[i] = num
                yield from recur(a, w, num + 1)

    yield from recur([0] * 26, [0] * 26, 1)


def l4_paley(p):

    check(l4_atoms(p, ()) == 3 and l4_atoms(p, (0,)) == 33, "P4 Paley k<2")
    check(all(l4_atoms(p, (0, i)) == 325 for i in range(1, 25)), "P4 Paley k=2")
    # Transport a tested triple only by checked graph automorphisms fixing zero.
    perms = []
    cells = [divmod(i, 5) for i in range(25)]
    for k in sorted(p[0]):
        a, b = cells[k]
        for sign in (-1, 1):
            perm = [5 * ((a * x + sign * 2 * b * y) % 5) + (b * x + sign * a * y) % 5 for x, y in cells]
            check(
                perm[0] == 0
                and len(set(perm)) == 25
                and all({perm[y] for y in row} == p[perm[i]] for i, row in enumerate(p)),
                "Paley field symmetries",
            )
            perms.append(perm)
    scores = {}
    for i, j in combinations(range(1, 25), 2):
        if (i, j) not in scores:
            size = l4_atoms(p, (0, i, j))
            for perm in perms:
                pair = tuple(sorted((perm[i], perm[j])))
                check(scores.setdefault(pair, size) == size, "Paley orbit agreement")
    triples = Counter(scores.values())
    check(triples == {325: 36, 625: 240}, "P4 Paley k=3")
    check(l4_atoms(p, (0, 1, 2)) == 325 and l4_atoms(p, (0, 1, 5)) == 625, "P4 Paley explicit triples")


def l4_spectra(g, maps):

    v = range(26)
    bar = tuple(frozenset(v) - row - {i} for i, row in enumerate(g))
    check(l4_srg(bar, 26, 15, 8, 9), "P4 complement parameters")
    check(l4_atoms(g, ()) == l4_atoms(bar, ()) == 3, "P4 bare closure")
    singles = {}
    for i in v:
        if i in singles:
            continue
        size = l4_atoms(g, (i,))
        check(size == l4_atoms(bar, (i,)), "P4 complement singles")
        for perm in maps:
            check(singles.setdefault(perm[i], size) == size, "P4 singleton orbit")
    one = [singles[i] for i in v]
    two = {}
    for i, j in combinations(v, 2):
        if (i, j) in two:
            continue
        # Full closure persists under extra pins. Use verified bijections
        # for the orbits of pairs whose singletons are both non-discrete.
        if 676 in (one[i], one[j]):
            two[i, j] = 676
        else:
            size = l4_atoms(g, (i, j))
            check(size >= max(one[i], one[j]), "P4 lost refinement")
            for p in maps:
                pair = tuple(sorted((p[i], p[j])))
                check(two.setdefault(pair, size) == size, "P4 orbit inconsistency")
    check(len(two) == 325 and max(two.values()) == 676, "P4 k=2")
    witness = next(pair for pair, value in two.items() if value == 676)
    check(l4_atoms(g, witness) == l4_atoms(bar, witness) == 676, "P4 complementary witness")
    return tuple(sorted(Counter(one).items())), tuple(sorted(Counter(two.values()).items()))


def l4_census():

    representatives = {}
    switching = []
    for index, g in enumerate(l4_seeds()):
        check(l4_srg(g, 25, 12, 5, 6), "P4 child parameters")
        if index == 0:
            l4_paley(g)
        old = set(representatives)
        cuts = list(l4_cuts(g))
        check(len(set(cuts)) == len(cuts), "P4 duplicate cut")
        for cut in cuts:
            h = l4_switch(g + (frozenset(),), cut)
            check(l4_srg(h, 26, 10, 3, 4), "P4 switched parameters")
            key = l4_cliques(h)
            check(key not in old, "P4 two-graph overlap")
            rep = representatives.setdefault(key, h)
            if h != rep:
                check(next(l4_maps(h, rep), None) is not None, "P4 unchecked merger")
        types = sorted(set(representatives) - old)
        check(
            types
            == (
                [(10, 210)],
                [(10, 136), (12, 124)],
                [(1, 95), (13, 104)],
                [(0, 115), (0, 116), (2, 100), (2, 104), (8, 164)],
            )[index],
            "P4 classes by seed",
        )
        switching.append((len(cuts), len(representatives) - len(old)))
    check(switching == [(130, 1), (30, 2), (14, 2), (14, 5)], "P4 switching census")
    l4_upper(representatives)
    profiles = {}
    for key, g in sorted(representatives.items()):
        maps = list(l4_maps(g, g))
        check(maps and len(set(maps)) == len(maps), "P4 automorphisms")
        one, two = l4_spectra(g, maps)
        profiles[key] = (len(maps), one, two)
    expected = {
        (0, 115): (1, ((676, 26),), ((676, 325),)),
        (0, 116): (2, ((356, 6), (676, 20)), ((356, 15), (676, 310))),
        (1, 95): (3, ((228, 2), (676, 24)), ((228, 1), (676, 324))),
        (2, 100): (2, ((356, 6), (676, 20)), ((356, 15), (676, 310))),
        (2, 104): (6, ((132, 2), (356, 12), (676, 12)), ((132, 1), (356, 42), (676, 282))),
        (8, 164): (6, ((132, 2), (356, 12), (676, 12)), ((132, 1), (356, 42), (676, 282))),
        (10, 136): (4, ((188, 2), (356, 8), (676, 16)), ((188, 1), (356, 28), (676, 296))),
        (10, 210): (120, ((46, 6), (132, 20)), ((132, 10), (188, 15), (356, 180), (676, 120))),
        (12, 124): (
            6,
            ((139, 3), (242, 2), (356, 9), (676, 12)),
            ((139, 3), (242, 7), (356, 36), (676, 279)),
        ),
        (13, 104): (39, ((228, 26),), ((228, 13), (676, 312))),
    }
    check(profiles == expected, "P4 exact singles and pairs spectra")
    singles = [entry[1] for entry in profiles.values()]
    check(
        sum(s[-1][0] == 676 for s in singles) == 8
        and sorted(Counter(singles).values()) == [1] * 6 + [2] * 2,
        "P4 spectrum collisions",
    )
    # At K4=0 each edge belongs to zero copies of K4.
    zeros = [entry[1] for (k, _), entry in profiles.items() if k == 0]
    check(len(zeros) == 2 and zeros[0] != zeros[1], "P4 local fingerprint collision")
    collisions = sorted(
        sorted(k for (k, _), entry in profiles.items() if s == entry[1])
        for s, count in Counter(singles).items()
        if count > 1
    )
    check(collisions == [[0, 2], [2, 8]], "P4 distinct K4 spectrum collisions")


def pillar4():
    l4_identity()
    l4_pebbles()
    print(
        "P4 identity iff symmetry + antichain | P4 counterexample | CFI 0/1600 vs 640/640 edges x12 | 4 shuffles | controls pass"
    )
    l4_census()
    print(
        "P4 Paley 3/33/325/625 | switches 130/30/14/14 -> 1/2/2/5 | SRG single 8/10 pair 10/10 | 8 spectra + complements"
    )


def l4_upper(representatives):

    def cubic():
        # Adjacent vertices come first within each cell of equal row history.

        def canon(g):
            # Minimize actual adjacency words over all choices of the next pivot.

            def rec(order, parts):
                while parts and len(parts[0]) == 1:
                    x = parts[0][0]
                    order += [x]
                    keep = []
                    for p in parts[1:]:
                        a = [y for y in p if y in g[x]]
                        b = [y for y in p if y not in g[x]]
                        if a:
                            keep.append(a)
                        if b:
                            keep.append(b)
                    parts = keep
                if not parts:
                    return sum(
                        (
                            1 << (i * 10 + j)
                            for i, x in enumerate(order)
                            for j, y in enumerate(order)
                            if y in g[x]
                        )
                    )
                return min(
                    (
                        rec(order[:], [[x], [y for y in parts[0] if y != x]] + parts[1:])
                        for x in parts[0]
                    )
                )

            return rec([], [list(range(10))])

        g = [set() for x in range(10)]

        def rec(x, parts):
            if x == 10:
                yield tuple(map(frozenset, g))
                return
            check(parts[0][0] == x, "P4 cubic row order")

            def choose(parts, need):
                if not parts:
                    if need == 0:
                        yield ([], [])
                    return
                p = parts[0]
                for n in range(min(len(p), need) + 1):
                    for picked, sub in choose(parts[1:], need - n):
                        yield (p[:n] + picked, [a for a in (p[:n], p[n:]) if a] + sub)

            for add, parts2 in choose([parts[0][1:]] + parts[1:], 3 - len(g[x])):
                if any((len(g[v]) == 3 for v in add)):
                    continue
                for y in add:
                    g[y].add(x)
                    g[x].add(y)
                yield from rec(x + 1, parts2)
                for y in add:
                    g[y].remove(x)
                    g[x].remove(y)

        seen = set()
        for h in rec(0, [list(range(10))]):
            key = canon(h)
            if key not in seen:
                seen.add(key)
                yield h

    # One domain bit per six-element subset of the 15 non-neighbors.
    w = [sum((1 << x for x in p)) for p in combinations(range(15), 6)]

    def pack(pred):
        return int("".join(("1" if pred(y) else "0" for y in w[::-1])), 2)

    allw = (1 << len(w)) - 1
    include = [pack(lambda y: y >> x & 1) for x in range(15)]
    forbidden = [include[x + 1] & ~include[x] for x in range(14)]

    @cache
    def primaries(dup):
        # Exclude 01 on adjacent columns still tied by their prefixes.
        ok = allw
        while dup:
            bit = dup & -dup
            ok &= ~forbidden[bit.bit_length() - 1]
            dup -= bit
        return ok

    @cache
    def dots(y):
        # val[i] indexes masks meeting the processed coordinates in i places.
        positions = [include[x] for x in range(15) if y >> x & 1]
        val = [allw]
        for a in positions:
            val = (
                [val[0] & ~a]
                + [val[i] & ~a | val[i - 1] & a for i in range(1, len(val))]
                + [val[-1] & a]
            )
        return val

    def patterns(h):
        # C-row intersections follow from the neighbor-neighbor block.
        c = []
        p = [[3 - int(y in h[x]) - len(h[x] & h[y]) for y in range(10)] for x in range(10)]
        targets = [[j for j in range(10) if max(h[j] | {j}) == i and petersen(h)] for i in range(10)]

        def step(i, choices, dup):
            if i == 10:
                yield tuple(c)
                return
            bits = choices[0] & primaries(dup)
            while bits:
                pos = bits & -bits
                bits -= pos
                y = w[pos.bit_length() - 1]
                x = dots(y)
                rest = [q & x[p[i][j]] for j, q in enumerate(choices[1:], i + 1)]
                if all(rest):
                    c.append(y)
                    # For the zero local-cycle case, force a matching in each
                    # column as soon as a vertex and its neighbors are known.
                    for j in targets[i]:
                        a, b, d = [c[x] for x in h[j]]
                        if c[j] & ~((a ^ b ^ d) & ~(a & b & d)):
                            break
                    else:
                        yield from step(i + 1, rest, dup & ~(y ^ y >> 1))
                    c.pop()

        yield from step(0, [allw] * 10, (1 << 14) - 1)

    def petersen(h):
        return all((len(h[x] & h[y]) == int(x not in h[y]) for x, y in combinations(range(10), 2)))

    def complete(h, c):
        # Solve CD first, then enforce symmetry and the D-square equations.
        bits_all = []
        for x in range(15):
            index = [j for j, row in enumerate(c) if row >> x & 1]
            if len(index) != 4:
                return
            index = set(index)
            bits = allw ^ include[x]
            for i, row in enumerate(c):
                bits &= dots(row)[4 - int(i in index) - len(h[i] & index)]
                if not bits:
                    return
            bits_all.append(bits)
        adj = [None] * 15

        def extend(remaining, domains):
            if not remaining:
                yield tuple(adj)
                return
            x = min(remaining, key=lambda y: domains[y].bit_count())
            bits = domains[x]
            rem = remaining - {x}
            while bits:
                pos = bits & -bits
                bits -= pos
                row = w[pos.bit_length() - 1]
                ok = True
                new = domains.copy()
                for y in rem:
                    edge = row >> y & 1
                    cn = sum((bool(r >> x & r >> y & 1) for r in c))
                    if 4 - edge - cn < 0:
                        ok = False
                        break
                    new[y] &= dots(row)[4 - edge - cn]
                    new[y] &= include[x] if edge else ~include[x]
                    if not new[y]:
                        ok = False
                        break
                if ok:
                    adj[x] = row
                    yield from extend(rem, new)

        yield from extend(set(range(15)), bits_all)

    def make(h, c, d):
        root = frozenset(range(10))
        left = tuple((h[x] | {25} | {10 + y for y in range(15) if c[x] >> y & 1} for x in range(10)))
        right = tuple(
            (
                frozenset((x for x in range(10) if c[x] >> y & 1))
                | {10 + z for z in range(15) if d[y] >> z & 1}
                for y in range(15)
            )
        )
        return left + right + (root,)

    def highest(g):

        def key(n):
            h = [g[x] & n for x in n]
            t = sum((len(g[x] & g[y] & n) for x in n for y in g[x] & n))
            q = sum((len(a & b) * (len(a & b) - 1) for a, b in combinations(h, 2)))
            return (t, q)

        top = key(g[-1])
        return all((key(n) <= top for n in g[:-1]))

    found = {}
    stages = [0] * 4
    for h in cubic():
        check(len(h) == 10 and all((len(x) == 3 for x in h)), "P4 cubic template")
        stages[0] += 1
        for c in patterns(h):
            stages[1] += 1
            for d in complete(h, c):
                stages[2] += 1
                g = make(h, c, d)
                check(l4_srg(g, 26, 10, 3, 4), "P4 complete rooted graph")
                if highest(g):
                    stages[3] += 1
                    k = l4_cliques(g)
                    check(k in representatives, "P4 unknown fingerprint")
                    prior = found.get(k, representatives[k])
                    check(next(l4_maps(g, prior), None) is not None, "P4 census missing type")
                    found.setdefault(k, g)
    check(stages == [21, 10395, 821, 123], "P4 exhaustive search totals")
    check(set(found) == set(representatives), "P4 rooted coverage")
    print("P4 exhaustive SRG bound | cubic, C, D, maximal root", stages, "| types", len(found))


def main():
    tables = {p: quaternion(p) for p in (11, 23, 37, 41, 43, 47, 53, 59, 61)}
    pillar1(tables)
    weyl_check()
    tower2(tables)
    pillar3(tables[61][5], tables[61][7], tables)
    pillar4()
    print("ALL_FOUR_PILLARS_CERTIFIED")


if __name__ == "__main__":
    main()
