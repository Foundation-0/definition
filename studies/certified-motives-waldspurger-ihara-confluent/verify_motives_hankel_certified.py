#!/usr/bin/env python3
"""Standalone arithmetic witnesses for the four mathematical audit sections.

Build classes as stable planes. Find maps by norm shells and congruences.
Recheck central-value vanishing with modular symbols independent of those maps.
No input data files, numerical approximations or optimization-dependent checks.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def exact(x):
    check(x.denominator == 1, "nonintegral coordinate")
    return x.numerator


def quotient(a, b):
    n, r = divmod(a, b)
    check(not r, "inexact division")
    return n


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mv(matrix, vector):
    return [dot(row, vector) for row in matrix]


def mm(left, right):
    return [mv(list(zip(*right)), row) for row in left]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def det(matrix):
    # Clear row denominators and eliminate by fraction-free minors.
    a, scale = [], 1
    for row in matrix:
        d = lcm(*(x.denominator for x in row))
        a.append([exact(d*x) for x in row])
        scale *= d
    last = 1
    for k in range(len(a)):
        if not a[k][k]:
            pivot = next((i for i in range(k+1, len(a)) if a[i][k]), None)
            if pivot is None:
                return F(0)
            a[k], a[pivot] = a[pivot], a[k]
            scale *= -1
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                a[i][j] = quotient(a[k][k]*a[i][j]-a[k][j]*a[i][k], last)
        last = a[k][k]
    return F(last, scale)


def dual4(rows):
    # Linear forms giving coordinates in this row basis.
    volume = det(rows)
    check(volume, "dependent lattice generators")
    forms = [[(-1)**(i+j) * det([r[:j]+r[j+1:] for t, r in enumerate(rows) if t != i])
              / volume for j in range(4)] for i in range(4)]
    check(mm(rows, list(zip(*forms))) == eye(4), "basis change")
    return forms


def conj(v):
    return (v[0], -v[1], -v[2], -v[3])


def scaled(v, n):
    return tuple(quotient(x, n) for x in v)


def square_box(n):
    return range(-isqrt(n), isqrt(n)+1)


class Order:
    """Quaternion coordinates are four integers, with common denominator d."""

    def __init__(self, p, alternate=False):
        self.p = p
        if alternate:
            check(p == 11, "alternate presentation")
            self.q, self.d = 3, 6
            self.b = [(6, 0, 0, 0), (3, 3, 0, 0), (0, 0, 3, 3), (0, 2, 0, 2)]
        elif p == 37:
            self.q, self.d = 2, 4
            self.b = [(4, 0, 0, 0), (0, 4, 0, 0), (2, 0, 2, 2), (0, 1, 2, 1)]
        else:
            self.q, self.d = 1, 2
            self.b = [(2, 0, 0, 0), (0, 2, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1)]
        self.weights = (1, self.q, p, p*self.q)
        self.inv = dual4(self.b)
        self.table = [[tuple(map(exact, mv(self.inv, self.mul(u, v))))
                       for v in self.b] for u in self.b]
        gram = [[quotient(2*dot([a*w for a, w in zip(u, self.weights)], v), self.d**2)
                 for v in self.b] for u in self.b]
        check(det(gram) == p*p and all(gram[i][i] % 2 == 0 for i in range(4)),
              "trace discriminant")
        check(pow(-self.q, (p-1)//2, p) == p-1, "local division test")
        # A proper unital suborder Z + 2 O has index eight.
        check(det([[x * (2 if i else 1) * (2 if j else 1)
                    for j, x in enumerate(r)] for i, r in enumerate(gram)]) == 64*p*p,
              "nonmaximal order trap")
        self.sums = {}
        self.bound = 0
        self.maps = {}

    def mul(self, u, v):
        # Multiply ordered monomials i^a j^b. Moving j past i changes sign.
        acc = [0]*4
        for a, x in enumerate(u):
            for b, y in enumerate(v):
                c = -1 if (a & 2 and b & 1) else 1
                if a & b & 1:
                    c *= -self.q
                if a & b & 2:
                    c *= -self.p
                acc[a ^ b] += c*x*y
        return scaled(acc, self.d)

    def planes(self, r):
        # Enumerate each reduced basis over the residue field once.
        for piv in combinations(range(4), 2):
            free = [k for k in range(4) if k not in piv]
            spots = [(i, j) for i, k in enumerate(piv) for j in free if j > k]
            for values in product(range(r), repeat=len(spots)):
                rows = [eye(4)[k] for k in piv]
                for (i, j), a in zip(spots, values):
                    rows[i][j] = a
                stable = True
                for table, z in product(self.table[1:], rows):
                    v = mv(list(zip(*table)), z)
                    if any((v[k]-v[piv[0]]*rows[0][k]-v[piv[1]]*rows[1][k]) % r
                           for k in free):
                        stable = False
                        break
                if stable:
                    lift = rows + [[r*t for t in eye(4)[j]] for j in free]
                    check(abs(det(lift)) == r*r, "wrong ideal index")
                    yield r, tuple(map(tuple, mm(lift, self.b)))

    def shell(self, n):
        b = n*self.d**2
        if b > self.bound:
            self.bound = b*2
            self.sums.clear()
            for x in square_box(self.bound):
                for y in square_box((self.bound-x*x)//self.q):
                    self.sums.setdefault(x*x+self.q*y*y, []).append((x, y))
        for z in square_box(b//self.p):
            for t in square_box((b//self.p-z*z)//self.q):
                rem = b-self.p*(z*z+self.q*t*t)
                for x, y in self.sums.get(rem, ()):
                    yield x, y, z, t

    def constraints(self, source, target):
        # y represents right multiplication by y / N(source).
        # Test each I*y basis image directly in N(source)*J.
        a, rows = source
        dual = dual4(target[1])
        conditions = set()
        for z in rows:
            raw = [self.mul(z, tuple(self.d*t for t in e)) for e in eye(4)]
            for form in dual:
                coeff = [dot(form, col)/(a*self.d) for col in raw]
                mod = lcm(*(x.denominator for x in coeff))
                if mod > 1:
                    conditions.add((mod, *(exact(x*mod) % mod for x in coeff)))
        return sorted(conditions)

    def morphisms(self, source, target, degree):
        key = source, target
        if key not in self.maps:
            self.maps[key] = self.constraints(source, target)
        rules = self.maps[key]
        for x, y, z, t in self.shell(source[0]*target[0]*degree):
            if all((i*x+j*y+k*z+l*t) % m == 0 for m, i, j, k, l in rules):
                yield x, y, z, t

    def classes(self):
        reps = [(1, tuple(self.b))]
        for r in (3, 5, 7):
            batch = list(self.planes(r))
            check(len(batch) == r+1, "left planes")
            for candidate in batch:
                if all(next(self.morphisms(old, candidate, 1), None) is None for old in reps):
                    reps.append(candidate)
            if self.p == 43 and r == 5:
                check(len(reps) == 3 and sum(F(1, len(list(self.morphisms(a, a, 1))))
                      for a in reps) == F(5, 4), "incomplete candidate set trap")
        return reps


def trace_curve(model, q):
    a, b, c = model
    counts = [0]*q
    for y in range(q):
        counts[(y*y+y) % q] += 1
    return q-sum(counts[(((x+a)*x+b)*x+c) % q] for x in range(q))


def conductor_test(model, p):
    a, b, c = model
    b2, b4, b6, b8 = 4*a, 2*b, 1+4*c, a*(1+4*c)-b*b
    delta = -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
    check(delta and delta % p == 0 and (b2*b2-24*b4) % p, "multiplicative reduction")
    while delta % p == 0:
        delta //= p
    check(abs(delta) == 1, "other bad reduction")


def darts(order, reps, units, paths):
    # Double orbits are indexed darts. Their indices count arrows modulo postunits.
    index, records = {}, []
    for (i, j), paths_ij in paths.items():
        for y in sorted(paths_ij):
            if (i, j, y) in index:
                continue
            orbit = set()
            for u in units[i]:
                uy = scaled(order.mul(u, y), reps[i][0])
                coset = {scaled(order.mul(uy, v), reps[j][0]) for v in units[j]}
                check(len(coset) == len(units[j]), "postcomposition must act freely")
                orbit.update(coset)
            check(orbit <= paths_ij, "orbit closure")
            for z in orbit:
                check((i, j, z) not in index, "overlapping orbits")
                index[i, j, z] = len(records)
            records.append((i, j, quotient(len(orbit), len(units[j])), y))
    out = [(i, j, k, index[j, i, conj(y)]) for i, j, k, y in records]
    check(all(out[t][3] == index[j, i, conj(y)] for (i, j, y), t in index.items()),
          "dual descends to orbits")
    return out


def build_tower(p, orbits):
    o = Order(p)
    reps = o.classes()
    units = [set(o.morphisms(a, a, 1)) for a in reps]
    sizes = list(map(len, units))
    check(sizes == {11: [4, 6], 23: [4, 2, 6], 37: [2]*3, 43: [4, 2, 2, 2]}[p],
          "unit census")
    mass = sum(F(1, u) for u in sizes)
    check(mass == F(p-1, 24) and mass-F(1, sizes[-1]) != mass, "mass completion")
    h = len(reps)
    check(all(abs(det(b)) == n*n*abs(det(o.b)) for n, b in reps), "square indices")
    check(isqrt(2)**2 != 2, "flooring cannot certify a lattice norm")
    idx = range(h)
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    end = {11: 23, 23: 13, 37: 31, 43: 13}[p]
    tower = {}
    for l in [1]+[n for n in primes if n <= end and n != p]+[p]:
        paths = {(i, j): set(o.morphisms(reps[i], reps[j], l))
                 for i, j in product(idx, repeat=2)}
        for (i, j), maps in paths.items():
            check({conj(z) for z in maps} == paths[j, i], "duality")
        m = [[quotient(len(paths[i, j]), sizes[j]) for j in idx] for i in idx]
        expected = 1 if l in (1, p) else l+1
        check(all(sum(row) == expected for row in m), "degree")
        check(all(m[i][j]*sizes[j] == m[j][i]*sizes[i] for i in idx for j in idx),
              "reciprocal unit metric")
        check(all(mm(m, t) == mm(t, m) for t in tower.values()), "Hecke commutation")
        if l in (2, 3, 5):
            orbits[p, l] = darts(o, reps, units, paths)
        tower[l] = m
    check(tower[1] == eye(h) and mm(tower[p], tower[p]) == eye(h), "ramified square")
    if p != 37:
        m = tower[2]
        check(any(m[i][j]*sizes[i] != m[j][i]*sizes[j] for i in idx for j in idx),
              "direct weights on row matrix must fail")
    if p == 11:
        alt = Order(11, True)
        alt_id = (1, tuple(alt.b))
        for n in (1, 2, 3, 5):
            for ring, a, i in ((o, reps[0], 0), (alt, alt_id, 1)):
                shell = list(ring.morphisms(a, a, n))
                check(len(shell) == sizes[i]*tower[n][i][i], "alternate order")
                check(all(all(abs(t) <= b for t, b in zip(mv(ring.inv, y), (4, 4, 3, 3)))
                          for y in shell), "597 box coverage")
    if p == 37:
        sub = o.b[:3]+[(0, 2, 0, 2)]
        check(abs(det(sub)) == 2*abs(det(o.b)) and
              all(x.denominator == 1 for u in sub for v in sub
                  for x in mv(dual4(sub), o.mul(u, v))), "index two order")
    if p == 43:
        check(sum(tower[2][0][:-1]) == 1, "omitted class trap")
    w = [u//2 for u in sizes]
    neg = [0]*h
    if p in (37, 43):
        neg[1:3] = [1, -1]
    length = sum(F(a*a, b) for a, b in zip(neg, w))
    proj = [[F(neg[i]*neg[j], w[j])/length if length else F(0)
             for j in idx] for i in idx]
    check(mm(proj, proj) == proj and all(tower[p][i][j] == int(i == j)-2*proj[i][j]
                                       for i in idx for j in idx), "reflection")
    check(any(2*proj[i][j]-int(i == j) != tower[p][i][j] for i in idx for j in idx),
          "Chebyshev sign trap")
    print("P1", p, "norms", [a for a, _ in reps], "units", sizes, "mass", mass,
          "Frob", [row.index(1) for row in tower[p]])
    return tower, o, reps, units, w


def polynomial_action(m, v, s, t):
    y = mv(m, v)
    return [a-s*b+t*c for a, b, c in zip(mv(m, y), y, v)]


def trace(m):
    return sum(row[i] for i, row in enumerate(m))


def eigensystems(p, tower, w):
    h = len(w)
    idx = range(h)
    eig = {11: [((-1, -10, -20), [2, -3])], 23: [],
           37: [((0, -1, 0), [0, 1, -1]), ((1, -23, -50), [2, -1, -1])],
           43: [((1, 0, 0), [0, 1, -1, 0])]}[p]
    for model, vector in eig:
        conductor_test(model, p)
        check(sum(F(x, u) for x, u in zip(vector, w)) == 0, "cuspidal")
        check(trace_curve(model, p) in (-1, 1), "bad trace")
    quadratics = []
    for l, m in tower.items():
        if l == 1:
            continue
        values = [trace_curve(a, l) for a, v in eig]
        for val, (_, v) in zip(values, eig):
            check(mv(m, v) == [val*x for x in v], "elliptic point counts")
            check(l == p or val*val < 4*l, "elliptic bound")
        if p in (23, 43):
            trivial = 1 if l == p else l+1
            s = trace(m)-trivial-sum(values)
            t = quotient(s*s-trace(mm(m, m))+trivial**2+dot(values, values), 2)
            columns = ([2, -1, 0], [0, 1, -3]) if p == 23 else ([4, -1, -1, 0], [2, 0, 0, -1])
            for v in columns:
                check(sum(F(x, u) for x, u in zip(v, w)) == 0 and
                      all(dot(v, z) == 0 for _, z in eig), "surface basis")
                check(not any(polynomial_action(m, v, s, t)), "quadratic restriction")
            if l == p:
                check((s, t) == (2, 1), "surface ramified sign")
                continue
            disc = s*s-4*t
            base = 5 if p == 23 else 8
            check(disc >= 0 and base*isqrt(disc//base)**2 == disc, "Hecke field")
            check((disc == 0) == (p == 23 and l == 13), "field generator trap")
            if l == 2 or (l == 3 and p == 43):
                check((s, t) == ((-1, -1) if p == 23 else (0, -2)), "field polynomial")
            r, z = F(s*s-2*t, l), F(t*t, l*l)
            check(r < 8 and 16-4*r+z > 0, "both real embeddings")
            quadratics.append((l, s, t))
    if p == 23:
        # Trace -1 and norm -1 for the negative golden ratio.
        check(det([[0, 1], [1, -1]]) == -1 and
              any(polynomial_action([[0, 1], [1, -1]], [1, 0], 1, -1)),
              "field norm does not fix the trace")
        check(all(tower[7][i][j] == tower[5][i][j]+2*int(i == j) ==
                  2*tower[2][i][j]+2*int(i == j) for i in idx for j in idx), "Hecke relations")
    if quadratics:
        print("P1", p, "(prime,trace,norm)", quadratics)
    return eig


def kronecker(d, n):
    check(n > 0, "positive denominator")
    val, r = 1, 2
    while n > 1 and val:
        if n % r:
            r += 1
            continue
        n //= r
        if d % r == 0:
            val = 0
        elif r == 2:
            val *= 1 if d % 8 in (1, 7) else -1
        elif pow(d, (r-1)//2, r) != 1:
            val = -val
    return val


def null_line(relations):
    # Sparse elimination. The true real or imaginary period supplies a
    # nonzero solution. A single free coordinate fixes all period ratios.
    n = len(relations[0])
    basis = {}
    for row in relations:
        r = {k: F(x) for k, x in enumerate(row) if x}
        while r:
            k = min(r)
            c = r[k]
            if k not in basis:
                basis[k] = {j: a/c for j, a in r.items()}
                break
            for j, a in basis[k].items():
                t = r.get(j, 0)-c*a
                if t:
                    r[j] = t
                else:
                    r.pop(j, None)
    check(len(basis) == n-1, "symbol line dimension")
    v = [F(0)]*n
    for i in reversed(range(n)):
        v[i] = -sum(x*v[j] for j, x in basis[i].items()) if i in basis else F(1)
    check(not any(mv(relations, v)), "symbol equations")
    return v


class Symbols:
    def __init__(self, p, a2):
        self.p = p
        common, reflect = [], []
        for r in range(p+1):
            c, d = (1, r) if r < p else (0, 1)
            start, end = ((-1, r), (0, 1)) if c else ((0, 1), (1, 0))
            i = self.index(c, d)
            v = [0]*(p+1)
            v[i] += 1
            v[self.index(d, -c)] += 1
            common.append(v)
            v = [0]*(p+1)
            for x, y in ((c, d), (d, -c-d), (-c-d, c)):
                v[self.index(x, y)] += 1
            common.append(v)
            v = [0]*(p+1)
            v[i] -= a2
            for (x, y), sign in ((start, -1), (end, 1)):
                for s, t in ((2*x, y), (x, 2*y), (x+y, 2*y)):
                    for j in self.path(s, t):
                        v[j] += sign
            common.append(v)
            reflect.append((i, self.index(-c, d)))
        self.lines = {}
        for sign in (1, -1):
            equations = common.copy()
            for i, j in reflect:
                v = [0]*(p+1)
                v[i] += 1
                v[j] -= sign
                equations.append(v)
            self.lines[sign] = null_line(equations)

    def index(self, c, d):
        p = self.p
        check(c % p or d % p, "projective row")
        return d*pow(c, -1, p) % p if c % p else p

    def path(self, x, y):
        # Successive continued fraction convergents starting from infinity.
        a, b, c, d = 1, 0, 0, 1
        while y:
            q, t = divmod(x, y)
            x, y = y, t
            a, b, c, d = q*a+b, a, q*c+d, c
            orientation = a*d-b*c
            check(abs(orientation) == 1, "Farey neighbors")
            yield self.index(orientation*c, d)

    def twist(self, D):
        v = self.lines[1 if D > 0 else -1]
        m = abs(D)
        return sum(kronecker(D, a)*sum(v[j] for j in self.path(a, m))
                   for a in range(1, m+1))


def fundamental(D):
    if D % 4 == 1:
        k = D
    elif D % 16 in (8, 12):
        k = D//4
    else:
        return False
    return k != 1 and all(k % (a*a) for a in range(2, isqrt(abs(k))+1))


def forms(D):
    check(D < 0 and fundamental(D), "field discriminant")
    for a in range(1, isqrt((-D)//3)+1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b-D, 4*a)
            if rem or c < a or gcd(a, b, c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            yield a, b, c


def genus_signs(reduced, d1, d2):
    check(d1 < 0 < d2 and fundamental(d1) and fundamental(d2) and gcd(d1, d2) == 1,
          "genus discriminants")
    signs = []
    for a, b, c in reduced:
        vals = {a*x*x+b*x*y+c*y*y for x, y in product(range(-5, 6), repeat=2)}
        signs_here = {(kronecker(d1, v), kronecker(d2, v))
                      for v in vals if gcd(v, d1*d2) == 1}
        check(len(signs_here) == 1, "genus sign witnesses")
        i, j = signs_here.pop()
        check(i == j and abs(i) == 1, "factor characters")
        signs.append(i)
    check(signs == [1, -1], "nontrivial character of a group of order two")
    return signs


def embeddings(order, reps, units, D):
    p = order.p
    h = len(list(forms(D)))
    leg = kronecker(D, p)
    u = {-3: 3, -4: 2}.get(D, 1)
    t = D % 2
    counts, cycle = [], []
    for rep, group in zip(reps, units):
        a = rep[0]
        points = {x for x in order.morphisms(rep, rep, quotient(t*t-D, 4))
                  if 2*x[0] == t*a*order.d}
        counts.append(len(points))
        orientations = [0, 0]
        check({conj(x) for x in points} == points, "conjugate embedding")
        while points:
            x = min(points)
            orbit = {scaled(order.mul(order.mul(g, x), conj(g)), a*a) for g in group}
            check(x in orbit and orbit <= points and len(orbit)*2*u == len(group),
                  "embedding orbit or centralizer")
            points -= orbit
            residues = {v[1]*pow(a*order.d, -1, p) % p for v in orbit}
            check(len(residues) == 1, "orientation descends")
            r = residues.pop()
            check((D+4*order.q*r*r) % p == 0 and bool(r) == (leg == -1),
                  "residue field orientation")
            orientations[int(2*r > p)] += 1
        if leg == -1:
            check(orientations[0] == orientations[1], "balanced orientations")
        cycle.append(orientations[0])
        check(counts[-1]*2*u == sum(orientations)*len(group), "raw count normalization")
    check(sum(cycle) == (0 if leg == 1 else h), "one orbit class number")
    check(sum(F(k, len(g)) for k, g in zip(counts, units)) == F((1-leg)*h, 2*u),
          "Eichler embedding mass")
    return counts, cycle


def silver_period(c):
    # Coefficients of 1 and sqrt(2) in evaluation on the silver eigenline.
    return c[1]+c[2]-2*c[3], c[3]-2*c[0]


def verify_cycles(p, tower, order, reps, units, w, eig):
    symbols = [Symbols(p, trace_curve(a, 2)) for a, _ in eig]
    for (model, v), sym in zip(eig, symbols):
        eps = trace_curve(model, p)
        check(bool(sym.twist(1)) == (eps == 1), "untwisted central value")
        print("P1 modular symbols", p, "a2", trace_curve(model, 2),
              "root number", eps, "untwisted", sym.twist(1))
        if eps == -1:
            a = F(19, 20)
            b = F(2, 5)
            check(trace_curve(model, 2) == -2 and (2*F(314, 100))**2 > p*a*a and
                  1+a+a*a/2+a**3/6 > 1/b and a/(1+a) > b/2+2*b*b/(3*(1-b)),
                  "rank one tail hypotheses")
    if p in (11, 23):
        for D in (-3, -4, -15):
            counts, cycle = embeddings(order, reps, units, D)
            if D in (-3, -4):
                check(sum(counts) == 2 and sum(cycle) == 1, "exceptional units")
        if p == 11:
            check(counts == [4, 6] and cycle == [1, 1], "unit correction at eleven")
            check(embeddings(order, reps, units, -11)[1] == [1, 0], "ramified orientation")
        return
    genus = {-15: -3, -20: -4, -24: -3, -35: -7, -52: -4, -427: -7}
    tests = [-3, -4, -7, -8, -11, -15, -19, -20, -23, -24, -31, -35, -40, -59]
    tests += [-427] if p == 37 else [-52, -68, -447]
    zeros = []
    for D in tests:
        raw, c = embeddings(order, reps, units, D)
        eps_twist = -kronecker(D, p)
        check(mv(tower[p], c) == c, "fixed unsigned divisor")
        if eps_twist == -1:
            check(not any(raw), "split obstruction")
            if D == -3:
                check(symbols[0].twist(D) != 0, "local obstruction is not a central zero")
            if p == 43 and D == -20:
                check(symbols[0].twist(-4) == 0, "split genus exception")
            continue
        va = eig[0][1]
        check(dot(c, va) == 0 and symbols[0].twist(D) == 0, "odd twists")
        if p == 37:
            vb = eig[1][1]
            val = symbols[1].twist(D)
            period = dot(c, vb)
            check(raw == [2*x for x in c] and all(i == 1 for i in w), "level 37 metric")
            check(bool(period) == bool(val), "modular symbol versus Gross divisor")
            check(eps_twist == 1 and kronecker(D, p) != eps_twist, "missing parity sign")
            if D == -8:
                check(3*raw[0] != sum(raw), "using the common left order")
            print("P1 37b1", D, "symbol", val, "Gross evaluation", period)
            if not period:
                check(c == [1]*3, "balanced divisor")
                zeros.append(D)
            elif D != -427:
                check(F(period**2, dot(vb, vb)) == F(2, 3), "one-orbit projection")
        else:
            if D in (-4, -11):
                check(raw == [2*x for x in c], "exceptional unit stabilizer")
                check(c == eye(4)[0 if D == -4 else 3] and any(silver_period(c)),
                      "rational basepoint and silver projection")
            if D in (-68, -447):
                wrong = [F(x, z) for x, z in zip(c, w)] if D == -68 else raw
                check(any(silver_period(c)) != any(silver_period(wrong)), "false zero trap")
                check((D == -447) == (not any(silver_period(c))), "true weighted zero")
        check(va[1] != 0 and va[0] == 0, "arbitrary basepoint trap")
        print("P1 CM", p, D, "raw", raw, "divisor", c)
        if D in genus:
            d1 = genus[D]
            d2 = quotient(D, d1)
            signs = genus_signs(list(forms(D)), d1, d2)
            places = [i for i, n in enumerate(c) for _ in range(n)]
            signed = [sum(s for j, s in zip(places, signs, strict=True) if j == i)
                      for i in range(len(c))]
            factor = kronecker(d1, p)
            check(kronecker(d2, p) == -factor, "twist signs")
            check(mv(tower[p], signed) == [-factor*x for x in signed], "signed Frobenius")
            value = dot(signed, va)
            product_symbol = symbols[0].twist(d1)*symbols[0].twist(d2)
            check(bool(value) == bool(product_symbol), "genus product central test")
            if D in (-15, -20, -24, -35):
                check(signed == va and value == 2 and factor == 1, "signed genus period")
                check(not any(x+y for x, y in zip(signed, mv(tower[p], signed))),
                      "transport by Frobenius cancels the signed sums")
                length = sum(F(x*x, v) for x, v in zip(va, w))
                check(value**2/length == 2 and (2*value)**2/length == 8,
                      "two-orientation square trap")
            if p == 37:
                check(dot(signed, vb) == 0 and symbols[1].twist(d1) == 0,
                      "opposite eigenspace")
                if D == -427:
                    check(not any(signed) and factor == 1 and not symbols[0].twist(61),
                          "two classes can have the same image")
            else:
                check(any(silver_period(signed)) == (D == -52), "silver signed projection")
            print("P1 genus", p, D, signed, "symbols",
                  symbols[0].twist(d1), symbols[0].twist(d2))
    if p == 37:
        check(zeros == [-23, -31, -59], "exact even-sign zeros")
        print("P1 verified 37b1 even-sign central zeros", zeros)
    else:
        for m, sign in ((tower[2], 1), (tower[p], 0)):
            a, b = [0, 1, 1, -2], [-2, 0, 0, 1]
            check(mv(m, a) == ([2*x for x in b] if sign else a) and
                  mv(m, b) == (a if sign else b), "silver vector over Q(sqrt(2))")
        twice_i = (0, 2*order.d, 0, 0)
        check(not fundamental(-16) and twice_i in set(order.morphisms(reps[0], reps[0], 4))
              and scaled(twice_i, 2) in units[0], "nonoptimal trace-norm solution")


def order_witnesses(o, reps):
    # The products generate a lattice in O. Certify its index by full minors.
    for n, basis in reps:
        rows = [tuple(map(exact, mv(o.inv, o.mul(conj(x), y))))
                for x, y in product(basis, repeat=2)]
        idx = 0
        for subset in combinations(rows, 4):
            idx = gcd(idx, exact(det(subset)))
        check(idx == n**4, "right order covolume")
        dual = dual4(basis)
        check(all(t.denominator == 1 for x in o.b for y in basis
                  for t in mv(dual, o.mul(x, y))), "left ideal stability")
        check((n == 1) == all(t.denominator == 1 for x in o.b for y in basis
                              for t in mv(dual, o.mul(y, x))), "wrong ideal side")
    # Local split at 13 by action on a stable plane of the order mod 13.
    _, plane = next(o.planes(13))
    axes = dual4(plane)[:2]
    images = []
    for x in o.b:
        matrix = [list(map(exact, mv(axes, o.mul(x, v)))) for v in plane[:2]]
        images.append(matrix)
    check(exact(det([m[0]+m[1] for m in images])) % 13, "faithful action mod 13")
    for i, j in product(range(4), repeat=2):
        # Matrices act on rows, hence the order is reversed.
        m = mm(images[j], images[i])
        for s, t in product(range(2), repeat=2):
            check((m[s][t]-dot(o.table[i][j], [b[s][t] for b in images])) % 13 == 0,
                  "local product")
    check(exact(det(o.b)) % o.p and
          all(all(x % o.p == 0 for x in o.mul(u, v))
              for u in [[o.d*x for x in row] for row in eye(4)[2:]]
              for v in [[o.d*x for x in row] for row in eye(4)[2:]]), "square-zero radical")


def minimal_failures(p, o, reps, units, w):
    if p not in (37, 43):
        return
    repeated, lost, invented = [], [], []
    for m in range(3, 448):
        D = -m
        if not fundamental(D) or kronecker(D, p) != -1:
            continue
        if p == 37 and len(list(forms(D))) != 2:
            continue
        raw, c = embeddings(o, reps, units, D)
        if p == 37:
            if max(c) == 2:
                repeated.append(D)
        else:
            twice = [F(x, t) for x, t in zip(c, w)]
            true_zero = not any(silver_period(c))
            if true_zero and any(silver_period(raw)):
                lost.append(D)
            if not true_zero and not any(silver_period(twice)):
                invented.append(D)
    if p == 37:
        check(repeated == [-427], "first collapsed class pair")
    else:
        check(lost == [-447] and invented == [-68, -95, -111, -388],
              "least discriminants of weight mistakes")


def localizers(p, tower, eigen):
    qs = [q for q in tower if q not in (1, p)]
    samples = [[trace_curve(a, q) for q in qs] for a, _ in eigen]
    sums = [sum(F(t, q) for t, q in zip(v, qs)) for v in samples]
    if p == 37:
        check(sums == [F(-309060604, 103488385), F(10803316057, 20056049013)]
              and sums[1]-sums[0] > F(7, 2) and samples[0][-2] == 6 == -samples[1][-2],
              "trace bias reversal")
    if p == 43:
        check(sums == [F(-5531, 2145)] and samples[0][4] == 3, "43 trace bias")
    for v in samples:
        nodes = [F(t*t, q) for t, q in zip(v, qs)]
        b = [sum(x**(k+1)*(4-x) for x in nodes) for k in range(11)]
        r = len(set(nodes)-{0, 4})
        check(r >= 5 and all(st_hankel(b, j) > 0 for j in range(1, 6)),
              "empirical scalar localizers")
    if p == 37:
        nodes = [F(t*t, q) for t, q in zip([3]+samples[0][1:], qs)]
        bad = [sum(x**(k+1)*(4-x) for x in nodes) for k in range(3)]
        check(bad[0] > 0 and st_hankel(bad, 2) < 0, "single corrupted trace")
    if p not in (23, 43):
        return
    moments = [F(0)]*11
    for j, q in enumerate(qs):
        # Restrict power traces by subtracting scalar eigenvalues.
        m = tower[q]
        power = eye(len(m))
        for k in range(len(moments)):
            rest = trace(power)-(q+1)**(2*k)-sum(v[j]**(2*k) for v in samples)
            moments[k] += F(rest, q**k)
            power = mm(power, mm(m, m))
    b = [4*x-y for x, y in zip(moments[1:], moments[2:])]
    check(all(st_hankel(b, j) > 0 for j in range(1, 6)), "surface localizers")
    seq = []
    if p == 23:
        check(4**2-4*(-1) == 20 and 16-4*9+F(1, 4) == F(-79, 4),
              "field membership alone")
        op, trivial, r = [[-x for x in row] for row in tower[2]], [-3], 1
    else:
        op = [[a+int(i == j) for j, a in enumerate(v)] for i, v in enumerate(tower[2])]
        trivial, r = [4, -1], 2
    m = eye(len(op))
    for k in range(10):
        seq.append(trace(m)-sum(t**k for t in trivial))
        m = mm(m, op)
    check(seq[:2] == [2, r] and all(t == r*s+x for x, s, t in zip(seq, seq[1:], seq[2:])),
          "Lucas and Pell traces")

# Pillar 2. Compute both ST laws from moments and use bordered determinants.
def st_u(k, z):
    return sum(((-1) ** j * comb(k - j, j) * (2 * z) ** (k - 2 * j)
                for j in range(k // 2 + 1)), F(0))


def st_t(k, z):
    if k == 0:
        return F(1)
    return st_u(k, z) - z * st_u(k - 1, z)


def st_add(base, x, weight):
    u = F(x, 2) - 1
    column = [weight * st_t(k, u) for k in range(len(base))]
    return [[a + column[abs(j - i)] for j, a in enumerate(row)]
            for i, row in enumerate(base)]


def st_outer(base, v, weight):
    return [[a + weight * v[i] * v[j] for j, a in enumerate(row)]
            for i, row in enumerate(base)]


def st_pair(base, v, y):
    # The bordered determinant equals -det(base) v^T base^(-1) y.
    border = [list(row) + [b] for row, b in zip(base, y)]
    return F(-det(border + [list(v) + [0]]), det(base))


def st_hankel(c, n, start=0):
    return det([c[start+i:start+i+n] for i in range(n)])


def st_catalan(c):
    right = [4 * a - b for a, b in zip(c, c[1:])]
    for n in range(1, 15):
        got = tuple(st_hankel(a, n, s) for a in (c, right) for s in (0, 1))
        check(got == (1, 1, 2 * n + 1, n + 1), "Catalan quartet")
        pal = sum(comb(n - 1, k) * 4 ** (n - 1 - k) * (-1) ** k * c[k]
                  for k in range(n))
        check(pal == comb(2 * n - 1, n - 1), "reflected Catalan moments")
    for point, den, first in ((F(9, 2), 1000, 4), (F(-1, 2), 1000, 5),
                              (F(5), 10 ** 6, 6)):
        raw = [a + F(point ** j, den) for j, a in enumerate(c)]
        wall = [4 * a - b for a, b in zip(raw[1:], raw[2:])]
        for d in range(first + 1):
            check(st_hankel(raw, d + 1) > 0, "positive unweighted Hankel")
            check((1 if d < first else -1) * st_hankel(wall, d + 1) > 0,
                  "finite-order false negative for boundary weighting")


def st_lags(c, size):
    # Evaluate the functional on T_k(x/2-1) by polynomial arithmetic.
    previous, current = [], [1]
    for _ in range(size):
        yield sum(r * t for r, t in zip(current, c))
        nxt = [0] * (len(current) + 1)
        for j, coeff in enumerate(current):
            nxt[j] -= 2 * coeff
            nxt[j + 1] += coeff
        for j, coeff in enumerate(previous):
            nxt[j] -= coeff
        if not previous:
            nxt = [-1, F(1, 2)]
        previous, current = current, nxt


def st_identities(base, x, w):
    n, u = len(base), F(x, 2) - 1
    t = [st_t(i, u) for i in range(n)]
    y = [st_u(i - 1, u) for i in range(n)]
    b = F(x * (4 - x), 4)
    mid = st_outer(base, t, w)
    update = st_add(base, x, w)
    check(update == st_outer(mid, y, w * b), "Chebyshev factor and indices")
    h = st_pair(base, t, t)
    g = st_pair(base, y, y)
    f = st_pair(base, t, y)
    r = st_pair(mid, y, y)
    check(det(mid) == det(base) * (1 + w * h) > 0, "rank one lemma")
    check(det(update) == det(mid) * (1 + w * b * r), "signed update")
    check(det(update) == det(base) * ((1 + w*h) * (1 + w*b*g) - b*w*w*f*f),
          "mixed determinant term")
    if x == 4:
        a = F(n - 1, 2)
        d = [i - a for i in range(n)]
        check(f == a*h and r == st_pair(base, d, d) + a*a*h / (1 + w*h),
              "endpoint correction to the dipole")
    if x >= 4:
        # Absorb the squares of the half-angle factors into the two weights.
        even, odd, g0, g1 = st_centered(n, u)
        check(update == st_outer(st_outer(base, even, w*g0), odd, -w*g1),
              "centered even and odd decomposition")
        check(st_pair(base, even, odd) == 0, "centrosymmetry")
        check(det(update) == det(base) * (1 + w*g0*st_pair(base, even, even))
              * (1 - w*g1*st_pair(base, odd, odd)), "centered determinant")


def st_centered(n, u):
    even, odd = [], []
    for i in range(n):
        twice = 2*i + 1 - n
        k = abs(twice) // 2
        h = st_u(k - 1, u)
        if n % 2:
            even.append(st_t(k, u))
            odd.append(h if twice > 0 else -h)
        else:
            even.append(st_u(k, u) - h)
            q = st_u(k, u) + h
            odd.append(q if twice > 0 else -q)
    if n % 2:
        return even, odd, F(1), u*u - 1
    return even, odd, F(u + 1, 2), F(u - 1, 2)


def st_energy(v, step):
    # Solve (L/2) z = v separately on each residue class by differences.
    total = F(0)
    for r in range(step):
        part = v[r::step]
        k = len(part)
        z = F(0)
        dz = F(2 * sum((k-i)*a for i, a in enumerate(part)), k+1)
        for a in part:
            z += dz
            total += a * z
            dz -= 2*a
        check(z + dz == 0, "Dirichlet boundary")
    return total


def st_continuous(c):
    for step in (1, 2):
        lag = list(st_lags(c[step-1:], 22))
        check(lag[0] == 1 and lag[step] == F(-1, 2)
              and all(t == 0 for i, t in enumerate(lag) if i not in (0, step)),
              "squared and shifted ST laws have distinct lags")
        for n in range(1, len(lag) + 1):
            base = [[lag[abs(i-j)] for i in range(n)] for j in range(n)]
            ones = [1] * n
            d = [F(2*i+1-n, 2) for i in range(n)]
            lengths = [len(d[r::step]) for r in range(step)]
            target = F(1, 2 ** n)
            for k in lengths:
                target *= k+1
            check(det(base) == target, "ST Dirichlet determinant")
            c0 = sum(F(k*(k+1)*(k+2), 6) for k in lengths)
            check(st_pair(base, ones, ones) == c0, "constant energy")
            if step == 1:
                q = F(comb(n+3, 5), 3)
            elif n % 2:
                q = F((n-1)*(n+1)*(n+2)*(n+3)*(n+5), 1440)
            else:
                q = F(comb(n+4, 5), 12)
            check(st_pair(base, d, d) == st_energy(d, step) == q, "dipole")
            if n <= 6:
                for x in (-3, 0, F(5, 3), 4, F(17, 4)):
                    st_identities(base, x, F(2, 3))
            if n == 2:
                z = 6 if step == 2 else 7
                check(det(st_add(base, z, 1)) == 0, "ST model threshold")
        # A finite scale check on both parities, separate from the limit proof.
        scale = 1440 if step == 2 else 360
        for n in (63, 64):
            w = F(3, 5)
            for num in (4, 6):
                delta = F(num * scale, 5 * w * n ** 5)
                _, s, _, g1 = st_centered(n, 1 + delta / 2)
                check((num - 5) * (w*g1*st_energy(s, step) - 1) > 0,
                      "N^5 threshold scale and weight")
    eye = [[1, 0], [0, 1]]
    check(det(st_add(eye, -3, 1)) == F(-9, 4), "missed lower exterior")
    check(det(st_add(eye, 6, 1)) == 0 and det(st_add(eye, 7, 1)) < 0,
          "strict threshold")
    check(det(st_add([[1]], 100, 1)) == 2 and det(st_add([[1]], 2, -2)) == -1,
          "size one and negative weight")
    check(st_pair([[1, 0], [0, 2]], [1, 1], [-1, 1]) != 0,
          "reversal symmetry cannot be dropped")
    check(st_pair(st_add(eye, 4, 1), [0, 1], [0, 1]) == F(2, 3) != F(1, 2),
          "endpoint substitute is not exact")


def st_empirical():
    atoms = {}
    for p in (3, 7, 11, 13, 17, 19, 23, 29):
        # Count the possible ordinates by tabulating residues with multiplicities.
        multiplicity = [0] * p
        for y in range(p):
            multiplicity[y*y % p] += 1
        a = p - sum(multiplicity[(x**3 + x + 1) % p] for x in range(p))
        atoms[p] = F(a*a, p)
    check(len(set(atoms.values())) == 7 and list(atoms.values()).count(0) == 2,
          "coincident lower endpoint")
    # Each published decimal is a lower bin edge. Check both ends directly.
    for harmonic, bins, scale in (
        (False, (626043678, 447928800, 404254337, 400507835, 400025489, 400001985),
         10**8),
        (True, (5090219, 4262184, 4017016, 4001961), 10**6)
    ):
        w = F(1, 5 if harmonic else 1)
        full = [[0]*16 for _ in range(16)]
        for p, x in atoms.items():
            full = st_add(full, x, F(1, p if harmonic else 1))

        def corner(n):
            return [row[:n] for row in full[:n]]

        if not harmonic:
            check(det(st_add(corner(2), F(394907754, 12685673), w)) == 0,
                  "empirical N=2 root")
        for n, digits in enumerate(bins, 3):
            a = corner(n)
            check(det(st_add(a, F(digits, scale), w)) > 0
                  and det(st_add(a, F(digits+1, scale), w)) < 0, "threshold bracket")
        for x, first in [(5, 4)] + ([] if harmonic else [(F(36, 5), 3),
                                                        (F(4001, 1000), 7)]):
            check(all((first - n if n < first else -1) * det(st_add(corner(n), x, w))
                      > 0 for n in range(1, first+1)), "finite-order masking")
        if not harmonic:
            r8 = st_pair(st_add(corner(8), 4, 1), range(8), range(8))
            for a, sign in ((1000207330, 1), (1000207331, -1)):
                x8 = 4 + F(a, 10**9 * r8)
                check(sign * det(st_add(corner(8), x8, w)) > 0, "N=8 ratio bracket")
            check(det(corner(13)) > 0 and det(corner(14)) == 0, "finite rank")
            check(det(st_add(corner(14), 4, w)) > 0
                  and det(st_add(corner(15), 4, w)) == 0, "rank at the endpoint")
            for e, sign in ((13, -1), (14, 1)):
                check(sign * det(st_add(corner(14), 4 + F(1, 10**e), w)) > 0,
                      "N=14 still has a positive threshold gap")
            check(det(st_add(corner(15), 5, w)) < 0
                  and det(st_add(corner(16), 5, w)) == 0, "singular indefinite trap")


def verify_st():
    c = [comb(2*k, k) // (k+1) for k in range(34)]
    st_catalan(c)
    st_continuous(c)
    st_empirical()
    print("P2 PASS | Catalan d=0..13 | ST N=1..22 | lag 2: 1440 | lag 1: 360 | finite rank 13")

def graph_det(A, x, y):
    """det(x I - y A) by scalar arithmetic."""
    return det([[(x if i == j else 0) - y * a for j, a in enumerate(row)]
                for i, row in enumerate(A)])


def graph_darts(A):
    """One explicit indexing. It need not agree with geometric duality."""
    darts = []
    for i, row in enumerate(A):
        for j in range(i + 1, len(A)):
            a, b = row[j], A[j][i]
            check((a > 0) == (b > 0), "reversible support")
            if a:
                # The greatest common divisor is the chosen number of pairs.
                x, y = a, b
                while y:
                    x, y = y, x % y
                for _ in range(x):
                    s = len(darts)
                    darts.extend([(i, j, a // x, s + 1), (j, i, b // x, s)])
        for _ in range(row[i] // 2):
            s = len(darts)
            darts.extend([(i, i, 1, s + 1), (i, i, 1, s)])
        if row[i] % 2:
            darts.append((i, i, 1, len(darts)))
    return darts


def graph_edge_test(A, q, darts):
    h, d = len(A), len(darts)
    recovered = [[0] * h for _ in A]
    fixed = 0
    for e, (i, j, k, r) in enumerate(darts):
        check(0 <= i < h and 0 <= j < h and 0 <= r < d and k >= 1
              and int(k) == k, "valid indexed dart")
        check(tuple(darts[r][:2]) == (j, i) and darts[r][3] == e, "reversal")
        recovered[i][j] += k
        fixed += int(r == e)
    check(recovered == A, "weighted incidences recover adjacency")
    pairs = (d - fixed) // 2
    H = [[int(j == a) * weight - int(r == f)
          for f, (a, _, weight, _) in enumerate(darts)]
         for _, j, _, r in darts]
    check(all(min(row) >= 0 and sum(row) == q for row in H), "exclude one inverse")
    # Clear all possible denominators. Both sides have degree at most d + 2h.
    for u in range(d + 2 * h + 1):
        lhs = (1 - u*u)**h * graph_det(H, 1, u)
        rhs = (1 - u*u)**pairs * (1 + u)**fixed * graph_det(A, 1 + q*u*u, u)
        check(lhs == rhs, "indexed edge determinant")
    return pairs, fixed


def graph_barbell(q):
    half = q + 2
    vertices = [(s, i) for s in (1, -1) for i in range(half)]
    A = [[int((s == t and i != j and max(i, j) >= 2)
              or (s != t and i == j and i < 2))
          for t, j in vertices] for s, i in vertices]
    n = len(A)
    degree = q + 1
    check(all(sum(row) == degree for row in A), "barbell degrees")
    reached = {0}
    for _ in vertices:
        reached.update({j for i in reached for j, edge in enumerate(A[i]) if edge})
    check(len(reached) == n, "barbell connected")
    # Directly test the action on every vector (1,x) for x = 0,1.
    for x in (0, 1):
        vec = [s * (1 if i < 2 else x) for s, i in vertices]
        target = [s * (-1 + q*x if i < 2 else 2 + (q-1)*x) for s, i in vertices]
        check([sum(a*b for a, b in zip(row, vec)) for row in A] == target,
              "antisymmetric quotient")
    for x in range(-half, half + 1):
        residual = x*x - (q-2)*x - (3*q-1)
        expected = (x-degree) * (x-1) * (x+1)**(2*q) * residual
        check(graph_det(A, x, 1) == expected, "complete barbell spectrum")
    # Recover the two squared spectral values' power sums from the FULL graph.
    second = [[sum(a*b for a, b in zip(row, col)) for col in A] for row in A]
    m2 = sum(row[i] for i, row in enumerate(second)) - degree**2
    m4 = sum(v*v for row in second for v in row) - degree**4
    b_all = F(4*q*m2 - m4, q*q*(n-1))
    total = F(m2-(2*q+1), q)
    squares = F(m4-(2*q+1), q*q)
    product = (total*total - squares) / 2
    return total, product, F(4*total-squares, 2), b_all


def verify_graph(tower, orbits):
    # Expected scalar eigenvalues and (trace, norm) of the quadratic factors.
    # Each entry is checked as a polynomial identity against a computed matrix.
    data = {
        11: [((-2,), ()), ((-1,), ()), ((1,), ())],
        23: [((), (-1, -1)), ((), (0, -5)), ((), (-2, -4))],
        37: [((-2, 0), ()), ((-3, 1), ()), ((-2, 0), ())],
        43: [((-2,), (0, -2)), ((-2,), (0, -2)), ((-4,), (4, 2))],
    }
    ordinary = []
    for p, cases in data.items():
        for q, (roots, quad) in zip((2, 3, 5), cases):
            A = [list(map(int, row)) for row in tower[p][q]]
            check(all(v >= 0 and v == tower[p][q][i][j] for i, row in enumerate(A)
                      for j, v in enumerate(row)), "integral vertex counts")
            n = len(A)
            check(n == 1 + len(roots) + len(quad), "factor degree")
            check(all(a*a < 4*q for a in roots), "scalar Ramanujan bound")
            if quad:
                s, c = quad
                check(s*s >= 4*c and 8*q > s*s - 2*c
                      and (4*q+c)**2 > 4*q*s*s, "both quadratic roots strict")
            for u in range(-n, n+1):
                z = 1 + q*u*u
                value = (1-u) * (1-q*u)
                for a in roots:
                    value *= z-a*u
                if quad:
                    value *= z*z-s*u*z+c*u*u
                check(graph_det(A, z, u) == value, "polynomial factorization")
            symmetric = all(a == A[j][i] for i, row in enumerate(A)
                            for j, a in enumerate(row))
            check(symmetric == (p == 37), "ordinary graph symmetry obstruction")
            if symmetric and all(row[i] % 2 == 0 for i, row in enumerate(A)):
                ordinary.append((p, q))
            pairs, fixed = graph_edge_test(A, q, graph_darts(A))
            if p == 37:
                check(fixed == {2: 1, 3: 0, 5: 2}[q], "odd diagonal obstruction")
            if (p, q) == (11, 2):
                check((pairs, fixed) == (1, 1) and graph_det(A, -1, 1) == -4,
                      "smallest asymmetric case and wrong quadratic sign")
            measured = graph_edge_test(A, q, orbits[p, q])
            check(measured == {11: ((1, 1), (1, 2), (2, 2)), 23: ((2, 2), (3, 2), (6, 0)),
                               37: ((4, 1), (6, 0), (8, 2)), 43: ((5, 1), (7, 0), (11, 0))}
                  [p][(2, 3, 5).index(q)], "unit orbits under duality")
            print("P3 edge orbits", p, q, measured)
    check(ordinary == [(37, 3)], "ordinary adjacency classification")
    # One vertex with two darts admits two reversals with different zetas.
    loop = [(0, 0, 1, 1), (0, 0, 1, 0)]
    legs = [(0, 0, 1, 0), (0, 0, 1, 1)]
    check(graph_edge_test([[2]], 1, loop) == (1, 0)
          and graph_edge_test([[2]], 1, legs) == (0, 2), "reversal ambiguity")
    P, Q, b, all_b = graph_barbell(5)
    check((P, Q) == (F(37, 5), F(196, 25)) and 8-P > 0
          and 16-4*P+Q == F(-144, 25), "barbell product and sum-only trap")
    check(b == F(-237, 50) and all_b == F(-28, 325), "pair versus all cusps")
    P, Q, b, all_b = graph_barbell(4)
    check(16-4*P+Q == F(-39, 16) and b == F(-9, 16) and all_b == F(117, 176),
          "smaller barbell masks outlier at degree zero")
    # Two normalized squares above 4 fool the product test alone.
    x, y = F(9, 2), F(5)
    check((4-x)*(4-y) > 0 and 8-x-y < 0, "product-only trap")
    # Equal weights, normalized squares 0 and 4. Both annihilate B.
    mu = [F(0**k + 4**k, 2) for k in range(5)]
    check(all(4*mu[k+1] == mu[k+2] for k in range(3))
          and 4*mu[0] > mu[1], "weak versus strict bound at endpoints")
    bad_moments = [F(2*2**k + 5**k, 3) for k in range(5)]
    weighted = [4*x-y for x, y in zip(bad_moments[1:], bad_moments[2:])]
    check(weighted[0] > 0 and st_hankel(weighted, 2) < 0, "two-node masking")
    check(st_hankel([1, 2, 4], 2) == 0, "positive support can lose rank")
    parallel = [[0, 3], [3, 0]]
    check(all(graph_det(parallel, t, 1) == t*t-9 for t in (-3, 0, 3))
          and 9 > 4*2, "both bipartite trivial factors require removal")
    print("P3 strict cusp factors 12/12, ordinary adjacency 1/12, indexed Bass 12/12")
    print("P3 barbell product -144/25, pair B0 -237/50, nontrivial B0 -28/325")


def pol_minor(sequence, size, shift=0):
    return det([sequence[i + shift:i + shift + size] for i in range(size)])


def pol_check_spectrum(atoms):
    size = 2 * len(atoms)
    predicted = 1
    for r, (node, weight) in enumerate(atoms):
        predicted *= -(weight * node) ** 2
        for earlier, _ in atoms[:r]:
            predicted *= (node - earlier) ** 8
    moments = [sum(weight * node**j for node, weight in atoms)
               for j in range(2 * size + 1)]
    # The determinant has degree at most size in a. Use size + 1 distinct points.
    for t in range(size + 1):
        a = F(t - size // 2, 3)
        data = [(a + j) * s for j, s in enumerate(moments)]
        check(pol_minor(data, size) == predicted, "confluent interpolation")
    check(pol_minor(data, size + 1) == 0, "oversize Hankel rank bound")
    if predicted:
        # Apply the proposed minimal polynomial as successive shift factors.
        for node, _ in atoms:
            for _ in range(2):
                data = [v - node * u for u, v in zip(data, data[1:])]
        check(not any(data), "squared annihilator")
    return predicted


def pol_confluence():
    x, y, z = F(1, 2), F(-1, 3), F(1, 5)
    pair = [(x, 2), (y, 1)]
    check(det([]) == 1 and pol_check_spectrum([(1, 1)]) == -1, "minimal sign trap")
    check(pol_check_spectrum([(1, 2)]) % 2 == 0, "vanishing weight mod two")
    check(pol_check_spectrum([(2, 3)]) == -36, "one node sign and powers")
    check(pol_check_spectrum([(1, 1), (3, 1)]) == 2304, "eighth power and sign")
    check(pol_check_spectrum(pair) == F(390625, 15116544), "double and single")
    check(pol_check_spectrum(pair + [(z, 3)]) < 0, "three node sign")
    signed = pair + [(z, -4), (2, F(-7, 5))]
    check(pol_check_spectrum(signed) > 0, "signed rational weights")
    check(pol_check_spectrum(signed + [(-1, 6)]) < 0, "five nodes")
    for atoms in ([(0, 1)], [(1, 0)], [(1, 2), (1, 3)]):
        check(pol_check_spectrum(atoms) == 0, "degenerate spectrum")
    check(pol_check_spectrum([(1, 5)]) == -25, "merge equal nodes")
    for a in (0, 1):
        seq = [(k + a) * 3 * 2**k for k in range(4)]
        check(pol_minor(seq, 1) == 3 * a, "smaller determinant depends on a")
        check(pol_minor(seq, 2, 1) == -144, "shifted determinant")
        observed = [(a + k) * (1 + k) for k in range(3)]
        check(pol_minor(observed, 2) == -a*a - 2*a - 4, "Jordan dependence on a")
    # A genuine scalar Jordan observation differs from a trace.
    ordinary = [2 * x**k + y**k for k in range(5)]
    jordan = [(1 + 2 * k) * x**k + y**k for k in range(5)]
    check(pol_minor(ordinary, 3) == 0, "repeated trace rank collapse")
    check(pol_minor(jordan, 3) == F(-625, 1296), "Jordan observation")
    cycle = [4 * x**k * int(k % 4 == 0) for k in range(15)]
    for shift in (0, 1, 3):
        translated = [sum(comb(k, j) * shift**(k - j) * cycle[j]
                          for j in range(k + 1)) for k in range(7)]
        check([pol_minor(translated, i) for i in (2, 3, 4)] == [0, 0, F(-1, 16)],
              "Pascal congruence")
    for a in range(9):
        data = [(k + a) * v for k, v in enumerate(cycle)]
        check(pol_minor(data, 8) == F(1, 2**24), "fourth root orbit")


def pol_chains(n):
    # Count ordered decompositions by inclusion-exclusion on empty factor slots.
    exponents = []
    p = 2
    while p <= n:
        power = 0
        while n % p == 0:
            n //= p
            power += 1
        if power:
            exponents.append(power)
        p += 1
    counts = [int(not exponents)]
    unrestricted = counts.copy()
    for slots in range(1, sum(exponents) + 1):
        choices = 1
        for e in exponents:
            choices *= comb(slots - 1 + e, e)
        unrestricted.append(choices)
        counts.append(sum((-1)**(slots - j) * comb(slots, j) * v
                          for j, v in enumerate(unrestricted)))
    mu = 0 if any(e > 1 for e in exponents) else (-1)**len(exponents)
    return counts, mu


def pol_divisibility():
    limit = 1024
    chains = [None]
    for n in range(1, limit + 1):
        counts, mu = pol_chains(n)
        chains.append(counts)
        check(sum(counts[::2]) - sum(counts[1::2]) == mu, "Mobius signs")
        check(sum(counts) % 2 == mu * mu, "Kalmar parity")
        check(len(counts) <= n.bit_length() and counts[-1] > 0, "chain bound")
        if (n & (n - 1)) == 0:
            check(len(counts) == n.bit_length() and counts[-1] == 1, "extremal chain")
        # At every quotient n, test the coefficients of (I - zT)R(z) = I.
        residual = [F(v, n) for v in counts] + [F(0)]
        for d in range(1, n // 2 + 1):
            if n % d == 0:
                for k, mult in enumerate(chains[d]):
                    residual[k + 1] -= F(d, n) * F(mult, d)
        check(residual[0] == int(n == 1) and not any(residual[1:]), "weighted inverse")
    check(chains[210] == [0, 1, 14, 36, 24] and sum(chains[4]) == 2, "factor counts")
    check(F(sum(chains[2]), 2).denominator % 2 == 0, "no direct reduction")
    check(det([[1, 0], [0, 2]]) % 2 == 0, "diagonal reduction singular")
    check(sum(4 % d == 0 for d in range(1, 5)) % 2 == 1, "full zeta not involutive")
    column = {n: F(1, n) for n in range(2, 4)}
    check(set(column).difference({1, 2}) == {3}, "coordinate span leaks at N=3")

    divisors = [1]
    for m, prime in enumerate((1, 2, 3, 5, 7, 11, 13)):
        if m:
            divisors = [t for d in divisors for t in (d, d * prime)]
        size = 1 << m
        # Each column is a binary integer. Apply the transposed local kernel
        # by XORing the lower half of each coordinate pair into the upper index.
        for j, d in enumerate(divisors):
            incidence = sum(1 << i for i, n in enumerate(divisors) if n % d == 0)
            value = 1 << j
            for target in (incidence, 1 << j):
                for b in range(m):
                    stride = 1 << b
                    zeros = sum(1 << i for i in range(size) if not (i & stride))
                    value ^= (value & zeros) << stride
                check(value == target, "inclusive zeta columns and binary square")
            if m == 1 and j == 0:
                strict = sum(1 << i for i, n in enumerate(divisors) if d < n and n % d == 0)
                upper = sum(1 << i for i, n in enumerate(divisors) if d % n == 0)
                check(strict == 2 and upper == 1 and incidence == 3,
                      "strict, upper, and transposed inclusive columns")
        if m == 3:
            numeric = sorted(divisors)
            check(divisors[3] % divisors[1] == 0 and numeric[3] % numeric[1] != 0,
                  "subset order matters")
        if m <= 4:
            check(sum(chains[divisors[-1]]) == (1, 1, 3, 13, 75)[m], "primorial")


def verify_polar():
    pol_confluence()
    pol_divisibility()
    print("P4 PASS  confluence R=1..5, chain coefficients n=1..1024, polar m=0..6")


def main():
    towers, orbits = {}, {}
    for p in (11, 23, 37, 43):
        m, o, reps, units, weights = build_tower(p, orbits)
        towers[p] = m
        eigen = eigensystems(p, m, weights)
        order_witnesses(o, reps)
        minimal_failures(p, o, reps, units, weights)
        localizers(p, m, eigen)
        verify_cycles(p, m, o, reps, units, weights, eigen)
    print("P1 PASS | independent class, orbit and modular symbol tests")
    verify_st()
    verify_graph(towers, orbits)
    verify_polar()
    print("PASS | all four repaired statements, finite witnesses and negative controls")


if __name__ == "__main__":
    main()
