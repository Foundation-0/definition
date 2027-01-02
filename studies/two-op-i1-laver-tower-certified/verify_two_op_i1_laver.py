#!/usr/bin/env python3
"""Independent exact finite checks for the certified two-operation I1 study.

No input data or original verifier needed. Run with --json FILE to save results.
The proofs for arbitrary sets, elementary embeddings and the relative model are
in the companion report. A finite incidence matrix cannot certify Aczel AFA.
"""

import argparse
import ast
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
import json
from math import gcd
from operator import itemgetter
from pathlib import Path


def require(condition, context):
    if not condition:
        raise ValueError(context)


def hygiene():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        bad = (isinstance(node, (ast.Assert, ast.Div))
               or isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
               or isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
               and node.func.id in {"float", "complex"})
        require(not bad, ("unsafe numeric or assertion syntax", getattr(node, "lineno", 0)))


# A relation is a tuple of row masks. Each operation uses its entire ambient square.
def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits -= bit


def matrix(n, holds):
    return tuple(sum(1 << y for y in range(n) if holds(x, y)) for x in range(n))


def top(n):
    return ((1 << n) - 1,) * n


def unit(n, x, y):
    return (0,) * x + (1 << y,) + (0,) * (n - x - 1)


def diagonal(n, domain):
    return tuple((1 << x) if x in domain else 0 for x in range(n))


def identity(n):
    return diagonal(n, range(n))


def meet(a, b):
    return tuple(x & y for x, y in zip(a, b, strict=True))


def nor(a, b):
    full = (1 << len(a)) - 1
    return tuple(full ^ (x | y) for x, y in zip(a, b, strict=True))


def neg(a):
    return nor(a, a)


def compose(a, b):
    require(len(a) == len(b), "composition arity")
    out = []
    for row in a:
        union = 0
        for y in indices(row):
            union |= b[y]
        out.append(union)
    return tuple(out)


def transpose(a):
    out = [0] * len(a)
    for i, row in enumerate(a):
        for j in indices(row):
            out[j] |= 1 << i
    return tuple(out)


def equal_rows_columns(f, e):
    return nor(compose(neg(f), e), compose(f, neg(e)))


def weight(r):
    return sum(map(int.bit_count, r))


def pack(r):
    return sum(x << (len(r) * i) for i, x in enumerate(r))


def pull(r, f):
    return matrix(len(f), lambda i, j: (r[f[i]] >> f[j]) & 1)


def powerset(items):
    return tuple(frozenset(x for i, x in enumerate(items) if (mask >> i) & 1)
                 for mask in range(1 << len(items)))


def hf(*items):
    return frozenset(items)


def pair(x, y):
    return hf(hf(x), hf(x, y))


ZERO = hf()
ONE = hf(ZERO)
TWO = hf(ZERO, ONE)
D2 = (ZERO, ONE)
D3 = D2 + (TWO,)
D5 = D3 + (pair(ZERO, ZERO), pair(ZERO, ONE))
D7 = D5 + (pair(ONE, ZERO), pair(ONE, ONE))


def membership(d):
    a = powerset(d)
    return matrix(len(a), lambda i, j: a[i] in a[j])


def c01_t01():
    e = membership(D2)
    et = transpose(e)
    u, eye = top(4), identity(4)
    for d in (D2, D3, D5, D7):
        m = membership(d)
        require(equal_rows_columns(transpose(m), m) == identity(len(m)), "C01 extensionality")
    solutions, weak, strong = [], [], []
    for f in product(range(16), repeat=4):
        q = equal_rows_columns(f, e)
        require(q == matrix(4, lambda x, y: f[x] == et[y]), "C01 equivalence")
        if compose(q, u) == compose(u, q) == u and compose(q, q) == q:
            solutions.append((q, f))
        if (compose(f, u) == compose(u, f) == u and compose(f, f) == f
                and compose(e, f) == compose(f, e) == e):
            weak.append(pack(f))
            require(meet(f, eye) == eye, "T01 preorder")
            if compose(neg(e), f) == neg(e):
                strong.append(pack(f))
    require(solutions == [(eye, et)], "C01 uniqueness")
    require(len(weak) == 14 and min(set(weak) - {pack(eye)}) == 33829
            and strong == [33825], "T01 mandatory complement equation")
    idem = [s for s in product(range(4), repeat=4) if all(s[x] == x for x in s)]
    require(len(idem) == 41 and sum(len(set(s)) == 4 for s in idem) == 1, "C01 functions")
    selected = []
    for mask in range(16):
        r = diagonal(4, set(indices(mask)))
        if compose(compose(u, r), u) == u and compose(compose(r, u), r) == r:
            selected.append(mask)
    require(selected == [1, 2, 4, 8], "C01 diagonal units")
    return (dict(F_cases=16**4, solutions=len(solutions), idempotents=len(idem),
                 surviving_diagonal_masks=selected),
            dict(weakened_system_masks=sorted(weak), with_complement=strong))


def atoms(gens):
    """Split cells by every product of two current atoms simultaneously."""
    n = len(gens[0])
    cells = list(product(range(n), repeat=2))
    color = {(i, j): tuple((r[i] >> j) & 1 for r in gens) for i, j in cells}
    while True:
        palette, refined = {}, {}
        for i, j in cells:
            products = frozenset((color[i, k], color[k, j]) for k in range(n))
            sig = color[i, j], products
            refined[i, j] = palette.setdefault(sig, len(palette))
        if len(palette) == len(set(color.values())):
            break
        color = refined
    return [matrix(n, lambda i, j: refined[i, j] == c) for c in range(len(palette))]


def c02_t02():
    counts = []
    for d in (D2, D3):
        a, e = powerset(d), membership(d)
        n = len(a)
        inside = {a.index(x) for x in d}
        choices = [set(), inside, set(range(n)) if d == D2 else inside | {2}]
        for support in choices:
            gens = [e] + [unit(n, i, i) for i in sorted(support)]
            blocks = atoms(gens)
            counts.append(len(blocks))
            fused = set(range(n)) - inside - support

            def invariant(r):
                return len({r[x] for x in fused}) <= 1

            require(all(map(invariant, gens + blocks)), "C02 fused inputs")
            for r, s in product(blocks, repeat=2):
                require(invariant(nor(r, s)) and invariant(compose(r, s)), "C02 closure")
            if len(fused) >= 2:
                require(not invariant(identity(n)) and not invariant(transpose(e)), "T02")
                for x in fused:
                    require(not invariant(unit(n, x, x)), "C02 omitted parameter")
            if d == D3 and 2 in support:
                require(fused == {4, 5, 6, 7}, "T02 mask convention")
        counts.append(len(atoms([e, transpose(e)])))
    require(counts == [12, 12, 16, 16, 32, 32, 40, 64], "C02 atom counts")
    require(len(atoms([membership((ZERO,))])) == 4, "earlier V1 observation")
    return (dict(D2=counts[:4], D3=counts[4:]),
            dict(D3_plus_mask2_atoms=counts[6], fused=[4, 5, 6, 7]))


def projections(d):
    a, e = powerset(d), membership(d)
    n, et = len(a), transpose(e)
    u, eye = top(n), equal_rows_columns(et, e)
    single = meet(e, neg(compose(neg(eye), e)))
    require(single == matrix(n, lambda i, j: a[j] == hf(a[i])), "C03 singleton")
    d0 = meet(eye, neg(compose(et, u)))

    def next_tag(delta):
        return meet(eye, compose(u, compose(delta, single)))

    def unordered(delta):
        col = compose(u, delta)
        has = compose(meet(et, col), u)
        bad = compose(meet(et, neg(col)), neg(eye))
        return meet(meet(has, et), neg(bad))

    maps = []
    for c, delta in ((ZERO, d0), (ONE, next_tag(d0))):
        require(delta == unit(n, a.index(c), a.index(c)), "C03 tag")
        k = compose(unordered(next_tag(delta)), unordered(delta))
        require(k == matrix(n, lambda z, x: a[z] == pair(c, a[x])), "C03 pair")
        if d == D5 and c == ZERO:
            require(k == tuple(1 if i == 2 else 2 if i == 6 else 0 for i in range(n)),
                    "C03 old K0")
        p = equal_rows_columns(compose(et, k), e)
        expected = tuple(1 << a.index(hf(*(x for x in d if pair(c, x) in z))) for z in a)
        require(p == expected, "C03 projection")
        maps.append(p)
    p, q = maps
    # Test the diagonal predicate for x in y, then decode both coordinates.
    test = meet(eye, compose(compose(p, e), transpose(q)))
    decoded = compose(compose(transpose(p), test), q)
    available = compose(transpose(p), q)
    require(decoded == meet(available, e), "C03 atomic translation")
    exists = compose(compose(transpose(p), test), p)
    require(exists == diagonal(n, {x for x in range(n) if decoded[x]}), "C03 existential")
    if d == D7:
        for x, y in product(powerset(D2), repeat=2):
            z = hf(*(pair(ZERO, t) for t in x), *(pair(ONE, t) for t in y))
            require((p[a.index(z)], q[a.index(z)]) == (1 << a.index(x), 1 << a.index(y)),
                    "C03 joint onto on the two-element truncation")
        require(weight(available) == 16, "C03 available pairs")
    return dict(size=n, pairs_per_projection=n*n, joint_outputs=weight(available))


def pointed_graphs():
    """All predecessor tables on 1..4 labels. Compare collapse with isomorphism."""
    by_value, by_shape, counts = {}, {}, []
    for n in range(1, 5):
        valid = 0
        for pred in product(range(1 << n), repeat=n):
            if len(set(pred)) != n:
                continue
            values = {}
            while len(values) < n:
                ready = [i for i in range(n) if i not in values
                         and all(j in values for j in indices(pred[i]))]
                if not ready:
                    break
                for i in ready:
                    values[i] = hf(*(values[j] for j in indices(pred[i])))
            if len(values) < n:
                continue

            def shape(root):
                seen = {root}
                while True:
                    larger = seen | {j for i in seen for j in indices(pred[i])}
                    if larger == seen:
                        break
                    seen = larger
                # Canonical adjacency matrix with distinguished root first.
                return min(pull(pred, (root,) + order) for order in permutations(seen - {root}))

            for r in range(n):
                code = shape(r)
                if len(code) != n:
                    continue
                valid += 1
                value = values[r]
                require(by_value.setdefault(value, code) == code, "C03 isomorphic codes")
                children = frozenset(shape(j) for j in indices(pred[r]))
                require(by_shape.setdefault(code, (value, children)) == (value, children),
                        "C03 invariant children")
        counts.append(valid)
    for a, b in product(by_value, repeat=2):
        require((a in b) == (by_value[a] in by_shape[by_value[b]][1]), "C03 graph membership")
    require(len(by_value) == len(by_shape) == 12 and counts == [1, 2, 12, 192],
            "C03 graph coverage")
    return dict(valid_rooted=counts, distinct_collapses=len(by_value))


def c03():
    data = [projections(d) for d in (D5, D7)]
    guard = diagonal(8, {0, 1, 3})
    r, s = unit(8, 0, 7), unit(8, 7, 0)
    require(compose(r, s) == unit(8, 0, 0) and not any(compose(compose(r, guard), s)),
            "C03 guard changes a product")
    # A row-only swap contradicts the bounded-composition shortcut.
    swap = (0, 1, 3, 2)

    def j(a):
        return tuple(a[i] for i in swap)

    def bounded(a, b):
        return compose(compose(a, diagonal(4, {0, 1})), b)

    e = membership(D2)
    require(j(e) == e and j(identity(4)) != identity(4) and j(transpose(e)) != transpose(e),
            "C03 bounded witness")
    for a, b in product([unit(4, i, k) for i in range(4) for k in range(4)], repeat=2):
        require(j(bounded(a, b)) == bounded(j(a), j(b)) and j(nor(a, b)) == nor(j(a), j(b)),
                "C03 bounded atom pairs")
    return dict(projections=data, graphs=pointed_graphs(),
                guarded_vs_full=[0, 1], bounded_row_swap=swap)


def t03_t04():
    e = membership((ZERO, hf(ONE)))
    swap = (0, 3, 2, 1)
    eq = equal_rows_columns(transpose(e), e)
    require(weight(eq) == 8 and pull(e, swap) == e
            and pull(unit(4, 1, 1), swap) == unit(4, 3, 3), "T03")

    def pad(a):
        return a + (0, 0)

    def inflate(a):
        return pull(a, (0, 0, 1, 1))

    for a, b in product(product(range(4), repeat=2), repeat=2):
        for op in (nor, compose):
            require(inflate(op(a, b)) == op(inflate(a), inflate(b)), "T04 inflation")
        require(pad(compose(a, b)) == compose(pad(a), pad(b)), "T04 padding")
        require(pad(nor(a, b)) == meet(pad(top(2)), nor(pad(a), pad(b))), "T04 relative NOR")
    require(weight(inflate(identity(2))) == 8 and pad(top(2)) != top(4)
            and weight(pad(identity(2))) == 2, "T04 ambient distinction")
    return dict(column_equality_size=weight(eq), swap=swap), dict(pairs=256, identity_sizes=[2, 8])


def c04_t06():
    records = []
    for m, n, count in ((1, 2, 1), (2, 1, 0), (2, 2, 2), (2, 3, 6), (3, 2, 0)):
        # At (i,k), list exactly which pairs of source matrix units compose.
        paths = [{(a*m + b, b*m + c) for b in range(m)} for a, c in product(range(m), repeat=2)]
        found = set()
        for labels in product(range(m*m), repeat=n*n):
            for i, k in product(range(n), repeat=2):
                actual = {(labels[i*n+j], labels[j*n+k]) for j in range(n)}
                if actual != paths[labels[i*n+k]]:
                    break
            else:
                found.add(labels)
        expected = {tuple(x*m+y for x in f for y in f)
                    for f in product(range(m), repeat=n) if len(set(f)) == m}
        require(found == expected and len(found) == count, ("C04", m, n))
        if (m, n) == (2, 3):
            require(all(sum(t in (0, 3) for t in a) == 5 for a in found), "C04 kernel")
        records.append(dict(m=m, n=n, labelings=(m*m)**(n*n), homs=len(found)))
    failures = 0
    for f in product(range(3), repeat=3):
        if len(set(f)) == 3:
            continue
        missing = min(set(range(3)) - set(f))
        d, u = unit(3, missing, missing), top(3)
        left = pull(compose(compose(u, d), u), f)
        right = compose(compose(u, pull(d, f)), u)
        require(weight(left) == 9 and weight(right) == 0, "T06 missing witness")
        failures += 1
    require(failures == 21, "T06 count")
    return records, dict(nonsurjections=failures, sizes=[9, 0])


def laver(n):
    """Rows indexed from zero. Generate one strictly ascending period at a time."""
    size = 1 << n
    t = [None] * size
    t[-1] = tuple(range(size))
    for x in reversed(range(size-1)):
        cycle = [x+1]
        while cycle[-1] != size-1:
            nxt = t[cycle[-1]][x+1]
            require(nxt > cycle[-1], "C05 row must increase up to the maximum")
            cycle.append(nxt)
        require(size % len(cycle) == 0, "C05 cyclic period")
        t[x] = tuple(cycle) * (size // len(cycle))
    return t


def check_tower(n, tables):
    t = tables[n]
    size = len(t)
    domain = range(size)
    f = t[0]
    image = sorted(set(f))
    p = len(image)
    k = p.bit_length() - 1
    require(1 << k == p < size and all(f[x] == image[x % p] for x in domain), "C05 period")
    for x in domain:
        require(t[x][0] == (x+1) % size, "C05 cyclic successor")
        for y in domain:
            half = size // 2
            require(t[x][y] % half == tables[n-1][x % half][y % half], "C05 quotient")
    for i, j in product(range(p), repeat=2):
        require(t[image[i]][image[j]] == image[tables[k][i][j]], "C05 image isomorphism")
    # Tuple equality tests every z, with no checksum or sampling.
    select = [itemgetter(*row) for row in t]
    for x in domain:
        for y in domain:
            require(select[y](t[x]) == select[x](t[t[x][y]]), ("C05 LD", n, x, y))

    graph = tuple(1 << y for y in f)
    rev = transpose(graph)
    diag = compose(rev, graph)
    kernel = compose(graph, rev)
    require(diag == diagonal(size, image), "C05 image diagonal")
    require(kernel == matrix(size, lambda x, y: (x-y) % p == 0), "C05 kernel")
    require(compose(compose(graph, diag), rev) == kernel, "C05 identity image")
    # Nonempty atom images are exactly rectangles F_i x F_j. Disjoint cover
    # certifies ambient NOR. Test their entire multiplication table via masks.
    blocks = [rev[y] for y in image]
    require(all(blocks) and sum(blocks) == (1 << size)-1, "C05 cover")
    for i, b in enumerate(blocks):
        require(b == sum(1 << x for x in domain if x % p == i), "C05 fibers")
    for i, j, h, l in product(range(p), repeat=4):
        actual = (blocks[i], blocks[l]) if blocks[j] & blocks[h] else None
        expected = (blocks[i], blocks[l]) if j == h else None
        require(actual == expected, "C05 rectangle product")
    for b in domain:
        # Compare whole rows of Phi(L_{1*b} restricted to im) and L_b ; kernel.
        for x in domain:
            require(rev[t[f[b]][f[x]]] == kernel[t[b][x]], ("C05 lift", n, b, x))

    defect = meet(identity(size), neg(diag))
    rank = weight(defect)
    require(rank == size-p, "C06 defect diagonal")
    # For every possible middle pair in the full algebra this intersection
    # is precisely the condition for a product of pulled-back atoms.
    for j, h in product(domain, repeat=2):
        require(bool(rev[j] & rev[h]) == bool((diag[j] >> h) & 1), "C06 twisted product")

    def phi(a):
        return compose(compose(graph, a), rev)

    v, w = image[0], next(x for x in domain if not rev[x])
    r, s = unit(size, v, w), unit(size, w, v)
    strict = weight(phi(compose(r, s)))
    prod = compose(phi(r), phi(s))
    require(not any(prod) and strict == (size//p)**2 > 0
            and prod == phi(compose(compose(r, diag), s)), "T07 strict failure")
    return (dict(n=n, size=size, period=p, k=k, image_one_based=[x+1 for x in image],
                 LD_triples=size**3, lifts=size, lift_rows=size**2, atom_products=p**4,
                 kernel_size=weight(kernel), image_diagonal_size=weight(diag)),
            dict(rank=rank, fraction=str(Fraction(p, size))),
            dict(v_index=v, outside_index=w, product=weight(prod), pulled_product=strict))


def c05_c06_t07():
    tables = [laver(n) for n in range(10)]
    tower, defects, strict = zip(*(check_tower(n, tables) for n in range(1, 10)), strict=True)
    require([row["period"] for row in tower] == [1, 2, 4, 4, 8, 8, 8, 8, 16], "C05 periods")
    totals = {key: sum(r[key] for r in tower) for key in ("LD_triples", "lifts", "lift_rows")}
    require(list(totals.values()) == [153391688, 1022, 349524], "C05 totals")
    require(sum(r["LD_triples"] for r in tower[:5]) == 37448, "C05 old range")
    require([r["rank"] for r in defects] == [1, 2, 4, 12, 24, 56, 120, 248, 496], "C06 ranks")
    fractions = [Fraction(r["fraction"]) for r in defects]
    require(fractions == sorted(fractions, reverse=True), "C06 monotonicity through A9")
    return dict(levels=tower, totals=totals), defects, strict


def c07_t08(tower):
    levels = tower["levels"]
    ratios = [Fraction(r["kernel_size"], r["image_diagonal_size"]) for r in levels[1:4]]
    triples = sum(r["LD_triples"] for r in levels[:4])
    require(ratios == [4, 4, 16] and triples == 4680, "C07 corrected ratios")
    e = membership(D2)
    t, i = transpose(e), identity(4)
    a, b = nor(nor(e, t), i), nor(e, nor(t, i))
    diff = sum((x ^ y).bit_count() for x, y in zip(a, b, strict=True))
    require(diff == 8 and nor(e, t) == nor(t, e) and compose(e, t) != compose(t, e)
            and compose(compose(e, t), e) == compose(e, compose(t, e)), "T08 operations")
    require(levels[1]["kernel_size"] - levels[1]["image_diagonal_size"] == 6, "T08 split")

    def snf(x, y):
        a, b, c, d = (sum(x[i][k]*y[k][j] for k in range(2))
                      for i, j in product(range(2), repeat=2))
        g = gcd(a, b, c, d)
        return g, abs(a*d-b*c)//g

    x, y = ((5, 0), (0, 1)), ((0, 1), (5, 0))
    ab, ba = snf(x, y), snf(y, x)
    require((ab, ba) == ((5, 5), (1, 25)), "C07 integer invariant factors")
    return (dict(ratios=list(map(str, ratios)), triples=triples, SNF_integer=[ab, ba]),
            dict(NOR_difference=diff, kernel_minus_image=6,
                 factors_divisible_by_5=[sum(v % 5 == 0 for v in z) for z in (ab, ba)]))


def automorphisms(e):
    return [s for s in permutations(range(len(e))) if pull(e, s) == e]


def bisimulation_classes(e):
    # Member edges run from each column to its predecessors. Multiplicities
    # disappear under decoration by sets.
    members = transpose(e)
    colors = [0]*len(e)
    while True:
        ids, refined = {}, []
        for row in members:
            key = frozenset(colors[i] for i in indices(row))
            refined.append(ids.setdefault(key, len(ids)))
        if refined == colors:
            return [[i for i, v in enumerate(colors) if v == c] for c in range(len(ids))]
        colors = refined


def c08_t05():
    rigid = [len(automorphisms(membership(d))) for d in (D2, D3)]
    require(rigid == [1, 1], "C08 well-founded examples")
    # A finite portion of the membership-permutation interpretation in the report.
    # Ground labels 0 and 2 have singleton extensions under epsilon, x in pi(y).
    exchange = {ZERO: ONE, ONE: ZERO, TWO: hf(TWO), hf(TWO): TWO}

    def pi(x):
        return exchange.get(x, x)

    def epair(x, y):
        return pi(hf(pi(hf(x)), pi(hf(x, y))))

    b0 = (ZERO, TWO)
    require(all(pi(x) == hf(x) for x in b0), "C08 distinct self-singletons")
    require(epair(ZERO, TWO) not in b0, "C08 base is not pair-closed")
    stages = [b0]
    sigma = {ZERO: TWO, TWO: ZERO}
    for _ in range(2):
        b = tuple(map(pi, powerset(stages[-1])))
        lifted = {x: pi(hf(*(sigma[y] for y in pi(x)))) for x in b}
        require(all(lifted[x] == sigma[x] for x in sigma), "C08 extension")
        require(all(lifted[lifted[x]] == x and pi(x) <= set(b) for x in b), "C08 transitive")
        require(all((x in pi(y)) == (lifted[x] in pi(lifted[y])) for x in b for y in b),
                "C08 membership")
        stages.append(b)
        sigma = lifted
    require(all(epair(x, y) in stages[2] for x in b0 for y in b0), "C08 pair growth")
    b1 = stages[1]
    e = matrix(4, lambda i, j: b1[i] in pi(b1[j]))
    et, eye = transpose(e), identity(4)
    swap = tuple(b1.index(sigma[x]) for x in b1)
    group = automorphisms(e)
    require(e == (0, 10, 12, 0) and equal_rows_columns(et, e) == eye, "C08 matrix")
    require(group == [(0, 1, 2, 3), (0, 2, 1, 3)] and swap == group[1], "C08 swap")
    require(all(pull(r, swap) == r for r in (e, et, eye))
            and pull(unit(4, 1, 1), swap) == unit(4, 2, 2), "C08 generators")
    units = [unit(4, i, j) for i, j in product(range(4), repeat=2)]
    for r, s in product(units, repeat=2):
        for op in (nor, compose):
            require(pull(op(r, s), swap) == op(pull(r, swap), pull(s, swap)), "C08 atom pairs")
    classes = bisimulation_classes(e)
    require(classes == [[0], [1, 2, 3]], "T05 Aczel collapse")
    require(bisimulation_classes(membership(D2)) == [[0], [1], [2], [3]], "T05 control")
    return (dict(well_founded_group_orders=rigid, permutation_model_group=group,
                 finite_stages=list(map(len, stages)), atom_pairs=len(units)**2),
            dict(Aczel_bisimulation_classes=classes, distinct_Quine_sets_under_Aczel=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    hygiene()
    data = {}
    data["C01"], data["T01"] = c01_t01()
    data["C02"], data["T02"] = c02_t02()
    data["C03"] = c03()
    data["T03"], data["T04"] = t03_t04()
    data["C04"], data["T06"] = c04_t06()
    data["C05"], data["C06"], data["T07"] = c05_c06_t07()
    data["C07"], data["T08"] = c07_t08(data["C05"])
    data["C08"], data["T05"] = c08_t05()
    require(set(data) == {f"{p}{i:02d}" for p in "CT" for i in range(1, 9)}, "coverage")
    payload = {"study": "two-op-i1-laver-tower", "scope": "Certified finite checks only",
               "status": "PASS", "results": data}
    digest = sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    payload["payload_sha256"] = digest
    if args.json is not None:
        args.json.write_bytes((json.dumps(payload, sort_keys=True, indent=2) + "\n").encode())
    print("two-op-i1-laver | certified finite checks C01-C08 T01-T08 PASS")
    print("T01 complement survivors", len(data["T01"]["with_complement"]))
    print("T05 original Aczel claim REFUTED | classes", data["T05"]["Aczel_bisimulation_classes"])
    print("C05 through A9", json.dumps(data["C05"]["totals"], sort_keys=True))
    print("C07 ratios", ", ".join(data["C07"]["ratios"]))
    print("Canonical SHA-256", digest)


if __name__ == "__main__":
    main()
