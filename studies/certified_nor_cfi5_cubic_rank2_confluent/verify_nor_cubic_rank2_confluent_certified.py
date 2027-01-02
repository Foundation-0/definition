#!/usr/bin/env python3
"""Standalone certificates for the four-pillar exact rational study. No external inputs."""
import itertools as it
import math
import hashlib
import functools
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import gcd, isqrt, comb, factorial, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Pillar 1. Relations on a finite nonempty set, with ordered named points.

def g_matrix(xs, edge):
    return tuple(tuple(int(edge(x, y)) for y in xs) for x in xs)


def g_closure(graph, roots=(), full=True, identity=False):
    n = len(graph)
    names = [0] * n
    for k, v in enumerate(roots, 1):
        names[v] |= 1 << k
    extra = int(identity) << (1 + len(roots))
    flags = [a | ((extra | names[i]) if i == j else 0)
             for i, row in enumerate(graph) for j, a in enumerate(row)]
    keys = sorted(set(flags))
    c = [keys.index(x) for x in flags]
    m = len(keys)
    while True:
        # Each fiber of the old coloring is refined separately.
        fibers = [[] for _ in range(m)]
        for t, label in enumerate(c):
            fibers[label].append(t)
        left = [[m * x for x in c[i:i+n]] for i in range(0, n*n, n)]
        right = [c[j::n] for j in range(n)]

        def profile(t):
            i, j = divmod(t, n)
            return frozenset(map(int.__add__, left[i], right[j]))

        pos = 0
        for fiber in fibers:
            if len(fiber) == 1:
                c[fiber[0]] = pos
                pos += 1
                continue
            bins = defaultdict(list)
            for t in fiber:
                bins[profile(t)].append(t)
            order = sorted(bins, key=sorted) if full and len(bins) > 1 else bins
            for key in order:
                for t in bins[key]:
                    c[t] = pos
                pos += 1
        if m == pos:
            break
        m = pos
        if m == n*n and not full:
            return m
    if not full:
        return m
    # NO size, multiplicity, or representative-dependent diagonal bit.
    table = tuple((flags[f[0]], tuple(divmod(x, m) for x in sorted(profile(f[0]))))
                  for f in fibers)
    return table, tuple(c)


def g_literal_test():
    # Close the actual set of relations under the two truth operations.
    for n in (1, 2, 3):
        U = frozenset(product(range(n), repeat=2))
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            graph = g_matrix(range(n), lambda i, j: i != j and
                             (mask >> edges.index(tuple(sorted((i, j)))) & 1))
            for roots in ((), (0,)):
                start = [frozenset((x, y) for x, y in U if graph[x][y])]
                start.extend(frozenset(((v, v),)) for v in roots)
                relations = list(dict.fromkeys(start))
                seen = set(relations)

                def insert(z):
                    if z not in seen:
                        seen.add(z)
                        relations.append(z)

                for h, a in enumerate(relations):
                    for b in relations[:h+1]:
                        insert(U - (a | b))
                        for r, s in ((a, b), (b, a)):
                            insert(frozenset((x, y) for x, z in r for w, y in s if w == z))
                table, labels = g_closure(graph, roots)
                check(len(seen) == 1 << len(table), "Boolean algebra cardinality")
                for col in range(len(table)):
                    check(frozenset(divmod(t, n) for t, x in enumerate(labels)
                                    if col == x) in seen, "missing literal atom")
                for r in seen:
                    check(frozenset((y, x) for x, y in r) in seen, "missing converse")


def g_cfi(d, twist):
    # Tuples are indexed by the base vertices. Pad each diagonal with zero.
    rows = [[bits for bits in product((0, 1), repeat=d) if not bits[i] and sum(bits) % 2 == 0]
            for i in range(d)]
    xs = [(i, b) for i, states in enumerate(rows) for b in states]

    def edge(x, y):
        i, a = x
        j, b = y
        return i != j and (a[j] ^ b[i]) == (twist if i + j == 1 else 0)

    return g_matrix(xs, edge), rows


def g_game(rows):
    d = len(rows)
    # Every legal assignment of flips on <= d-2 occupied gadgets extends
    # separately to each candidate new gadget.
    for h in range(d-1):
        for subset in combinations(range(d), h):
            for offsets in product(*(rows[i] for i in subset)):
                fixed = dict(zip(subset, offsets))
                if any(fixed[i][j] ^ fixed[j][i] != int(i+j == 1)
                       for i, j in combinations(subset, 2)):
                    continue
                for j in range(d):
                    if j not in fixed:
                        check(any(all(b[i] ^ fixed[i][j] == int(i+j == 1)
                                      for i in subset) for b in rows[j]), "pebble extension")


def g_shuffle(graph, roots, counter):
    # Deterministic integer shuffles from a reproducible stream of bytes.
    order = list(range(len(graph)))
    for i in range(len(order)-1, 0, -1):
        raw = hashlib.sha256(f"graph:{counter}:{i}".encode()).digest()
        j = int.from_bytes(raw, "big") % (i + 1)
        order[i], order[j] = order[j], order[i]
    return g_matrix(order, lambda i, j: graph[i][j]), tuple(order.index(i) for i in roots), order


def g_five_term(table):
    # Evaluate a term using only unions of colors and composition supports.
    def times(x, y):
        return {i for i, (_, support) in enumerate(table)
                if any(a in x and b in y for a, b in support)}

    edge, p, q = [{i for i, (b, _) in enumerate(table) if b & flag} for flag in (1, 2, 4)]
    top = set(range(len(table)))
    sources = times(times(edge, p), top) & times(times(edge, q), top)
    targets = times(top, times(p, edge)) & times(top, times(q, edge))
    r = edge & sources & targets
    adj = bool(times(times(p, edge), q))
    if adj:
        opposite = top - times(edge, edge)
        b = times(opposite, edge)
        r37 = (b & times(times(b, p), top) & times(times(b, q), top)
               & times(top, times(p, b)) & times(top, times(q, b)))
        check(r37 == {37} and r == {215}, "structural atom identification")
        check(bool(r37 & times(r37, r37)) != bool(r & times(r, r)), "triangle parity")
    return bool(adj and r & times(r, r))


def g_cfi_check():
    rook = g_matrix(range(16), lambda i, j: i != j and (i//4 == j//4 or i%4 == j%4))
    steps = {(a % 4, b % 4) for a, b in product((-1, 0, 1), repeat=2)
             if (a or b) and a*b >= 0}
    shri = g_matrix(list(product(range(4), repeat=2)),
                    lambda u, v: tuple((i-j) % 4 for i, j in zip(u, v)) in steps)
    tables = []
    for t, grid in enumerate((rook, shri)):
        graph, rows = g_cfi(4, t)
        g_game(rows)
        if not t:
            damaged = tuple(tuple(a | (2 if {i, j} == {0, 1} else 0)
                                  for j, a in enumerate(row)) for i, row in enumerate(graph))
            check(g_closure(damaged, (), False) == 31, "defective diagonal marker")
        for x in (graph, grid):
            check(g_iso(x, grid), "16-vertex identification")
            check(g_closure(x, (), False) == 3, "16 bare")
            check({g_closure(x, (i,), False) for i in range(16)} == {(15, 31)[t]}, "16 roots")
            tables.append(g_closure(x)[0])
        check({g_closure(grid, (0, i), False) for i in range(1, 16)}
              == ({50, 55}, {76, 136})[t], "16 pairs")
    check(len(set(tables)) == 1, "16 bare products")

    pair_tables = []
    low = set()
    for twist in range(2):
        graph, rows = g_cfi(5, twist)
        if twist:
            g_game(rows)
        low.add(tuple(g_closure(graph, roots)[0] for roots in ((), (0,))))
        pairs = {j: g_closure(graph, (0, j)) for j in range(1, 40)}
        tabs = {j: tab for j, (tab, labels) in pairs.items()}
        check(Counter(map(len, tabs.values())) == {43: 1, 132: 6, 232: 32}, "40 pair counts")
        for j, table in tabs.items():
            check(g_five_term(table) == (not twist and bool(graph[0][j])), "clique term")
        yes = {table for j, table in tabs.items() if graph[0][j]}
        check(len(yes) == 1, "adjacent orbit")
        pair_tables.append(yes.pop())
        c = pairs[graph[0].index(1)][1]
        aux = Counter(c), set(c[::41])
        if not twist:
            prior = aux
        if twist:
            check(aux == prior, "auxiliary fields must tie")
            check(pair_tables[0] not in tabs.values(), "false cross-match")
            # Forgetting the edge label makes the abstract products isomorphic.
            # Toggle the three base edges between the unmarked gadgets.
            switched = g_matrix(range(40), lambda i, j: graph[i][j] ^
                                int(min(i, j) >= 16 and i//8 != j//8))
            tab0, c0 = g_closure(switched, (0, graph[0].index(1)))
            matching = dict(zip(c0, c))
            check(tab0 == pair_tables[0] and len(set(matching.values())) == 232 and
                  all(matching[a] == b for a, b in zip(c0, c)), "abstract atom matching")
            check(any(tab0[i][0] != pair_tables[1][j][0] for i, j in matching.items()),
                  "the matching must move the edge label")
            for i, j in matching.items():
                bits, support = tab0[i]
                bits1, support1 = pair_tables[1][j]
                check((bits & ~1) == (bits1 & ~1) and
                      {(matching[a], matching[b]) for a, b in support} == set(support1),
                      "unlabelled structure constants")
            for seed in range(32):
                j = 1 + seed % 7 if seed < 7 else 8 + (13*seed) % 32
                new, marked, order = g_shuffle(graph, (0, j), seed)
                tab, ids = g_closure(new, marked)
                old = pairs[j][1]
                check(tab == tabs[j] and ids == tuple(old[40*a+b] for a in order for b in order),
                      "relabeling")
    check(len(low) == 1 and tuple(map(len, low.pop())) == (5, 43), "40 low table")
    first, second = pair_tables
    diffs = [i for i, (x, y) in enumerate(zip(first, second)) if x != y]
    check(len(diffs) == 32 and diffs[0] == 37, "zero-based product difference")
    check((37, 37) not in first[37][1] and (37, 37) in second[37][1],
          "count-free distinguishing product")
    print("P1 CFI 16/40   3->15,31 / 5->43->232   32 different rows from 37   32 shuffles OK")


def g_iso(x, y, all_maps=False):
    # Backtrack over cells of equal adjacency to all previous choices.
    n = len(x)
    answers = []
    f = [-1] * n

    def visit(cells):
        if not cells:
            answers.append(tuple(f))
            return not all_maps
        a, b = min(cells, key=lambda cell: len(cell[0]))
        u = a[0]
        for v in b:
            f[u] = v
            pending = []
            for r, s in cells:
                for bit in (0, 1):
                    r1 = [i for i in r if i != u and x[i][u] == bit]
                    s1 = [i for i in s if i != v and y[i][v] == bit]
                    if len(r1) != len(s1):
                        break
                    if r1:
                        pending.append((r1, s1))
                else:
                    continue
                break
            else:
                if visit(pending):
                    return True
        return False

    visit([(range(n), range(n))])
    return answers


def g_steiner():
    # Exact cover K13 by triangles. Use two distinct Pasch counts.
    pts = range(13)
    types = {}
    cover = defaultdict(list)
    for tri in combinations(pts, 3):
        es = frozenset(combinations(tri, 2))
        for pair in es:
            cover[pair].append((set(tri), es))

    def search(rest, blocks):
        if not rest:
            number = sum(not (a ^ b ^ c ^ d) for a, b, c, d in combinations(blocks, 4))
            types.setdefault(number, blocks)
            return
        for tri, es in cover[min(rest)]:
            if es <= rest:
                search(rest-es, blocks+[tri])
                if len(types) == 2:
                    return

    search(frozenset(cover), [])
    check(len(types) == 2, "Steiner search")
    return [g_matrix(blocks, set.isdisjoint) for blocks in types.values()]


def g_latin():
    # Latin square with a two by two subsquare, impossible in Z/5Z.
    def fill(square):
        if len(square) == 5:
            return square
        for line in permutations(range(5)):
            if len(square) == 1 and line[:2] != (1, 0):
                continue
            if all(all(a != b for a, b in zip(line, row)) for row in square):
                result = fill(square+[line])
                if result:
                    return result

    rows = fill([tuple(range(5))])
    items = [(i, j, x) for i, row in enumerate(rows) for j, x in enumerate(row)]
    return g_matrix(items, lambda a, b: a != b and any(x == y for x, y in zip(a, b)))


def g_paulus_check():
    pts = list(product(range(5), repeat=2))

    def paley(x, y):
        a, b = (i-j for i, j in zip(x, y))
        return (a*a-2*b*b) % 5 in (1, 4)

    p = g_matrix(pts, paley)
    latin = g_latin()
    seeds = [tuple(r+(0,) for r in latin)+((0,)*26,)] + g_steiner()
    graphs = []
    tags = set()

    def fingerprint(x):
        neighbors = [{j for j, z in enumerate(row) if z} for row in x]
        check(all(len(a) == 12 and i not in a for i, a in enumerate(neighbors))
              and all(x[i][j] == x[j][i] and len(neighbors[i] & neighbors[j]) == 6-x[i][j]
                      for i, j in combinations(range(25), 2)), "Paulus parameters")
        # Distinct sorted lists of vertex counts of incident four-cliques
        # prove nonisomorphism. No converse to this implication is assumed.
        tag = []
        for a in neighbors:
            tag.append(sum(x[v][w] and x[w][z] and x[z][v] for v, w, z in combinations(a, 3)))
        return tuple(sorted(tag))

    def sample(x):
        key = fingerprint(x)
        if key not in tags:
            tags.add(key)
            graphs.append(x)

    sample(p)
    sample(latin)
    for base in seeds:
        for r in range(26):
            alive = [i for i in range(26) if i != r]
            for bit in range(2):
                sample(g_matrix(alive, lambda i, j:
                                 i != j and base[i][j] ^ base[i][r] ^ base[r][j] ^ bit))
    check(len(tags) == 8, "Paulus four-clique tags")
    for x in graphs[1:]:
        y = g_matrix(range(25), lambda i, j: i != j and not x[i][j])
        check(fingerprint(x) == fingerprint(y) and not g_iso(x, y), "self-complementary trap")
        graphs.append(y)
    check(len(graphs) == 15, "Paulus lower bound")
    specs = []
    for index, x in enumerate(graphs):
        check(g_closure(x, (), False) == 3, "Paulus bare")
        counts = tuple(g_closure(x, (v,), False) for v in range(25))
        spec = tuple(sorted(counts))
        if index in range(2, 8):
            mark = (counts.index(625),)
            check(g_closure(x, mark)[0] != g_closure(graphs[index+7], mark)[0],
                  "losing the named edge relation")
        specs.append(spec)
        if max(spec) < 625:
            group = g_iso(x, x, True)
            orbit = {tuple(sorted({a[v] for a in group})) for v in range(25)}
            shape = len(group), sorted(map(len, orbit))
            if index == 0:
                check(shape == (600, [25]) and max(spec) == 33, "Paley")
                check(max(g_closure(x, (0, v), False) for v in range(1, 25)) == 325, "Paley pair")
                check(g_iso(x, g_matrix(range(25), lambda i, j: i != j and not x[i][j])),
                      "Paley self-complementarity")
            else:
                check(shape == (72, [1, 12, 12]) and max(spec) == 122, "Latin symmetries")
                check(index == 1 or g_iso(x, g_matrix(range(25), lambda i, j: i != j and not latin[i][j])),
                      "Latin pair")
                check(any(g_closure(x, (i, j), False) == 625
                          for i in range(25) for j in range(25) if i != j), "Latin pair rigidity")
        if index >= 8:
            check(spec == specs[index-7], "complement pairing")
    check(sorted(Counter(specs).values()) == [1]+7*[2] and
          sorted(map(max, specs)) == [33, 122, 122]+[625]*12, "Paulus spectrum")
    expected = [{33: 25}, {15: 1, 122: 24}, {122: 2, 219: 2, 325: 9, 625: 12},
                {15: 1, 625: 24}, {15: 5, 325: 4, 625: 16}, {117: 1, 325: 12, 625: 12},
                {15: 2, 325: 5, 625: 18}, {15: 7, 625: 18}]
    check(set(specs) == {tuple(sorted(Counter(e).elements())) for e in expected},
          "all single-root distributions")
    print("P1 Paulus   15 SRGs, 8 spectra, 12 reach 625, exceptions 33/122/122")


def g_traps():
    # Equality cannot be smuggled into the two-operation signature.
    def empty(n):
        return ((0,)*n,)*n

    k2 = ((0, 1), (1, 0))
    check(g_closure(empty(2), (), False) == 1 and g_closure(k2, (), False) == 2,
          "complement without definable equality")
    check(g_closure(empty(3), (0, 1))[0] == g_closure(empty(4), (0, 1))[0]
          and g_closure(empty(3), (0, 1), True, True)[0] !=
          g_closure(empty(4), (0, 1), True, True)[0], "unnamed twins")
    row = ((1, 1), (0, 0))
    check(g_closure(row)[1] == (1, 1, 0, 0), "asymmetric input loses converse")
    check(g_closure(k2, (0,))[1][1] != g_closure(k2, (0,))[1][2],
          "asymmetric products of symmetric generators")

    # Two named constants plus equality still lack variable recycling.
    def supports(parts):
        names = [i for i, s in enumerate(parts) for _ in range(s)]
        graph = g_matrix(range(len(names)), lambda i, j: i != j and names[i] == names[j])
        reps = {}
        for i, j in product(range(len(names)), repeat=2):
            reps.setdefault((names[i], names[j], i == j), (i, j))
        return {g_closure(graph, pair, True, True)[0] for pair in reps.values()}

    left, right = (6, 4, 4), (5, 5, 4)
    check(supports(left) == supports(right) and sum(x >= 5 for x in left) == 1
          and sum(x >= 5 for x in right) == 2, "FO5 strictness")
    a, b = [g_closure(g_matrix(range(n), lambda i, j: i != j), (0, 1)) for n in (5, 6)]
    check(a[0] == b[0] and Counter(a[1]) != Counter(b[1]), "size is counting")


def g_verify():
    g_literal_test()
    g_cfi_check()
    g_paulus_check()
    g_traps()


# Independent upper bound for SRG(25,12,5,6).
# Bit i in a row denotes adjacency to vertex i. A mask of masks is a set
# of indices into the appropriate lexicon of constant-weight binary rows.

def g_upper():
    support = [tuple(i for i in range(12) if m >> i & 1) for m in range(4096)]

    def small_graphs():
        seen = set()
        for k in range(5):
            for pairs in combinations(combinations(range(5), 2), k):
                rows = [0]*5
                for i, j in pairs:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
                h = tuple(rows)
                if h in seen:
                    continue
                group = []
                for p in permutations(range(5)):
                    y = [0]*5
                    for i in range(5):
                        y[p[i]] = sum(1 << p[j] for j in support[h[i]])
                    seen.add(tuple(y))
                    if y == rows:
                        group.append(p)
                yield h, group, k

    @functools.cache
    def degree_graphs(degrees):
        if not degrees:
            return [()]
        d, *tail = degrees
        if not 0 <= d < len(degrees):
            return []
        result = []
        for adjacent in combinations([i for i, x in enumerate(tail) if x], d):
            residual = tuple(x - int(i in adjacent) for i, x in enumerate(tail))
            first = sum(2 << i for i in adjacent)
            for graph in degree_graphs(residual):
                result.append((first,) + tuple(2*x + (first >> (i+1) & 1)
                                               for i, x in enumerate(graph)))
        return result

    @functools.cache
    def row_choices(cells, degree):
        # Columns still identical are contiguous. Put ones first in each cell.
        if not cells:
            return [(0, ())] if degree == 0 else []
        n = cells[0]
        result = []
        for d in range(min(n, degree)+1):
            head = tuple(i for i in (d, n-d) if i)
            for x, new in row_choices(cells[1:], degree-d):
                result.append(((x << n) + (1 << d) - 1, head + new))
        return result

    def rectangles(degrees, cells=(6,)):
        if not degrees:
            yield ()
            return
        for m, split in row_choices(cells, degrees[0]):
            for r in rectangles(degrees[1:], split):
                yield (m,) + r

    def psd(matrix):
        # Scaled Schur complements, reading only the upper triangle.
        previous = 1
        for t, a in enumerate(matrix):
            v = a[t]
            if v < 0:
                return False
            if v == 0:
                if any(a[t:]):
                    return False
                continue
            for i in range(t+1, 12):
                row = matrix[i]
                for j in range(i, 12):
                    row[j], residue = divmod(v*row[j] - a[i]*a[j], previous)
                    check(not residue, "nonintegral bordered minor")
            previous = v
        return True

    def gram(local):
        return [[6 if i == j else 5 - (r >> j & 1) - (r & s).bit_count()
                 for j, s in enumerate(local)] for i, r in enumerate(local)]

    buckets = defaultdict(list)
    survivors = 0
    for h, group, k in small_graphs():
        for cross in rectangles([4-x.bit_count() for x in h]):
            columns = tuple(sum((m >> i & 1) << j for j, m in enumerate(cross)) for i in range(6))
            key = sorted(columns)
            if any(sorted(sum(1 << p[j] for j in support[m]) for m in columns) < key
                   for p in group):
                continue
            first = [62] + [1 + 2*u + 64*x for u, x in zip(h, cross)]
            for suffix in degree_graphs(tuple(5-m.bit_count() for m in columns)):
                local = first + [2*b + 64*y for b, y in zip(columns, suffix)]
                if any(sum((r & local[j]).bit_count() for j in support[r]) < 2*k for r in local):
                    continue
                if not psd(gram(local)):
                    continue
                survivors += 1
                invariant = tuple(sorted(tuple(sorted((r & local[j]).bit_count()
                                                      for j in support[r])) for r in local))
                a = tuple(tuple(x >> j & 1 for j in range(12)) for x in local)
                if not any(g_iso(a, b) for b, _ in buckets[invariant]):
                    buckets[invariant].append((a, local))
    locals12 = [local for group in buckets.values() for _, local in group]
    check(survivors == 697 and len(locals12) == 158, "local graph enumeration")

    six = [m for m in range(4096) if m.bit_count() == 6]
    five = [m for m in range(4096) if m.bit_count() == 5]

    def dot_masks(rows):
        table = {}
        for m in six:
            cells = [0]*7
            for i, x in enumerate(rows):
                cells[(m & x).bit_count()] |= 1 << i
            table[m] = cells
        return table

    gram_masks, mixed_masks = dot_masks(six), dot_masks(five)
    clear = [sum(1 << j for j, x in enumerate(five) if not x >> i & 1) for i in range(12)]
    allowed = [sum(1 << j for j, x in enumerate(six) if x >> i & 3 != 2) for i in range(11)]
    universe = (1 << len(six))-1

    @functools.cache
    def canonical(mask):
        if not mask:
            return universe
        b = mask & -mask
        return canonical(mask ^ b) & allowed[b.bit_length()-1]

    def factors(local):
        target = gram(local)
        x = [0]*12

        def visit(remaining, equal):
            if not remaining:
                yield tuple(x)
                return
            eligible = canonical(equal)
            i = min(remaining, key=lambda u: (remaining[u] & eligible).bit_count())
            choices = remaining[i] & eligible
            while choices:
                e = choices & -choices
                choices ^= e
                x[i] = m = six[e.bit_length()-1]
                reduced = {}
                for j, avail in remaining.items():
                    if j == i:
                        continue
                    cand = avail & gram_masks[m][target[i][j]]
                    if not cand:
                        break
                    reduced[j] = cand
                else:
                    yield from visit(reduced, equal & ~(m ^ (m >> 1)))

        yield from visit(dict.fromkeys(range(12), universe), (1 << 11)-1)

    def completions(local, x):
        columns = [sum(1 << i for i, m in enumerate(x) if m >> j & 1) for j in range(12)]
        check(all(c.bit_count() == 6 for c in columns), "column degree")
        options = []
        for j, c in enumerate(columns):
            possible = clear[j]
            for i, m in enumerate(x):
                possible &= mixed_masks[m][(local[i] & c).bit_count()]
                if not possible:
                    return
            options.append(possible)
        rows = []

        def complete(r):
            if r == 12:
                yield ([4095 << 1] + [1 + (a << 1) + (b << 13) for a, b in zip(local, x)]
                       + [(c << 1) + ((4095 ^ (1 << j) ^ rows[j]) << 13)
                          for j, c in enumerate(columns)])
                return
            choices = options[r]
            while choices:
                e = choices & -choices
                choices ^= e
                y = five[e.bit_length()-1]
                for i, m in enumerate(rows):
                    if ((y >> i & 1) != (m >> r & 1) or
                        (y & m).bit_count() + (columns[r] & columns[i]).bit_count() + (y >> i & 1) != 5):
                        break
                else:
                    rows.append(y)
                    yield from complete(r+1)
                    rows.pop()

        yield from complete(0)

    classes = defaultdict(list)
    nx = ng = 0
    for local in locals12:
        for x in factors(local):
            nx += 1
            for graph in completions(local, x):
                ng += 1
                check(all(row.bit_count() == 12 and not (row >> i & 1)
                          and all((row >> j & 1) == (b >> i & 1) and
                                  (row & b).bit_count() == 6 - (row >> j & 1)
                                  for j, b in enumerate(graph) if i != j)
                          for i, row in enumerate(graph)), "SRG completion")
                colors = []
                for i, r in enumerate(graph):
                    incident = []
                    for b in graph:
                        if b >> i & 1:
                            m = r & b
                            incident.append(sum((g & m).bit_count()
                                                for j, g in enumerate(graph) if m >> j & 1))
                    colors.append(tuple(sorted(incident)))
                cell = classes[tuple(sorted(colors))]
                a = tuple(tuple(row >> j & 1 for j in range(25)) for row in graph)
                if not any(g_iso(a, b) for b in cell):
                    cell.append(a)
    check((nx, ng, sum(map(len, classes.values()))) == (21582, 344, 15), "Paulus upper bound")
    print("P1 exhaustive census   158 local graphs, 21582 Gram factors, 344 completions, 15 classes")


# Quaternion arithmetic in fixed ambient coordinates. Matrices have row bases.
def q_det(A):
    if not A:
        return 1
    return sum((-1)**j * t * q_det([v[:j]+v[j+1:] for v in A[1:]])
               for j, t in enumerate(A[0]) if t)


def q_mm(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]


def q_eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def q_dual(A):
    # Rows of the inverse transpose, with a common denominator.
    den = q_det(A)
    check(den != 0, "singular basis")
    C = [[(-1)**(i+j)*q_det([v[:j]+v[j+1:] for v in A[:i]+A[i+1:]])
          for j in range(4)] for i in range(4)]
    g = gcd(den, *it.chain.from_iterable(C))
    g = g if den > 0 else -g
    return den//g, [[c//g for c in v] for v in C]


def q_dot(v, w):
    return v[0]*w[0] + v[1]*w[1] + v[2]*w[2] + v[3]*w[3]


def q_span(c, A):
    return tuple(q_dot(c, w) for w in zip(*A))


def q_scale(a, v):
    return tuple(a*x for x in v)


def q_div(v, a):
    check(all(x % a == 0 for x in v), "nonintegral lattice vector")
    return tuple(x//a for x in v)


def q_algebra(p):
    a = {37: 2, 41: 3, 43: 1, 53: 3}[p]
    s = 4*a
    def mul(u, v):
        x, y, z, w = u
        b, c, d, e = v
        return (x*b-a*y*c-p*(z*d+a*w*e), x*c+y*b+p*(z*e-w*d),
                x*d+z*b+a*(w*c-y*e), x*e+w*b+y*d-z*c)

    def conj(v):
        return v[0], -v[1], -v[2], -v[3]

    def closed(A):
        den, C = q_dual(A)
        return all(not q_dot(mul(x, y), row) % (s*den)
                   for x in A for y in A for row in C)

    def enlarge(A, index):
        if index == 1:
            return A
        for l in (2, 3):
            if index % l:
                continue
            for i in range(4):
                for tail in product(range(l), repeat=3-i):
                    v = q_span((0,)*i+(1,)+tail, A)
                    B = A[:i]+[q_div(v, l)]+A[i+1:]
                    if closed(B):
                        answer = enlarge(B, index//l)
                        if answer:
                            return answer
        return None

    O = enlarge([q_scale(s, v) for v in q_eye(4)], 4*a)
    check(O and closed(O), "saturation")
    dO, dual = q_dual(O)
    def coords(v):
        return q_div([q_dot(v, row) for row in dual], dO)
    def norm(v):
        return mul(v, conj(v))[0]
    gram = [[2*mul(x, conj(y))[0] for y in O] for x in O]
    check(q_det(gram) == p*p*s**8 and pow(-a, (p-1)//2, p) == p-1, "maximality")
    check((s, 0, 0, 0) == q_span(coords((s, 0, 0, 0)), O), "identity")
    action = [[coords(q_div(mul(x, y), s)) for y in O] for x in O]
    # Planes mod l in reduced echelon form, filtered by left stability.
    def candidates(l):
        planes = []
        for i, j in combinations(range(4), 2):
            slots = [(k, m) for k in (i, j) for m in range(k+1, 4) if m != j]
            for entries in product(range(l), repeat=len(slots)):
                H = q_eye(4)
                for (k, m), t in zip(slots, entries):
                    H[k][m] = t
                def inside(v):
                    return all((v[m]-v[i]*H[i][m]-v[j]*H[j][m]) % l == 0
                               for m in range(4) if m not in (i, j))
                if all(inside(q_span(H[k], L)) for k in (i, j) for L in action):
                    B = [q_scale(1 if k in (i, j) else l, q_span(H[k], O)) for k in range(4)]
                    check(abs(q_det(B)) == l*l*abs(q_det(O)), "plane index")
                    planes.append(B)
        check(len(planes) == l+1, "left line count")
        return planes

    # Cosets of the diagonal order in O, then a direct enumeration of each norm shell.
    residues = set()
    for v in product(range(s), repeat=4):
        if all(q_dot(row, v) % dO == 0 for row in dual):
            residues.add(v)
    check(len(residues) == s, "residue index")
    @functools.lru_cache(None)
    def shell(N, trace=None):
        hits = []
        target = s*s*N
        for b, c, d, e in sorted(residues):
            if trace is not None and (s*trace-2*b) % (2*s):
                continue
            wmax = isqrt(target//(a*p))
            for w in range(e-s*((wmax+e)//s), wmax+1, s):
                r = target-a*p*w*w
                zmax = isqrt(r//p)
                for z in range(d-s*((zmax+d)//s), zmax+1, s):
                    r2 = r-p*z*z
                    if trace is not None:
                        x = s*trace//2
                        if r2 < x*x:
                            continue
                        y = isqrt((r2-x*x)//a)
                        if a*y*y == r2-x*x:
                            for t in ((y, -y) if y else (0,)):
                                if (t-c) % s == 0:
                                    hits.append((x, t, z, w))
                        continue
                    ymax = isqrt(r2//a)
                    for y in range(c-s*((ymax+c)//s), ymax+1, s):
                        x = isqrt(r2-a*y*y)
                        if x*x == r2-a*y*y:
                            for t in ((x, -x) if x else (0,)):
                                if (t-b) % s == 0:
                                    hits.append((t, y, z, w))
        return hits

    def maps(J, I, m=1, tr=None):
        # Return z = n(J)*x for right multipliers sending J into I.
        nj, B = J
        ni, A = I
        den, C = q_dual(A)
        scale = s*nj*den
        return [z for z in shell(m*ni*nj, None if tr is None else tr*nj)
                if all(q_dot(v, row) % scale == 0
                       for w in B for v in (mul(w, z),) for row in C)]

    ideals = [(1, O)]
    units = [len(maps(ideals[0], ideals[0]))]
    mass = F(p-1, 24)
    for l in (2, 3, 5, 7):
        for A in candidates(l):
            J = l, A
            if not any(maps(J, I) for I in ideals):
                ideals.append(J)
                units.append(len(maps(J, J)))
        if sum(F(1, n) for n in units) >= mass:
            break
    check(sum(F(1, n) for n in units) == mass, "incomplete ideal classes")
    ideals.sort(key=lambda I: -len(maps(I, I)))
    units.sort(reverse=True)
    h = len(ideals)
    check(h == {37: 3, 41: 4, 43: 4, 53: 5}[p] and
          units == [{37: 2, 41: 6, 43: 4, 53: 6}[p]]+[2]*(h-1), "units and class number")
    check(sum(F(1, n) for n in units[:-1]) < mass, "truncation trap")
    check(all(bool(maps(I, J)) == (i == j) for i, I in enumerate(ideals)
              for j, J in enumerate(ideals)), "equivalent ideals")
    print("order", p, "scale", s, "basis", O, "norms", [x[0] for x in ideals], "units", units)

    if p == 53:
        # A second right order reached in the original traversal. Denominators
        # divisible by 5 break coefficientwise reduction in ambient coordinates.
        O1 = [(15, 21, 3, 15), (15, 25, 0, 10), (0, 30, 15, 45), (0, 50, 0, 50)]
        den, dual1 = q_dual(O1)
        check(all(q_dot(mul(x, y), row) % (30*den) == 0
                  for x in O1 for y in O1 for row in dual1) and
              all(q_dot((30, 0, 0, 0), row) % den == 0 for row in dual1)
              and abs(q_det(O1))*s**4 == abs(q_det(O))*30**4, "second order")
        v = O1[0]
        check(norm(v) == 42*30**2 and 2*v[0] == 30, "unit at five")
        def invalid_reduction(w, d):
            return tuple(t.numerator*pow(t.denominator, 3, 5) % 5 for t in (F(x, d) for x in w))
        bad = invalid_reduction(v, 30)
        check(bad == (3, 0, 0, 3) and norm(bad) % 5 == 0 and
              tuple(t % 5 for t in mul(bad, bad)) != invalid_reduction(mul(v, v), 900),
              "denominator trap")
        bad_basis = [invalid_reduction(w, 30) for w in O1]
        first = {}
        for t in product(range(5), repeat=4):
            x, y, z, w = (v % 5 for v in q_span(t, bad_basis))
            if not (x or y or z or w):
                continue
            for b, c in [(0, 1)]+[(1, k) for k in range(5)]:
                if not ((x+w)*b+(y+2*z)*c) % 5 and not ((2*y+z)*b+(x-w)*c) % 5:
                    first.setdefault((b, c), t)
        indices = []
        for t in first.values():
            x = q_span(t, O1)
            rows = [q_div([q_dot(mul(u, x), row) for row in dual1], 30*den) for u in O1]
            check(q_det(rows) % 5 or q_rank_two(rows, 5), "unexpected reduction rank")
            indices.append(1 if q_det(rows) % 5 else 25)
        check(indices == [25, 25, 1, 1, 25, 1], "false norm-five neighbors")
        print("invalid split", list(first.values()), indices)

    if p == 41:
        # The left action on a minimal left ideal mod 13. Row coordinates
        # reverse the order of multiplication.
        l = 13
        z = next(v for v in product(range(l), repeat=4) if any(v) and norm(q_span(v, O)) % l == 0)
        vectors = [q_span(z, L) for L in action]
        first, second = next((u, v) for u, v in combinations(vectors, 2)
                             if any((u[i]*v[j]-u[j]*v[i]) % l for i, j in combinations(range(4), 2)))
        lookup = {tuple((x*u+y*v) % l for u, v in zip(first, second)): (x, y)
                  for x, y in product(range(l), repeat=2)}
        def rep(L):
            return [lookup[tuple(x % l for x in q_span(w, L))] for w in (first, second)]
        M = list(map(rep, action))
        check(q_det([U[0]+U[1] for U in M]) % l, "split rank")
        for i, j in product(range(4), repeat=2):
            E = q_mm(M[j], M[i])
            check(all((E[b][c]-sum(t*U[b][c] for t, U in zip(action[i][j], M))) % l == 0
                      for b, c in product(range(2), repeat=2)), "split multiplication")
        rad = [(0, 0, s, 0), (0, 0, 0, s)]
        check(all(all(x % p == 0 for x in mul(u, v)) for u in rad for v in rad)
              and q_det(O) % p != 0, "ramified nilpotents")

    levels = [2, 3, 5, 7, 11] if p in (41, 53) else [2]
    B = {}
    for m in levels+[p]:
        T = [[len(maps(J, I, m)) for J in ideals] for I in ideals]
        check(all(T[i][j] == T[j][i] for i, j in product(range(h), repeat=2)), "dual counts")
        columns = [q_div(v, u) for v, u in zip(zip(*T), units)]
        B[m] = list(map(list, zip(*columns)))
        check(all(sum(row) == (1 if m == p else m+1) for row in B[m]), "valency")
        check(all(B[m][i][j]*units[j] == B[m][j][i]*units[i]
                  for i, j in product(range(h), repeat=2)), "reversibility")
        print("B", p, m, B[m])
    check(all(q_mm(X, Y) == q_mm(Y, X) for X, Y in combinations(B.values(), 2)), "commutation")
    sw = [i for i in range(h) if not B[p][i][i]]
    check(q_mm(B[p], B[p]) == q_eye(h) and len(sw) == (0 if p == 41 else 2), "Frobenius")
    if sw:
        v = [[int(i == sw[0])-int(i == sw[1])] for i in range(h)]
        check(all(B[p][i][j] == int(i == j)-v[i][0]*v[j][0]
                  for i, j in product(range(h), repeat=2)), "negative projector")
    if p != 41:
        q_census(p, ideals, maps, units, B, sw, s, mul, conj, norm)
    return B


def q_forms(D):
    # Reduced primitive forms, with the standard positive boundary rule.
    return [(a, b, c) for a in range(1, isqrt(-D//3)+1)
            for b in range(-a, a+1) if not (b*b-D) % (4*a)
            for c in [(b*b-D)//(4*a)] if a <= c and gcd(a, b, c) == 1
            and (b >= 0 or (a < c and -a < b))]


def q_fund(D):
    m = D if D % 4 == 1 else D//4
    return (D % 4 == 1 or (D % 4 == 0 and m % 4 in (2, 3))) and all(
        m % (i*i) for i in range(2, isqrt(-m)+1))


def q_rank_two(M, l):
    def nonzero(k):
        return any(q_det([[M[i][j] for j in cols] for i in rows]) % l
                   for rows in combinations(range(4), k) for cols in combinations(range(4), k))
    return nonzero(2) and not nonzero(3)


def q_census(p, ideals, maps, units, B, sw, s, mul, conj, norm):
    H = range(len(ideals))
    def embeddings(D):
        return [maps(I, I, ((D % 2)-D)//4, D % 2) for I in ideals]

    if p == 37:
        v = [-1 if i in sw else 2 for i in H]
        check([l-sum((y*y+y-x**3-x*x+23*x+50) % l == 0
                     for x, y in product(range(l), repeat=2)) for l in (2, p)] == [0, 1],
              "37b rational traces")
        check(q_mm(B[2], [[x] for x in v]) == [[0] for _ in H], "37b eigenspace")
    if p == 43:
        # The quadratic complement has square class 2.
        tr = sum(B[2][i][i] for i in H)
        ts = sum(q_mm(B[2], B[2])[i][i] for i in H)
        neg = B[2][sw[0]][sw[0]]-B[2][sw[0]][sw[1]]
        check(2*(ts-9-neg*neg)-(tr-3-neg)**2 == 8, "43 quadratic discriminant")
    count = 0
    thirteen = []
    zeros = []
    for D in range(-199, -2):
        if not q_fund(D) or not D % p:
            continue
        E = list(map(len, embeddings(D)))
        if pow(D, (p-1)//2, p) == 1:
            check(not any(E), "split discriminant")
            continue
        count += 1
        h = len(q_forms(D))
        w = {-3: 6, -4: 4}.get(D, 2)
        check(sum(F(e, u) for e, u in zip(E, units)) == F(2*h, w), "embedding mass")
        check(E[sw[0]] == E[sw[1]], "negative space contribution")
        if p == 37:
            if not sum(a*b for a, b in zip(v, E)):
                check(h % 3 == 0, "class number obstruction")
                zeros.append(D)
        else:
            check(len(set(E)) > 1, "unexpected constant")
        if p == 53 and h == 13:
            check(D == -191 and sorted(E) == [4, 6, 6, 6, 8], "class number 13")
            thirteen.append(D)
            print("53 embeddings", D, E)
    check(p != 53 or thirteen == [-191], "unique h=13")
    check(count == (33 if p == 37 else 31), "inert census")
    check(zeros == ([-199, -116, -87, -59, -31, -23] if p == 37 else []), "zeros")
    print("census", p, count, "zeros", zeros)

    def act(D, l):
        t = D % 2
        c = (t-D)//4
        roots = [r for r in range(l) if (r*r-t*r+c) % l == 0]
        check(len(roots) == 1 and D % l == 0 and len(q_forms(D)) == 2, "ramified class")
        r = roots[0]
        raw = embeddings(D)
        permutation = {}
        for i, xs in enumerate(raw):
            ni, A = ideals[i]
            den, C = q_dual(A)
            for k, x in enumerate(xs):
                y = (x[0]-r*s*ni,)+x[1:]
                # L = l*I + I*(x-r). Establish its index in I and test
                # equality with each subideal in the full Brandt enumeration.
                L = [q_scale(l, u) for u in A]+[q_div(mul(u, y), s*ni) for u in A]
                U = [q_div([q_dot(w, row) for row in C], den) for w in L[4:]]
                check(q_rank_two(U, l), "image index")
                targets = []
                for j, (nj, G) in enumerate(ideals):
                    for z in maps(ideals[j], ideals[i], l):
                        basis = [q_div(mul(w, z), s*nj) for w in G]
                        d, dual = q_dual(basis)
                        if all(q_dot(w, row) % d == 0 for row in dual for w in L):
                            xp = q_div(q_scale(nj, mul(mul(z, x), conj(z))), ni*norm(z))
                            if D == -235:
                                sign = 1 if x[1]*x[2] < 0 else -1
                                generator = (6, 4*sign, 0, 2*sign)
                                check(z in (generator, q_scale(-1, generator)), "norm five generator")
                            targets.append((j, raw[j].index(xp)))
                check(targets and len(set(targets)) == 1 and len(targets) == units[targets[0][0]],
                      "ideal target ambiguity")
                permutation[i, k] = targets[0]
        check(len(permutation) == 4 and all(permutation[v] == u for u, v in permutation.items()),
              "class action")
        if D == -235:
            check(q_forms(D) == [(1, 1, 59), (5, 5, 13)] and r == 3, "class number two")
            check(all(a*a+a*b+c*b*b != l for a, b in product(range(-5, 6), repeat=2)),
                  "norm five")
            check(pow(13, 2, 5) == 4, "genus character")
            idx = next(i for i in H if raw[i])
            check(idx not in sw and len(raw[idx]) == 4 and units[idx] == 2 and
                  all(u != v and u[0] == v[0] for u, v in permutation.items()), "genus cancellation")
            print("D=-235 embeddings (scaled by", s*ideals[idx][0], ")", raw[idx])
        elif D == -20 and l == 5:
            check(all(u == v for u, v in permutation.items()), "principal trap")
        else:
            check(all({u[0], v[0]} == set(sw) for u, v in permutation.items()), "class swap")
        print("action", p, D, l, sorted(permutation.items()))
    if p == 53:
        for D, l in ((-20, 2), (-20, 5), (-35, 5), (-88, 11), (-235, 5)):
            act(D, l)
    if p == 43:
        for D, l in ((-15, 5), (-24, 3), (-35, 5), (-40, 5)):
            act(D, l)


# Coefficient order in this section is descending.
def q_disc(f):
    _, a, b, c = f
    return (a*b)**2 - 4*(b**3+a**3*c) - 27*c*c + 18*a*b*c


def q_eval(f, x):
    return sum(c*x**i for i, c in enumerate(reversed(f)))


def q_irred(f):
    return f[-1] and all(q_eval(f, t) for t in range(-abs(f[-1]), abs(f[-1])+1))


def q_sturm(f, lo, hi):
    check(q_eval(f, lo)*q_eval(f, hi) != 0, "Sturm endpoint")
    chain = [list(map(F, f)), [F(c*(len(f)-i-1)) for i, c in enumerate(f[:-1])]]
    while len(chain[-1]) > 1:
        r = chain[-2][:]
        g = chain[-1]
        while len(r) >= len(g):
            r[:len(g)] = [x-y*r[0]/g[0] for x, y in zip(r, g)]
            while r and not r[0]:
                r.pop(0)
        check(r, "repeated root")
        chain.append([-x for x in r])
    def variations(x):
        signs = [y > 0 for g in chain for y in (q_eval(g, x),) if y]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return variations(lo)-variations(hi)


def q_squares(f):
    _, a, b, c = f
    return (1, 2*b-a*a, b*b-2*a*c, -c*c)


def q_small_fields():
    f = (1, 0, -4, 2)
    check(q_disc(f) == 148 and f[-1] % 4 == 2 and
          all(c % 2 == 0 for c in f[1:]), "Eisenstein and discriminant")
    possible = []
    for t, b, c in product((0, 1), range(-4, 1), range(-4, 5)):
        g = (1, -t, b, c)
        d = q_disc(g)
        if t*t-2*b > 8 or d <= 0 or isqrt(d)**2 == d or not q_irred(g):
            continue
        if any(d % (i*i) == 0 and d <= 148*i*i for i in range(1, isqrt(d)+1)):
            possible.append(g)
    check(set(possible) == {f, (1, 0, -4, -2), (1, -1, -3, 1)}, "Hunter bound")
    cyclic = (1, 0, -3, 1)
    fake = (1, 0, -70, 210)
    check(q_irred(cyclic) and q_disc(cyclic) == 81, "cyclic example")
    check(q_irred(fake) and q_disc(fake) == 148*35**2 and
          [sum(q_eval(h, x) % 3 == 0 for x in range(3)) for h in (f, fake)] == [0, 3],
          "same square class, different splitting")
    bad = (1, 1, -9, -1)
    g = q_squares(bad)
    check(q_disc(bad) == 3136 and q_sturm(bad, -11, 11) == 3 and q_sturm(g, 0, 8) == 2 and
          F(-8*g[1]-g[1]**2+2*g[2], 12) == F(-43, 12), "false RP")
    for h in ((1, -8), (1, 0)):
        try:
            q_sturm(h, 0, 8)
        except ArithmeticError:
            continue
        check(False, "strict endpoints")


def q_trace(M):
    return sum(row[i] for i, row in enumerate(M))


def q_lin(coeffs, matrices):
    return [[sum(t*M[i][j] for t, M in zip(coeffs, matrices))
             for j in range(3)] for i in range(3)]


def q_polynomial(A, M):
    basis = [q_eye(3), A, q_mm(A, A)]
    def pair(X):
        return [q_trace(q_mm(X, Y)) for Y in basis]
    G = list(map(pair, basis))
    v = pair(M)
    c = q_div([q_det(G[:i]+[v]+G[i+1:]) for i in range(3)], q_det(G))
    check(M == q_lin(c, basis), "Hecke field expression")
    return c


def q_lift(A, l):
    # Bipartite double of an equitable symmetric integral array.
    h = len(A)
    labels = [(0, 0)]+list(product(range(1, h), range(3)))
    def block(i, j, x, y):
        if i*j == 0:
            return A[i][j]//(3 if i == 0 and j else 1)
        k, rem = divmod(A[i][j], 3)
        return k+int((rem == 1 and x == y) or (rem == 2 and x != y))
    L = [[block(i, j, x, y) for j, y in labels] for i, x in labels]
    check(L == list(map(list, zip(*L))) and all(sum(row) == l+1 for row in L),
          "symmetric biadjacency")
    for (i, _), row in zip(labels, L):
        check([sum(e for e, (j, _) in zip(row, labels) if j == k) for k in range(h)] == A[i],
              "equitable quotient")
    R = [[(0, 1, -1)[x % 3] for x in row[1:]] for row in A[1:]]
    S = [[4*l*int(i == j)-v for j, v in enumerate(row)] for i, row in enumerate(q_mm(R, R))]
    minors = [q_det([row[:k] for row in S[:k]]) for k in range(1, h)]
    check(min(minors) > 0, "extra graph eigenvalues")
    return minors


def q_verify():
    q_small_fields()
    targets = {
        41: [(1,-5,-1), (0,-4,2), (2,-4,-4), (-6,8,-2), (-2,-20,50)],
        53: [(1,-3,-1), (-3,-1,1), (2,-4,-4), (-4,0,4), (4,-4,-20)]
    }
    def trace53(l):
        return l-sum((y*y+x*y+y-x**3+x*x) % l == 0 for x, y in product(range(l), repeat=2))
    check(sum(F(trace53(l), l+1-trace53(l)) for l in (2,3,5,7,11,13,17,19,23,29,31))
          == F(-307981, 264180) and trace53(53) == -1, "53 rational traces")
    for p in (41, 53):
        B = q_algebra(p)
        n = len(B[p])
        check(B[2] != list(map(list, zip(*B[2]))) and
              any(x == 3 and B[2][j][i] == 1 for i, row in enumerate(B[2])
                  for j, x in enumerate(row)), "asymmetric adjacency trap")
        sw = [i for i, row in enumerate(B[p]) if not row[i]]
        keep = [i for i in range(1, n) if i not in sw[1:]]
        W = [[int(i == j or (i in sw and j in sw)) for j in keep] for i in range(n)]
        W[0] = [-3*sum(col) for col in zip(*W)]
        check(q_mm(B[p], W) == W, "ramified sign")
        M = {l: [q_mm(X, W)[i] for i in keep] for l, X in B.items()}
        check(all(q_mm(W, M[l]) == q_mm(B[l], W) for l in B), "invariant subspace")
        beta = M[2]
        theta = M[3] if p == 41 else q_lin((-2, 1, 1), [q_eye(3), beta, q_mm(beta, beta)])
        square = q_mm(theta, theta)
        check(q_mm(square, theta) == q_lin((-2, 4), [q_eye(3), theta]), "defining equation")
        if p == 53:
            check(beta == q_lin((-3, 1, 1), [q_eye(3), theta, square]), "inverse map")
        moments = [F(0)]*9
        supports = set()
        for l, expected in zip((2, 3, 5, 7, 11), targets[p]):
            A = B[l]
            X = M[l]
            t = q_trace(X)
            f = (1, -t, (t*t-q_trace(q_mm(X, X)))//2, -q_det(X))
            check(f[1:] == expected and q_irred(f), "computed irreducible cubic")
            coeffs = q_polynomial(theta, X)
            sq = q_polynomial(theta, q_mm(X, X))
            idx = abs(coeffs[1]*sq[2]-coeffs[2]*sq[1])
            check(idx and q_disc(f) == 148*idx*idx, "order index")
            g = q_squares(f)
            supports.add(tuple(F(v, l**j) for j, v in enumerate(g)))
            bound = 1+max(map(abs, f))
            check(q_sturm(f, -bound, bound) == q_sturm(g, 0, 4*l) == 3, "Sturm")
            ap = trace53(l) if p == 53 else None
            if sw:
                u = [[int(i == sw[0])-int(i == sw[1])] for i in range(n)]
                check(q_mm(A, u) == [[ap*v[0]] for v in u] and ap*ap < 4*l, "rational factor")
            # Interpolation at 2*n+1 distinct points proves the polynomial identity.
            _, a, b, c = f
            Q = (1, a, 3*l+b, 2*l*a+c, (3*l+b)*l, a*l*l, l**3)
            for u in range(-n, n+1):
                v = 1+l*u*u
                val = q_det([[v*int(i == j)-u*x for j, x in enumerate(row)]
                             for i, row in enumerate(A)])
                check(val == (1-u)*(1-l*u)*(v-ap*u if sw else 1)*q_eval(Q[::-1], u),
                      "Bass polynomial")
            wrong = q_det([[(1-l)*int(i == j)-x for j, x in enumerate(row)]
                           for i, row in enumerate(A)])
            check((wrong == 0) == (ap == 1-l) and
                  (p != 41 or l != 2 or wrong == -16), "wrong Bass sign")
            power = q_mm(X, X)
            factor = [[4*l*int(i == j)-x for j, x in enumerate(row)]
                      for i, row in enumerate(power)]
            Y = power
            for k in range(len(moments)):
                moments[k] += F(q_trace(q_mm(Y, factor)), 15*l**(k+2))
                Y = q_mm(Y, power)
            print("field", p, l, "abc", f[1:], "ascending image", coeffs, "index", idx,
                  "R(4l)", q_eval(g, 4*l), "lift minors", q_lift(A, l))
        check(len(supports) == 5, "overlapping squared eigenvalues")
        check(all(q_det([[moments[i+j] for i in range(k)] for j in range(k)]) > 0
                  for k in range(1, 6)), "Hankel positivity")
    for p in (37, 43):
        q_algebra(p)
    print("P2 Brandt, common cubic, strict bounds, multigraph lifts and P3 periods OK")


def r_verify():
    """Section 3. Recover rational lifts, then certify each obstruction by a nonsquare."""
    def invariants(curve):
        a1, a2, a3, a4, a6 = curve
        b = a1*a1 + 4*a2
        c = a1*a3 + 2*a4
        d = a3*a3 + 4*a6
        check((b*d - c*c) % 4 == 0, "nonintegral b8")
        delta = -b*b*((b*d - c*c)//4) - 8*c**3 - 27*d*d + 9*b*c*d
        return b, c, d, delta

    # Positive square roots for the display convention in the source.
    def square_root(t):
        if t < 0:
            return None
        z = isqrt(t.numerator*t.denominator)
        return F(z, t.denominator) if z*z == t.numerator*t.denominator else None

    def prime(p):
        return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))

    def residue(P, p):
        # Primitive projective coordinates, including at denominator primes.
        x, y = P
        z = math.lcm(x.denominator, y.denominator)
        i, j = int(x*z) % p, int(y*z) % p
        if not z % p:
            check(not i and j, "not the projective origin")
            return None
        w = pow(z, -1, p)
        return i*w % p, j*w % p

    def chi(a, p):
        return 0 if a % p == 0 else (1 if pow(a, (p-1)//2, p) == 1 else -1)

    def verify_twist(curve, D, d, u_pair, orders, witnesses):
        a1, _, a3, _, _ = curve
        b2, b4, b6, delta = invariants(curve)
        check(D == d or D == 4*d, "square class")
        A, B, C = d*b2, 8*d*d*b4, 16*d**3*b6
        disc = 16*(A*A*B*B - 4*B**3 - 4*A**3*C - 27*C*C + 18*A*B*C)
        check(disc == 4096*delta*d**6 != 0, "twist discriminant")

        def rhs(t):
            return ((t+A)*t+B)*t+C

        def deriv(t):
            return (3*t+2*A)*t+B

        def completed(x):
            return ((4*x+b2)*x+2*b4)*x+b6

        for t in range(4):
            check(rhs(4*d*t) == 16*d**3*completed(t), "twist polynomial")

        def good(p):
            return p >= 5 and prime(p) and disc % p != 0

        def size(p):
            check(good(p), "singular or invalid modulus")
            n = p + 1 + sum(chi(rhs(t), p) for t in range(p))
            base = sum(chi(completed(t), p) for t in range(p))
            check(n == p + 1 + chi(d, p)*base, "trace twist")
            return n

        counts = {p: size(p) for p in range(5, 24) if good(p)}
        if orders:
            check(tuple(counts.values())[:len(orders)] == orders, "source torsion counts")
            counts = dict(it.islice(counts.items(), len(orders)))
        check(gcd(*counts.values()) == 1, "torsion gcd")
        # Suffices even with prime-to-p reduction alone.
        check(all(any(m % p for q, m in counts.items() if q != p)
                  for p in counts), "missing second reduction prime")

        def lift(u):
            x = 4*d*F(u)
            y = square_root(rhs(x))
            check(y is not None and y > 0, "wrong rational lift")
            return x, y

        def chord(P, Q):
            x, y = P
            t, v = Q
            if t == x:
                check(y == v and y, "vertical tangent")
                s = deriv(x)/(2*y)
            else:
                s = (y-v)/(x-t)
            h = y-s*x
            w = s*s-A-x-t
            check((s*w+h)**2 == rhs(w), "bad third intersection")
            return w, -s*w-h

        if not u_pair:
            if D == -15:
                pt = lift("1/3")
                check(pt == (-20, 100) and chord(pt, pt) == (184, 2348), "rank one control")
            else:
                grid = {F(i, j*k*k) for i in range(-100, 101)
                        for j in range(1, abs(d)+1) if d % j == 0 for k in range(1, 7)}
                check(all(square_root(rhs(4*d*t)) is None for t in grid), "bounded search")
            return

        check(all(d % (i*i) for i in range(2, isqrt(abs(d))+1)), "squarefree twist")
        if d % 4 == 1:
            small = (a1, (A-a1*a1)//4, a3, (b4*d*d-a1*a3)//2, (b6*d**3-a3*a3)//4)
            check(invariants(small) == (A, b4*d*d, b6*d**3, delta*d**6), "minimal twist")
        else:
            check((D, d) == (-116, -29) and -199*d**3 % 4 == 3, "exception at two")
            check(all(rhs(r) % 64 != (4*t)**2 % 64 for r in range(0, 64, 4)
                      for t in range(4)), "forbidden reduction of discriminant")

        first, second = map(lift, u_pair)
        total = chord(first, second)
        twice = chord(first, first)
        if D != d:
            for x, y in (first, second, total):
                X = 4*x
                check((8*y)**2 == X**3 + b2*D*X**2 + 8*b4*D**2*X + 16*b6*D**3, "square rescaling")

        def double_x(p):
            # x(2Q) for finite doubles via the duplication rational function.
            check(good(p), "invalid doubling test")
            return {(deriv(t)**2 * pow(4*rhs(t), -1, p) - A - 2*t) % p
                    for t in range(p) if chi(rhs(t), p) == 1}

        def obstruction(P, p):
            check(good(p), "bad witness prime")
            z = residue(P, p)
            check(z is not None, "infinity cannot obstruct")
            x, y = z
            dx = double_x(p)
            check((rhs(x)-y*y) % p == 0 and x not in dx, "double or off curve")
            n2 = 1 + sum(1 + chi(rhs(t), p) for t in dx)
            k2 = 1 + sum(rhs(t) % p == 0 for t in range(p))
            check(n2*k2 == size(p), "kernel and image")
            if delta > 0 and D in (-23, -31, -59):
                check(n2 == {5: 3, 17: 12, 19: 9}[p], "source doubling count")
            for e in range(p):
                if rhs(e) % p == 0:
                    s = (x-e if x != e else deriv(e)) % p
                    if chi(s, p) == -1:
                        return (p, x, e, s)
            raise ArithmeticError("nonsquare certificate missing")

        proofs = tuple(obstruction(P, p) for P, p in zip((first, second, total), witnesses))
        check(len(proofs) == 3, "missing parity class")
        for p in range(5, 151):
            if good(p):
                z = residue(twice, p)
                check(z is None or z[0] in double_x(p), "double falsely obstructed")

        if delta == 37**3:
            if D == -23:
                check(chord(twice, (second[0], -second[1])) == lift("109/36"), "third lift")
                check(residue(second, 5) is None and residue(total, 5) == residue(first, 5)
                      and rhs(0) % 5, "zero denominator")
                check(not good(23) and residue(first, 23) == (0, 0)
                      and deriv(0) % 23 == 0, "singular witness")
                mismatches = [p for p in (5, 7, 11, 13, 17, 19)
                              if p+1+sum(chi(-rhs(-x), p) for x in range(p)) != size(p)]
                check(mismatches == [7, 11, 19], "wrong twist sign")
                # A pair can both be non-doubles and still be dependent.
                check(obstruction((first[0], -first[1]), 5) == proofs[0], "negation")
            if D == -31:
                check(twice == lift("-132/31"), "dependent second point")
            if D == -59:
                check(twice == (17972, -2388772) and lift("-4493/59") == (17972, 2388772),
                      "sign lost in third lift")
            if D == -87:
                check(not good(3) and not good(29) and not good(37), "composite discriminant")
            if D == -199:
                check(twice == (2912, -24452) and twice[0]/(4*d) == F(-728, 199), "dependent lift")
        print("MW", "37b1" if delta > 0 else "53a1", D, "orders", tuple(counts.items()),
              "(p,x,e,s)", proofs)

    b = (0, 1, 1, -23, -50)
    a = (1, -1, 1, 0, 0)
    check(invariants(b) == (4, -46, -199, 37**3) and invariants(a) == (-3, 1, 1, -53),
          "base equations")
    for row in (
        (b, -23, -23, ("-4", "38/25"), (6, 7), (5, 17, 5)),
        (b, -31, -31, ("-2", "-63/16"), (6, 9, 15, 10), (19, 5, 5)),
        (b, -59, -59, ("5", "-1033/289"), (6, 9, 15, 10), (5, 19, 5)),
        (b, -87, -87, ("-8/3", "-1594/783"), (6, 9, 9, 18, 12, 22), (13, 5, 5)),
        (b, -116, -29, ("83/16", "355/116"), (6, 7), (13, 5, 5)),
        (b, -199, -199, ("0", "-14190/9751"), (6, 9, 15, 18, 24, 22), (5, 5, 13)),
        (a, -47, -47, ("-2", "-149/4"), (6, 12, 12, 11), (5, 7, 5)),
        (a, -59, -59, ("-19", "-17/4"), (6, 12, 12, 11), (7, 5, 5)),
    ):
        verify_twist(*row)
    verify_twist(b, -8, -8, (), (6, 7), ())
    for d, orders in ((-15, (7, 7, 12)), (-3, (4, 9)), (5, (7, 17))):
        verify_twist((0, 0, 1, -1, 0), d, d, (), orders, ())
    # Good reduction at two can have nontrivial torsion kernel.
    x, y = F(-1, 4), F(1, 8)
    check(invariants((1, 4, 0, 1, 0))[-1] == 225 and 2*y+x == 0
          and y*y+x*y == x**3+4*x*x+x and residue((x, y), 2) is None, "two-adic trap")
    # Rational 2-torsion can pass every mod-2 test without contributing rank.
    check({(x, y) for x in range(5) for y in range(5) if (x*(x-1)*(x-3)-y*y) % 5 == 0}
          == {(0, 0), (1, 0), (3, 0)}, "torsion parity trap")


# Pillar 4. Direct moment determinants and full characteristic polynomials.
def b_hankel(seq, n):
    scale = math.lcm(*(F(x).denominator for x in seq))
    row = [int(x*scale) for x in seq]
    a = [row[i:i+n] for i in range(n)]
    last = sign = 1
    for j in range(n):
        pick = next((i for i in range(j, n) if a[i][j]), None)
        if pick is None:
            return F(0)
        if pick != j:
            a[j], a[pick] = a[pick], a[j]
            sign *= -1
        for i in range(j+1, n):
            for l in range(j+1, n):
                v, rem = divmod(a[j][j]*a[i][l]-a[i][j]*a[j][l], last)
                check(not rem, "fraction-free determinant division")
                a[i][l] = v
        last = a[j][j]
    return F(sign*last, scale**n)


def b_jordan():
    def trial(nodes, polys):
        sizes = [len(p) for p in polys]
        dim = sum(sizes)
        seq = [sum(x**k * sum(a*k**i for i, a in enumerate(p))
                   for x, p in zip(nodes, polys)) for k in range(2*dim+1)]
        rhs = F(1)
        for j, (x, p, m) in enumerate(zip(nodes, polys, sizes)):
            rhs *= (-1)**comb(m, 2) * (factorial(m-1)*p[-1]*x**(m-1))**m
            for i in range(j):
                rhs *= (x-nodes[i])**(2*m*sizes[i])
        check(b_hankel(seq, dim) == rhs, "confluent sign, powers or leading terms")
        check(b_hankel(seq, dim+1) == 0, "oversized moment determinant")
        return rhs

    cases = 0
    for size in range(1, 9):
        for cuts in range(1 << (size-1)):
            ends = [0] + [i for i in range(1, size) if cuts >> (i-1) & 1] + [size]
            mult = [b-a for a, b in zip(ends, ends[1:])]
            nodes = [F((-1)**j, j+2) for j in range(len(mult))]
            lead = [(-1)**j*(j+2) for j in range(len(mult))]
            dets = [trial(nodes, [[t*(a-i) for i in range(m-1)] + [a]
                                  for a, m in zip(lead, mult)]) for t in (-2, 3)]
            check(dets[0] == dets[1] != 0, "lower coefficients or nonsingularity")
            cases += 1
    check(cases == 255, "all ordered compositions through size eight")
    check(trial([0], [[7]]) == 7 and trial([0], [[1, 1]]) == 0, "zero node")
    check(trial([1, 1], [[1], [1]]) == 0, "collision")
    check(trial([3], [[1, 0]]) == 0, "degree drop")
    check(trial([2], [[0, 1]]) == -4 and trial([2], [[1, 1]]) == -4,
          "sign and node exponent")
    check(trial([1], [[0, 0, 1]]) == -8, "factorial exponent")
    check(all((k*k-k) % 2 == 0 for k in (0, 1)) and b_hankel([k*k for k in range(5)], 3) % 2 == 0,
          "characteristic two collapse")
    check(trial([1, 3], [[2, 1], [3]]) == -48, "cross exponent")
    check(b_hankel([0, 2, 8], 1) != b_hankel([1, 4, 12], 1), "submaximal dependence")
    check(b_hankel([2, 4, 8], 1) != trial([2], [[1]]), "shifted moment trap")
    a, b = F(1, 2), F(-1, 3)
    for shift in (0, 1, F(5, 2)):
        coeffs = [shift**2, 2*shift, 1]
        trial([a, b], [[2*x for x in coeffs], coeffs])
    trial([a, b, F(1, 5)], [[-1, 5, 2], [7, 3], [4]])
    for ma, mb, seq in (
        (3, 3, [k*k*(2*a**k+b**k) for k in range(14)]),
        (3, 2, [(1+k*k)*a**k+(2+k)*b**k for k in range(12)]),
    ):
        check(b_hankel(seq, ma+mb) != 0, "recurrence minimality")
        for root in [a]*ma+[b]*mb:
            seq = [v-root*u for u, v in zip(seq, seq[1:])]
        check(not any(seq), "mixed annihilator")
    for a in (0, 1):
        seq = [F(4*(k+a)**2, 1 << k) if k % 4 == 0 else F(0) for k in range(28)]
        check(b_hankel(seq, 12) == F(-1, 1 << 48), "cyclic sign")
        check(b_hankel(seq, 13) == 0, "cyclic order")
        if a == 0:
            check(all(b_hankel(seq, j) == 0 for j in range(1, 5)), "early cyclic zeros")
        for step in range(3):
            seq = [x-y/16 for x, y in zip(seq[4:], seq)]
        check(not any(seq), "cyclic annihilator")
    return cases


def b_convolve(*fs):
    a = [1]
    for f in fs:
        g = [0]*(len(a)+len(f)-1)
        for i, v in enumerate(a):
            for j, w in enumerate(f):
                g[i+j] += v*w
        a = g
    return a


def b_characteristic(matrix, cyclic):
    # Coefficients in ascending order. Traces by propagating basis rows.
    n = len(matrix)
    t = [0]*(n+1)
    edges = [[(j, w) for j, w in enumerate(row) if w] for row in matrix]
    for i in range(1 if cyclic else n):
        row = [int(k == i) for k in range(n)]
        for j in range(1, n+1):
            row = [sum(row[k]*w for k, w in e) for e in edges]
            t[j] += row[i]*(n if cyclic else 1)
    c = [1]
    for i in range(1, n+1):
        coef, rem = divmod(-sum(c[j]*t[i-j] for j in range(i)), i)
        check(not rem, "integral characteristic polynomial")
        c.append(coef)
    return c[::-1]


def b_ramanujan(f, q):
    # Remove one copy of each trivial root. A second top root fails the test.
    d = q+1
    for root in (d, -d):
        g = [f[-1]]
        for c in f[-2:0:-1]:
            g.append(c+root*g[-1])
        if f[0]+root*g[-1] == 0:
            f = g[::-1]
        else:
            check(root == -d, "missing regular eigenvalue")
    h = b_convolve(f, [(-1)**(len(f)-1-j)*a for j, a in enumerate(f)])
    check(not any(h[1::2]), "squared spectrum")
    u = h[::2]
    return all(sum(comb(k, j)*(4*q)**(k-j)*u[k] for k in range(j, len(u))) >= 0
               for j in range(len(u)))


def b_spectrum(kind, q, r):
    n = q+2+(kind == "single")
    def entries(i, j):
        if kind == "global":
            dist = min(abs(i-j), n-abs(i-j))
            moved = 1 <= dist <= r//2 or (r % 2 == 1 and 2*dist == n)
            return (i != j and not moved), moved
        if kind == "clique":
            return (i != j and max(i, j) > r), (i != j and max(i, j) <= r)
        if kind == "matching":
            return (i != j and not (i < r and i//2 == j//2)), (i == j < r)
        u, v = sorted((i, j))
        omitted = u == 0 and v <= 2 or u >= 3 and (u-3)//2 == (v-3)//2
        return (i != j and not omitted), (i == j == 0)

    a = [[entries(i, j) for i in range(n)] for j in range(n)]
    check(all(sum(x+y for x, y in row) == q+1 for row in a), "barbell degree")
    check(all(a[i][j] == a[j][i] and (i != j or not a[i][j][0])
              for i in range(n) for j in range(n)), "simple symmetric barbell")
    blocks = [[[x+e*y for x, y in row] for row in a] for e in (1, -1)]
    if kind == "global":
        check(all(row == m[0][-i:] + m[0][:-i] for m in blocks for i, row in enumerate(m)),
              "circulant power trace")
    return tuple(b_characteristic(m, kind == "global") for m in blocks)


def b_phase():
    def power(v, m):
        return b_convolve(*([[-v, 1]]*m))

    def invariants(q, s, a):
        # x^2 - sx - a. Power sums through Newton's recurrence.
        t = [2, s]
        for k in range(2, 9):
            t.append(s*t[-1]+a*t[-2])
        mu = [F(t[2*k], 2*q**k) for k in range(5)]
        v = [4*mu[k+1]-mu[k+2] for k in range(3)]
        return 16-8*mu[1]+F(a*a, q*q), 8-2*mu[1], v[0], b_hankel(v, 2)

    seen = Counter()
    for q in range(2, 14):
        d, n = q+1, q+2
        for r in range(2, n+1, 2):
            m, t = r//2, n-r
            sym, anti = b_spectrum("matching", q, r)
            plus = b_convolve(power(d, 1), power(1, m), power(-1, m-1+t))
            minus = b_convolve(power(-1, m+max(0, t-1)), power(-3, m-1),
                               [2*r-3*d, 2-q, 1] if t else power(q-1, 1))
            check((plus, minus) == (sym, anti), "full matching spectrum")
            ok = b_ramanujan(b_convolve(sym, anti), q)
            check(ok == (q <= 3 or q == 4 and r >= 4 or q == 5 and r == 6),
                  "matching threshold")
            i, s, b, h = invariants(q, q-2, 3*d-2*r)
            check(i*q*q == -4*q**3+17*q*q-22*q+9+4*r*(q-3)+4*r*r, "matching I")
            check(ok == (i >= 0 and s >= 0), "matching quotient")
            if not t:
                check([2*r-3*d, 2-q, 1] == b_convolve([1, 1], [1-q, 1]),
                      "full matching absent second cell")
            if r == 2:
                f = 4*q*q-13*q+1
                check(i*q**2 == -(q-1)*f and b*2*q**2 == -q**4+18*q*q-12*q-2,
                      "basic invariants")
                check(h*4*q**5 == -(q-1)*(q-2)**2*(q+8)*(3*q-1)**2*f,
                      "basic localizing determinant")
                check((q == 2 and h == 0 and b > 0) or (q == 3 and min(i, h, b) > 0)
                      or (q >= 4 and max(i, h, b) < 0), "basic sign and collapse traps")
            if (q, r) in ((4, 4), (5, 6)):
                check(i == (F(17, 16) if q == 4 else F(16, 25)), "matching rescue")
            seen["matching"] += 1

        for r in range(1, q+1):
            a = d+2*r*(q-r)
            sym, anti = b_spectrum("clique", q, r)
            check(sym == b_convolve(power(d, 1), power(-1, d)) and
                  anti == b_convolve(power(1, r), power(-1, q-r), [-a, 2*r-q, 1]),
                  "full clique spectrum")
            ok = b_ramanujan(b_convolve(sym, anti), q)
            check(ok == (q <= 3 or (q, r) == (4, 2) or q == r), "clique phase")
            if q == 3 and r in (1, 2):
                check(-3*b_convolve(sym, anti)[-4] == (84 if r == 1 else 36),
                      "duality does not preserve signed spectra")
            val = invariants(q, q-2*r, a)
            i, s, b, h = val
            check(val == invariants(q, 2*r-q, a), "squared duality")
            check((i >= 0 and s >= 0) == (ok and q != r), "bipartite exception")
            if (q, r) in ((6, 3), (8, 4), (9, 4)):
                expected = {(6, 3): F(1, 36), (8, 4): F(81, 64), (9, 4): F(160, 81)}
                check(i == expected[q, r] > 0 and max(s, b) < 0 and not ok, "double violation")
            if (q, r) == (4, 2):
                check((i, s, b) == (F(9, 16), F(3, 2), F(39, 16)), "clique rescue")
            seen["clique"] += 1

        check(d*n % 2 == 0 and (d*(n+1)) % 2 == (1-q%2), "one bridge parity")
        if q % 2 == 0:
            sym, anti = b_spectrum("single", q, 1)
            common = b_convolve(power(0, q//2), power(-2, q//2-1), power(-1, 1))
            check(sym == b_convolve(common, power(d, 1), power(-2, 1), power(1, 1)) and
                  anti == b_convolve(common, [-2, -3*q-1, 2-q, 1]), "single bridge spectrum")
            check(b_ramanujan(b_convolve(sym, anti), q) == (q == 2), "one bridge threshold")
            seen["single"] += 1
    return sorted(seen.items())


def b_global():
    # General regular moved subgraph, not restricted to the source circulant.
    # C3 + C4 inside K7 gives a violating minus mode on 14 vertices.
    def moved(i, j):
        return (i < 3 and j < 3 and i != j) or (i >= 3 and j >= 3 and abs(i-j) in (1, 3))
    extra = [[int(i != j)-2*moved(i, j) for i in range(7)] for j in range(7)]
    u = [4]*3+[-3]*4
    check(all(sum(row) == 2 and sum(x*y for x, y in zip(row, u)) == -5*u[j]
              for j, row in enumerate(extra)) and 2**2 < 20 < 5**2 < 6**2, "two cycle trap")
    interior = {}
    disconnected = []
    for q in range(2, 24):
        n, d = q+2, q+1
        for r in range(1, d+1):
            if n*r % 2:
                continue
            sym, anti = b_spectrum("global", q, r)
            check(sym == b_convolve([-d, 1], *([[1, 1]]*d)), "global symmetric block")
            check(sum(c*(d-2*r)**k for k, c in enumerate(anti)) == 0, "constant mode")
            if sum(c*d**k for k, c in enumerate(anti)) == 0:
                disconnected.append((q, r))
            ok = b_ramanujan(b_convolve(sym, anti), q)
            if r == d:
                check(ok and (d-2*r)**2 > 4*q, "bipartite crown endpoint")
            elif ok:
                check((d-2*r)**2 <= 4*q, "necessary window")
                interior.setdefault(q, []).append(r)
            if q < 9 and r < d and (q, r) not in disconnected:
                check(ok == ((d-2*r)**2 <= 4*q), "first connected failure")
            if (q, r) == (9, 4):
                f = [1, 25, 30, -26, 1, 1]
                check(anti == b_convolve([-2, 1], f, f) and sum(c*(-6)**j
                      for j, c in enumerate(f)) == 67 and not ok, "connected false positive")
    check(disconnected == [(2, 2), (4, 3)], "disconnected global examples")
    check(interior == {
        2: [1], 3: [2], 4: [1, 2, 4], 5: [2, 4], 6: [2, 3, 4, 5],
        7: [2, 4, 6], 8: [2, 3, 4, 5, 6, 7], 9: [2, 6, 8], 10: [3, 5, 7, 8],
        11: [8], 12: [5, 7, 9], 13: [10], 14: [5, 7, 9, 11], 16: [5, 7, 11, 12],
        18: [7, 13], 20: [7], 22: [7]}, "complete finite global phase")
    check(F(7*26, 22)-F(99, 56)-F(3, 2) > 0 and
          (F(7*26, 22)-F(99, 56)-F(3, 2))**2 > 24, "large q Fourier cutoff")
    return sum(map(len, interior.values()))


def b_st():
    # Centered odd determinant factor via Chebyshev polynomials of differences.
    previous = None
    for n in range(2, 17):
        def kernel(i, j):
            if (i-j) % 2:
                return F(0)
            a, b = sorted((i//2+1, j//2+1))
            s = (n+1-i%2)//2+1
            return 2*F(a*(s-b), s)
        coeff = [F(0)]*n
        v = u = F(0)
        for i, j in product(range(n), repeat=2):
            w = kernel(i, j)
            check(2*w-sum(kernel(k, j) for k in (i-2, i+2) if 0 <= k < n)
                  == 2*int(i == j), "block inverse")
            coeff[abs(i+j+1-n)] += w/2
            coeff[abs(i-j)] -= w/2
            u += w*(2*i+1-n)*(2*j+1-n)/4
            v += w
        factors = (0, 1, 2, 3, 4) if n % 2 == 0 else (-1, 1, 2, 3, 5)
        check(1440*u == prod(n+a for a in factors) > n**5, "odd slope")
        for weight in (F(1, 5), F(1), F(5)):
            gap = F((n-1)**2, 4)*v/(1+weight*v)
            def ratio(z):
                t = [1, 1+z/2]
                for k in range(2, n):
                    t.append((2+z)*t[-1]-t[-2])
                return 1-weight*sum(a*b for a, b in zip(coeff, t))
            upper = ratio(1/(weight*u))
            check(ratio(1/(weight*(u+gap))) > 0 and (upper == 0 if n == 2 else upper < 0)
                  and ratio(1440/(weight*n**5)) < 0, "Sato-Tate bracket")
            if weight == 1 and n >= 3:
                check(previous is None or previous > gap/u, "relative gap")
                previous = gap/u
        if n == 3:
            weight = F(1, 100)
            tilted = u+v/(1+weight*v)
            check(tilted == F(128, 21) and ratio(1/(weight*tilted)) < 0,
                  "lower bracket fails for arbitrary weight")
    check(0 < previous < F(434, 10000), "relative gap at sixteen")


def b_verify():
    count, seen, total = b_jordan(), b_phase(), b_global()
    b_st()
    print("P4 PASS", count, "multiplicity types", seen, total, "interior global passes",
          "first connected window failure (9,4), ST brackets 45")


def main():
    g_verify()
    g_upper()
    q_verify()
    r_verify()
    b_verify()
    print("ALL FOUR PILLARS CERTIFIED")


if __name__ == "__main__":
    main()
