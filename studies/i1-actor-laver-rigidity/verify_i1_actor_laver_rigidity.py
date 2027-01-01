#!/usr/bin/env python3
"""Independent exact verifier (stdlib int/Fraction, zero floats, zero bare asserts)
for studies/i1-actor-laver-rigidity/:
  Pillar 1: Two-Operation I_1 Boolean-Matrix Actor Rigidity & Contravariant Block Blow-Up
  Pillar 2: Laver Tables A_n (n=1..9) Rack Intertwining, Periods, & Non-Quandle Obstruction
  Pillar 3: FugueMax Backward Amplification, Boolean-Matrix Lemma 5, & Tombstone Necessity
  Pillar 4: Exact NIST FIPS-197 11-Round AES-192 Key-Schedule Rank & Footprint Audit
"""

from fractions import Fraction
import itertools
import math


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


# =============================================================================
# PILLAR 1: TWO-OP I_1 BOOLEAN-MATRIX ACTOR RIGIDITY & CONTRAVARIANT BLOW-UP
# =============================================================================

def bmat_mul(n, a, b):
    res = 0
    mask = (1 << n) - 1
    for i in range(n):
        row = (a >> (i * n)) & mask
        if row == 0:
            continue
        acc = 0
        for k in range(n):
            if (row >> k) & 1:
                acc |= (b >> (k * n)) & mask
        res |= acc << (i * n)
    return res


def bmat_trans(n, a):
    res = 0
    for i in range(n):
        for j in range(n):
            if (a >> (i * n + j)) & 1:
                res |= 1 << (j * n + i)
    return res


def bmat_id(n):
    res = 0
    for i in range(n):
        res |= 1 << (i * n + i)
    return res


def bmat_from_pairs(n, pairs):
    res = 0
    for i, j in pairs:
        res |= 1 << (i * n + j)
    return res


def is_extensional(n, m):
    cols = []
    for j in range(n):
        c = 0
        for i in range(n):
            if (m >> (i * n + j)) & 1:
                c |= 1 << i
        cols.append(c)
    return len(set(cols)) == n


def count_nor_mul_homs(na, nb):
    def ordered_parts(n_elem, k_blocks):
        if k_blocks > n_elem or k_blocks == 0:
            return []
        out = []
        for assign in itertools.product(range(k_blocks), repeat=n_elem):
            masks = [0] * k_blocks
            for elem, blk in enumerate(assign):
                masks[blk] |= 1 << elem
            if all(m != 0 for m in masks):
                out.append(tuple(masks))
        return out

    u_parts = ordered_parts(nb, na)
    v_parts = ordered_parts(nb, na)
    id_b = bmat_id(nb)
    total = 0
    fixes_id = 0
    for up in u_parts:
        for vp in v_parts:
            ok = True
            for a in range(na):
                if (vp[a] & up[a]) == 0:
                    ok = False
                    break
                for b in range(na):
                    if a != b and (vp[a] & up[b]) != 0:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            require(up == vp, "block blow-up must have U_a == V_a")
            ji = 0
            for a in range(na):
                for u in range(nb):
                    if (up[a] >> u) & 1:
                        ji |= up[a] << (u * nb)
            total += 1
            if ji == id_b:
                fixes_id += 1
    surj_cnt = sum(((-1) ** (na - k)) * math.comb(na, k) * (k ** nb) for k in range(na + 1))
    require(total == surj_cnt, f"hom count mismatch for ({na},{nb})")
    require(fixes_id == (math.factorial(na) if na == nb else 0), f"fixes_id mismatch for ({na},{nb})")
    return total, fixes_id


def partition_closure(n, gens, max_steps=10):
    n2 = n * n

    def refine(mats):
        sig = [0] * n2
        for idx, m in enumerate(mats):
            bit = 1 << idx
            x = m
            while x:
                lsb = x & -x
                sig[lsb.bit_length() - 1] |= bit
                x ^= lsb
        bk = {}
        for pos, s in enumerate(sig):
            bk[s] = bk.get(s, 0) | (1 << pos)
        return list(bk.values())

    atoms = refine(gens)
    trace = [len(atoms)]
    for _ in range(max_steps):
        if len(atoms) == n2:
            break
        prods = list(atoms)
        for a in atoms:
            for b in atoms:
                p = bmat_mul(n, a, b)
                if p:
                    prods.append(p)
        nxt = refine(prods)
        if len(nxt) == len(atoms):
            break
        atoms = nxt
        trace.append(len(atoms))
    return trace


def build_powerset_mem(d, mem_fn):
    d_masks = []
    for y in range(d):
        mask = 0
        for x in range(d):
            if mem_fn(x, y):
                mask |= 1 << x
        d_masks.append(mask)
    require(len(set(d_masks)) == d, "D must be extensional")
    n = 1 << d
    pairs = []
    for idx, dm in enumerate(d_masks):
        for s in range(n):
            if (s >> idx) & 1:
                pairs.append((dm, s))
    return n, bmat_from_pairs(n, pairs), d_masks


def verify_pillar1():
    print("[PILLAR 1] Two-Operation I_1 Boolean-Matrix Actor Rigidity & Contravariant Block Blow-Up")
    expected = [(2, 1, 0, 0), (2, 2, 2, 2), (2, 3, 6, 0), (3, 2, 0, 0),
                (3, 3, 6, 6), (2, 4, 14, 0), (3, 4, 36, 0)]
    for na, nb, exp_t, exp_id in expected:
        tot, fid = count_nor_mul_homs(na, nb)
        require(tot == exp_t and fid == exp_id, f"table mismatch ({na},{nb})")
    print("  Block Blow-Up Hom counts (2->1..4, 3->2..4): 0, 2, 6, 0, 6, 14, 36 [PASS]")

    n1, m1, _ = build_powerset_mem(1, lambda x, y: False)
    ext_hits = 0
    for q in itertools.product([0, 1], repeat=3):
        if len(set(q)) < 2:
            continue
        mp = 0
        for u in range(3):
            for v in range(3):
                if (m1 >> (q[u] * 2 + q[v])) & 1:
                    mp |= 1 << (u * 3 + v)
        if is_extensional(3, mp):
            ext_hits += 1
    require(ext_hits == 0, "proper blowup must destroy extensionality")

    v3_fn = lambda x, y: (y == 1 and x == 0) or (y == 2 and x == 1) or (y == 3 and x in (0, 1))
    cases = [
        ("V1", 1, lambda x, y: x < y, [4], [3, 4], [2, 4]),
        ("V2", 2, lambda x, y: x < y, [6, 16], [3, 15, 16], [2, 8, 12]),
        ("Ord3", 3, lambda x, y: x < y, [10, 64], [3, 33, 64], [2, 8, 32]),
        ("Chain3", 3, lambda x, y: (x == 0 and y == 1) or (x == 1 and y == 2), [10, 64], [3, 35, 64], [2, 8, 32]),
        ("V3", 4, v3_fn, [18, 256], [3, 49, 250, 256], [2, 8, 68, 80]),
        ("Ord4", 4, lambda x, y: x < y, [18, 256], [3, 39, 256], [2, 8, 78, 80]),
        ("Quine2", 2, lambda x, y: x == y, [6, 16], [4, 10], [2, 6, 7]),
        ("Cycle2", 2, lambda x, y: x != y, [6, 16], [4, 10], [2, 6, 7]),
    ]
    for name, d, fn, exp_diag, exp_pf, exp_m in cases:
        n, m, _ = build_powerset_mem(d, fn)
        mt = bmat_trans(n, m)
        full = (1 << (n * n)) - 1
        id_d1 = (full ^ bmat_mul(n, mt, full ^ m)) & (full ^ bmat_mul(n, full ^ mt, m))
        require(id_d1 == bmat_id(n), f"depth-1 identity failed on {name}")
        diags = [1 << (i * n + i) for i in range(n)]
        require(partition_closure(n, [m] + diags) == exp_diag, f"diag trace mismatch on {name}")
        require(partition_closure(n, [m, mt]) == exp_pf, f"pf trace mismatch on {name}")
        require(partition_closure(n, [m]) == exp_m, f"one-sided trace mismatch on {name}")

    # Universal depth-1 ordinal ceiling 3 -> 39 across Ord4, Ord5, Ord6
    for d in (4, 5, 6):
        n, m, _ = build_powerset_mem(d, lambda x, y: x < y)
        tr1 = partition_closure(n, [m, bmat_trans(n, m)], max_steps=1)
        require(tr1 == [3, 39], f"Ord_{d} depth-1 expected [3,39], got {tr1}")

    # Quine2 & Cycle2 non-identity swap actor
    swap = (0, 2, 1, 3)
    for name, fn in [("Quine2", lambda x, y: x == y), ("Cycle2", lambda x, y: x != y)]:
        n, m, _ = build_powerset_mem(2, fn)
        require(is_extensional(4, m), f"{name} extensional")
        m_sw = 0
        for i in range(4):
            for j in range(4):
                if (m >> (swap[i] * 4 + swap[j])) & 1:
                    m_sw |= 1 << (i * 4 + j)
        require(m_sw == m, f"{name} swap fixes M")
    print("  Depth cliffs (V1..V3, Ord4..6 ceiling 39), (|D|+1)|A|, & Quine2/Cycle2 actors [PASS]")


# =============================================================================
# PILLAR 2: LAVER TABLES A_n (n=1..9) INTERTWINING & NON-QUANDLE OBSTRUCTION
# =============================================================================

def build_laver(n):
    N = 1 << n
    tbl = [[0] * (N + 1) for _ in range(N + 1)]
    for b in range(1, N + 1):
        tbl[N][b] = b
    for a in range(N - 1, 0, -1):
        tbl[a][1] = a + 1
        for b in range(1, N):
            tbl[a][b + 1] = tbl[tbl[a][b]][a + 1]
    return tbl


def laver_per(tbl, a):
    N = len(tbl) - 1
    for b in range(1, N + 1):
        if tbl[a][b] == N:
            return b
    raise RuntimeError("period not found")


def verify_pillar2():
    print("[PILLAR 2] Laver Tables A_n (n=1..9) Intertwining, Periods, & Non-Quandle Obstruction")
    p_seq = []
    for n in range(1, 10):
        tbl = build_laver(n)
        N = 1 << n
        p1 = laver_per(tbl, 1)
        p_seq.append(p1)
        if n <= 4:
            pmats = {}
            for a in range(1, N + 1):
                mat = 0
                for x in range(1, N + 1):
                    mat |= 1 << ((x - 1) * N + (tbl[a][x] - 1))
                pmats[a] = mat
            for a in range(1, N + 1):
                per_a = laver_per(tbl, a)
                im_sz = len({tbl[a][x] for x in range(1, N + 1)})
                require(im_sz == per_a, "image == period")
                if a < N:
                    require(im_sz <= N // 2, "non-quandle bound")
                for b in range(1, N + 1):
                    lhs = bmat_mul(N, pmats[b], pmats[a])
                    rhs = bmat_mul(N, pmats[a], pmats[tbl[a][b]])
                    require(lhs == rhs, "Rack intertwining")
                    bp1 = 1 if b == N else b + 1
                    c = tbl[a][bp1] - 1
                    if c == 0:
                        c = N
                    require(pmats[c] == lhs, "composition matrix")
            for k in range(n + 1):
                ek = N if k == n else (N - (1 << k))
                require(bmat_mul(N, pmats[ek], pmats[ek]) == pmats[ek], "idempotent e_k")
            p1_tr = partition_closure(N, [pmats[1], bmat_trans(N, pmats[1])])
            m_lav = 0
            for k in range(n):
                ek = N - (1 << k)
                ek1 = N if k + 1 == n else (N - (1 << (k + 1)))
                for x in range(1, N + 1):
                    xp1 = 1 if x == N else x + 1
                    c1 = tbl[ek][xp1] - 1 or N
                    c2 = tbl[ek1][xp1] - 1 or N
                    if c1 == c2:
                        m_lav |= 1 << ((ek - 1) * N + (x - 1))
            ml_tr = partition_closure(N, [m_lav, bmat_trans(N, m_lav)])
            exp_p1 = {1: [4], 2: [4, 9], 3: [4, 19, 20], 4: [4, 25, 40]}[n]
            exp_ml = {1: [2, 4], 2: [4, 16], 3: [4, 36, 64], 4: [4, 44, 256]}[n]
            require(p1_tr == exp_p1, f"P1 closure mismatch at n={n}")
            require(ml_tr == exp_ml, f"MLav closure mismatch at n={n}")
            im_set = {tbl[1][x] for x in range(1, N + 1)}
            fib_lb = 1
            for r in range(1, p1 + 1):
                cnt = sum(1 for x in range(1, N + 1) if tbl[1][x] == tbl[1][r] and x not in im_set)
                fib_lb *= math.factorial(cnt)
            exp_fib = {1: 1, 2: 2, 3: 4, 4: 2304}[n]
            require(fib_lb == exp_fib, f"fiber Aut bound mismatch at n={n}")
    require(p_seq == [1, 2, 4, 4, 8, 8, 8, 8, 16], f"Laver periods mismatch: {p_seq}")
    print(f"  Periods p_1..9={p_seq}, Rack/Comp/Idems A1..A4, P1 stall vs MLav depth-2 [PASS]")


# =============================================================================
# PILLAR 3: FUGUEMAX AMPLIFICATION, LEMMA 5 BMAT, & TOMBSTONE NECESSITY
# =============================================================================

def verify_pillar3():
    print("[PILLAR 3] FugueMax Arbitrary-k Amplification, Lemma 5 BMat, & Tombstone Necessity")
    # Fig 6 & Fig 7 linear extensions
    p4 = list(itertools.permutations(["A", "B", "C", "X"]))
    l6 = [p for p in p4 if p.index("A") < p.index("B") < p.index("C") and p.index("A") < p.index("X") < p.index("C")]
    f6 = [p for p in l6 if p.index("X") < p.index("B")]
    require(len(l6) == 2 and len(f6) == 1 and f6[0].index("X") + 1 != f6[0].index("C"), "Fig 6")

    p5 = list(itertools.permutations(["A", "B", "C", "X", "Y"]))
    l7 = [p for p in p5 if p.index("A") < p.index("B") < p.index("C")
          and p.index("A") < p.index("X") < p.index("C") and p.index("A") < p.index("Y") < p.index("B")]
    f7 = [p for p in l7 if p.index("X") < p.index("B") and p.index("Y") < p.index("B")]
    m7 = [p for p in f7 if p.index("Y") + 1 == p.index("B")]
    require(len(l7) == 3 and len(f7) == 2 and m7 == [("A", "X", "Y", "B", "C")], "Fig 7")

    # Boolean-matrix Lemma 5 exception predicate
    ml = bmat_from_pairs(6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
    ml_plus = ml
    cur = ml
    for _ in range(6):
        cur = bmat_mul(6, cur, ml)
        ml_plus |= cur
    ord_pos = {0: 0, 1: 1, 4: 2, 5: 3, 2: 4, 3: 5}
    exc_x = [c for c in range(1, 6) if ord_pos[1] < ord_pos[c] < ord_pos[3] and ((ml_plus >> (1 * 6 + c)) & 1) == 0]
    exc_y = [c for c in range(1, 6) if ord_pos[1] < ord_pos[c] < ord_pos[2] and ((ml_plus >> (1 * 6 + c)) & 1) == 0]
    require(exc_x == [2] and exc_y == [], "Lemma 5 BMat exception")

    # Arbitrary-k backward amplification for k=1..6 and 4-op tombstone necessity
    class FTree:
        def __init__(self, mode="fuguemax"):
            self.mode = mode
            self.nodes = {0: {"val": None, "left": [], "right": [], "ro": 999}}

        def trav(self, nid=0):
            nd = self.nodes[nid]
            out = []
            for c in nd["left"]:
                out.extend(self.trav(c))
            if nid != 0:
                out.append(nid)
            for c in nd["right"]:
                out.extend(self.trav(c))
            return out

        def vis(self):
            return [nid for nid in self.trav() if self.nodes[nid]["val"] is not None]

        def gen_ins(self, idx, nid, val, skip_tomb=False):
            v = self.vis()
            lo = 0 if idx == 0 else v[idx - 1]
            if skip_tomb:
                ro = 999 if idx >= len(v) else v[idx]
            else:
                all_o = [0] + self.trav() + [999]
                ro = all_o[all_o.index(lo) + 1]
            if len(self.nodes[lo]["right"]) == 0:
                op = ("ins", nid, val, lo, "R", ro)
            else:
                op = ("ins", nid, val, ro, "L", ro)
            self.deliver(op)
            return op

        def gen_del(self, idx):
            op = ("del", self.vis()[idx])
            self.deliver(op)
            return op

        def deliver(self, op):
            if op[0] == "del":
                self.nodes[op[1]]["val"] = None
                return
            _, nid, val, par, side, ro = op
            self.nodes[nid] = {"val": val, "left": [], "right": [], "ro": ro}
            sibs = self.nodes[par]["right" if side == "R" else "left"]
            if side == "R" and self.mode == "fuguemax":
                pm = {x: i for i, x in enumerate([0] + self.trav() + [999])}
                ins_i = len(sibs)
                for i, s in enumerate(sibs):
                    sro = self.nodes[s]["ro"]
                    if pm[ro] > pm[sro] or (ro == sro and nid < s):
                        ins_i = i
                        break
                sibs.insert(ins_i, nid)
            else:
                ins_i = len(sibs)
                for i, s in enumerate(sibs):
                    if nid < s:
                        ins_i = i
                        break
                sibs.insert(ins_i, nid)

    for k in range(1, 6):
        for mode in ("fugue", "fuguemax"):
            r1, r2, r3 = FTree(mode), FTree(mode), FTree(mode)
            opA = r1.gen_ins(0, 10, "A")
            opB = r2.gen_ins(0, 20, "B")
            opC = r3.gen_ins(0, 30, "C")
            r1.deliver(opC)
            r2.deliver(opA)
            ops_x = [r1.gen_ins(1, 900 - j, "x") for j in range(k)]
            ops_y = [r2.gen_ins(1, 400 - j, "y") for j in range(k)]
            for op in [opA, opB] + ops_x + ops_y:
                r3.deliver(op)
            s = "".join(r3.nodes[i]["val"] for i in r3.vis())
            exp = ("A" + "y" * k + "x" * k + "BC") if mode == "fugue" else ("A" + "x" * k + "y" * k + "BC")
            require(s == exp, f"k={k} mode={mode} mismatch: {s}")

    for skip in (False, True):
        t = FTree("fuguemax")
        t.gen_ins(0, 1, "A", skip_tomb=skip)
        t.gen_ins(1, 2, "B", skip_tomb=skip)
        opX = t.gen_ins(1, 3, "X", skip_tomb=skip)
        t.gen_del(1)
        opZ = t.gen_ins(1, 4, "Z", skip_tomb=skip)
        roots = [nid for nid, ro in [(3, opX[5]), (4, opZ[5])] if ro not in (3, 4)]
        if not skip:
            require((opX[5], opZ[5], roots) == (2, 3, [3]), "standard tombstone anchor")
        else:
            require((opX[5], opZ[5], roots) == (2, 2, [3, 4]), "skip-tombstone counterexample")
    print("  Fig 6/7, Lemma 5 BMat, k=1..5 amplification, & 4-op tombstone necessity [PASS]")


# =============================================================================
# PILLAR 4: EXACT NIST FIPS-197 11-ROUND AES-192 AUDIT (2026-3697.pdf)
# =============================================================================

def gf_mul(a, b):
    res = 0
    for _ in range(8):
        if b & 1:
            res ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return res


def gf_pow(a, e):
    r, base = 1, a
    while e:
        if e & 1:
            r = gf_mul(r, base)
        base = gf_mul(base, base)
        e >>= 1
    return r


def aes_lin(x):
    y = 0
    for i in range(8):
        b = (((x >> i) & 1) ^ ((x >> ((i + 4) % 8)) & 1) ^ ((x >> ((i + 5) % 8)) & 1)
             ^ ((x >> ((i + 6) % 8)) & 1) ^ ((x >> ((i + 7) % 8)) & 1))
        y ^= b << i
    return y


SBOX = [aes_lin(0 if x == 0 else gf_pow(x, 254)) ^ 0x63 for x in range(256)]
INV_SBOX = [0] * 256
for _i, _v in enumerate(SBOX):
    INV_SBOX[_v] = _i
SQ_INV = [gf_mul(0 if x == 0 else gf_pow(x, 254), 0 if x == 0 else gf_pow(x, 254)) for x in range(256)]
RCON = [0, 1, 2, 4, 8, 16, 32, 64, 128, 27, 54]


def rot_w(w):
    return [w[1], w[2], w[3], w[0]]


def sub_w(w):
    return [SBOX[b] for b in w]


def xor_w(a, b):
    return [x ^ y for x, y in zip(a, b)]


def expand_win(w34_39):
    W = [None] * 48
    for i in range(6):
        W[34 + i] = list(w34_39[i])
    for j in range(40, 48):
        t = list(W[j - 1])
        if j % 6 == 0:
            t = sub_w(rot_w(t))
            t[0] ^= RCON[j // 6]
        W[j] = xor_w(W[j - 6], t)
    for j in range(39, 5, -1):
        t = list(W[j - 1])
        if j % 6 == 0:
            t = sub_w(rot_w(t))
            t[0] ^= RCON[j // 6]
        W[j - 6] = xor_w(W[j], t)
    return W


def expand_dual(w34_39, dw34_39):
    W = [None] * 48
    dW = [None] * 48
    for i in range(6):
        W[34 + i] = list(w34_39[i])
        dW[34 + i] = list(dw34_39[i])
    for j in range(40, 48):
        t, dt = list(W[j - 1]), list(dW[j - 1])
        if j % 6 == 0:
            tr, dtr = rot_w(t), rot_w(dt)
            t = [SBOX[v] for v in tr]
            dt = [0 if dv == 0 else aes_lin(gf_mul(SQ_INV[v], dv)) for v, dv in zip(tr, dtr)]
            t[0] ^= RCON[j // 6]
        W[j], dW[j] = xor_w(W[j - 6], t), xor_w(dW[j - 6], dt)
    for j in range(39, 5, -1):
        t, dt = list(W[j - 1]), list(dW[j - 1])
        if j % 6 == 0:
            tr, dtr = rot_w(t), rot_w(dt)
            t = [SBOX[v] for v in tr]
            dt = [0 if dv == 0 else aes_lin(gf_mul(SQ_INV[v], dv)) for v, dv in zip(tr, dtr)]
            t[0] ^= RCON[j // 6]
        W[j - 6], dW[j - 6] = xor_w(W[j], t), xor_w(dW[j], dt)
    return dW


def rk_of(W, r):
    out = []
    for c in range(4):
        out.extend(W[4 * r + c])
    return out


def inv_sr(s):
    return [s[4 * ((c - r) % 4) + r] for c in range(4) for r in range(4)]


def inv_mc(s):
    out = []
    for c in range(4):
        a0, a1, a2, a3 = s[4 * c : 4 * c + 4]
        out.extend([
            gf_mul(14, a0) ^ gf_mul(11, a1) ^ gf_mul(13, a2) ^ gf_mul(9, a3),
            gf_mul(9, a0) ^ gf_mul(14, a1) ^ gf_mul(11, a2) ^ gf_mul(13, a3),
            gf_mul(13, a0) ^ gf_mul(9, a1) ^ gf_mul(14, a2) ^ gf_mul(11, a3),
            gf_mul(11, a0) ^ gf_mul(13, a1) ^ gf_mul(9, a2) ^ gf_mul(14, a3),
        ])
    return out


def gf2_rank(vecs):
    bas = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in bas:
                x ^= bas[p]
            else:
                bas[p] = x
                break
    return len(bas)


def verify_pillar4():
    print("[PILLAR 4] Exact NIST FIPS-197 11-Round AES-192 Key-Schedule Rank & Footprint Audit")
    # Lemma 1 H_17 Frobenius linearity
    for k in range(15):
        gk = gf_pow(3, k)
        c = gf_pow(3, (255 - (17 * k) % 255) % 255)
        for j in range(17):
            z = gf_mul(gk, gf_pow(3, 15 * j))
            require(gf_pow(z, 254) == gf_mul(c, gf_pow(z, 16)), "H_17 linearity")

    base_w = [[((13 * i + 5 * j + 7) % 255) + 1 for j in range(4)] for i in range(6)]

    def ffree(W):
        r0, r1 = rk_of(W, 0), rk_of(W, 1)
        return [r0[0], r0[5], r0[10], r0[15], r1[0]]

    f0 = ffree(expand_win(base_w))
    dep, nonlin = 0, 0
    for wi in range(6):
        for bi in range(4):
            ws = [[list(w) for w in base_w] for _ in range(3)]
            ws[0][wi][bi] ^= 1
            ws[1][wi][bi] ^= 2
            ws[2][wi][bi] ^= 3
            f1, f2, f3 = [ffree(expand_win(w)) for w in ws]
            if f1 != f0 or f2 != f0:
                dep += 1
            if [a ^ b for a, b in zip(f1, f2)] != [a ^ b for a, b in zip(f0, f3)]:
                nonlin += 1
    require((dep, nonlin) == (21, 19), f"f_free coupling expected (21,19), got {(dep, nonlin)}")

    # Eq. (30) perturbation footprint
    z6 = [0 if i in (8, 12) else ((19 * i + 3) % 255) + 1 for i in range(16)]
    k6 = inv_mc([((23 * i + 11) % 255) + 1 for i in range(16)])
    k5 = inv_mc([((29 * i + 17) % 255) + 1 for i in range(16)])
    k4 = inv_mc([((31 * i + 19) % 255) + 1 for i in range(16)])

    def eq30(z6s, k6s, k5s, k4s):
        x6 = [INV_SBOX[b] for b in inv_sr(z6s)]
        z5 = [a ^ b for a, b in zip(inv_mc(x6), k6s)]
        x5 = [INV_SBOX[b] for b in inv_sr(z5)]
        z4 = [a ^ b for a, b in zip(inv_mc(x5), k5s)]
        x4 = [INV_SBOX[b] for b in inv_sr(z4)]
        z3 = [a ^ b for a, b in zip(inv_mc(x4), k4s)]
        return (z5[0], z4[0], z4[4], z3[8], z3[12])

    b30 = eq30(z6, k6, k5, k4)
    dK4 = [i for i in range(16) if eq30(z6, k6, k5, [k4[j] ^ (1 if j == i else 0) for j in range(16)]) != b30]
    dK5 = [i for i in range(16) if eq30(z6, k6, [k5[j] ^ (1 if j == i else 0) for j in range(16)], k4) != b30]
    dK6 = [i for i in range(16) if eq30(z6, [k6[j] ^ (1 if j == i else 0) for j in range(16)], k5, k4) != b30]
    dZ6 = [i for i in range(16) if i not in (8, 12) and eq30([z6[j] ^ (1 if j == i else 0) for j in range(16)], k6, k5, k4) != b30]
    require(dK4 == [8, 12] and dK5 == [0, 2, 3, 4, 5, 6, 8, 9, 12, 15], "K4/K5 mismatch")
    require(len(dK6) == 16 and len(dZ6) == 14, "K6/Z6 footprint mismatch")

    # 192-bit dual-number GF(2) key-schedule ranks
    def pack(bs):
        v = 0
        for idx, b in enumerate(bs):
            v |= b << (8 * idx)
        return v

    c1, c2, c3, c4 = [], [], [], []
    for bit in range(192):
        dw = [[0] * 4 for _ in range(6)]
        dw[bit // 32][(bit // 8) % 4] = 1 << (bit % 8)
        dW = expand_dual(base_w, dw)
        dR = [rk_of(dW, r) for r in range(12)]
        dk4, dk5, dk6 = inv_mc(dR[4]), inv_mc(dR[5]), inv_mc(dR[6])
        v_c12 = [dk4[8], dk4[12]] + [dk5[j] for j in dK5]
        v_ff = [dR[0][0], dR[0][5], dR[0][10], dR[0][15], dR[1][0], dR[10][4]]
        v_r11 = [dR[11][j] for j in (1, 2, 5, 6, 9, 13)]
        c1.append(pack(v_c12))
        c2.append(pack(v_c12 + v_ff))
        c3.append(pack(v_c12 + v_ff + v_r11))
        c4.append(pack(v_c12 + dk6))
    ranks = (gf2_rank(c1), gf2_rank(c2), gf2_rank(c3), gf2_rank(c4))
    require(ranks == (96, 144, 192, 168), f"KS ranks mismatch: {ranks}")
    fp_bytes = Fraction(ranks[3], 8) + 14 - 5
    require(fp_bytes == 30 and (1 << (8 * int(fp_bytes))) > (1 << 192), "footprint blowup")

    # 9-round fixed-padding AES-192-MMO/MP control
    def expand_m(w0_5):
        W = [list(w) for w in w0_5]
        for j in range(6, 40):
            t = list(W[j - 1])
            if j % 6 == 0:
                t = sub_w(rot_w(t))
                t[0] ^= RCON[j // 6]
            W.append(xor_w(W[j - 6], t))
        return W

    w_m = [[((11 * i + 7 * j + 3) % 255) + 1 for j in range(4)] for i in range(6)]
    w_s = [[w_m[i][0] ^ (55 if i < 4 else 0), w_m[i][1], w_m[i][2], w_m[i][3]] for i in range(6)]
    W0, W1 = expand_m(w_m), expand_m(w_s)
    act = [j - 1 for j in range(6, 40, 6) if W1[j - 1] != W0[j - 1]]
    require(act == [29, 35] and xor_w(W1[29], W0[29]) == [55, 0, 0, 0], "9r PGV control")
    print(f"  H17=PASS, f_free=(21/24, 19/24 nonlin), K6=16/16, ranks={ranks}, fp=30B (2^240>2^192), 9r PGV=[29,35] [PASS]")


def main():
    verify_pillar1()
    verify_pillar2()
    verify_pillar3()
    verify_pillar4()
    print("ALL 4 PILLARS VERIFIED EXACTLY.")


if __name__ == "__main__":
    main()
