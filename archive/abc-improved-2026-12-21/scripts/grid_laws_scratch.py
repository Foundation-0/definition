"""Test the grid laws posted on definiton#7 (21:58) with the independent code."""
import sys, time
import pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_auxiliary_rank as V

def L0(p, m, D):
    return -(-(D * p**m * (p - 2)) // (p - 1))

t0 = time.time()
# 0. p = 2 and p = 3: the fast route against the general one.
for p in (2, 3):
    for D in range(1, 5):
        for M in range(D, D + 3):
            g = V.general_solution_space(p, 1, D, M)
            f = V.fast_nullity_m1(p, D, M)
            assert (g[0], g[1], g[2]) == f, (p, D, M, g, f)
print("fast route = general route for p = 2, 3, D <= 4, M <= D + 2", round(time.time() - t0, 1))

viol, cases, tight = [], 0, 0
excess = {}
p3 = []
p2 = []
for p in (2, 3, 5, 7, 11, 13, 17):
    for D in range(1, 13):
        for M in range(D, 2 * D + 1):
            if p >= 11 and M > D + 6:
                continue
            N, ker0, kerJ = V.fast_nullity_m1(p, D, M)
            cases += 1
            bound = max(0, ker0 - L0(p, 1, D))
            if kerJ > bound:
                viol.append((p, D, M, N, ker0, kerJ, L0(p, 1, D)))
            if kerJ == bound:
                tight += 1
            if p == 2 and kerJ != ker0:
                p2.append((D, M, ker0, kerJ))
            if p == 3:
                pred = 2 * ker0 - N + (M - D)
                if pred != kerJ:
                    p3.append((D, M, N, ker0, kerJ, pred))
            if p > D + 1:
                al, co = V.count_m1(p, D, M)
                assert al == ker0
                c = al - co
                e = kerJ - max(c, 0)
                excess.setdefault(e, []).append((p, D, M))
    print("p =", p, "done", round(time.time() - t0, 1), flush=True)
print("cases", cases, "violations of kerJ <= max(0, ker0 - L0):", len(viol), "tight:", tight)
for v in viol[:40]:
    print("  viol (p, D, M, N, ker0, kerJ, L0) =", v)
print("p = 2 failures of kerJ = ker0:", p2[:10], len(p2))
print("p = 3 failures of kerJ = 2 ker0 - N + (M - D):", len(p3))
for v in p3[:30]:
    print("  (D, M, N, ker0, kerJ, predicted) =", v)
print("excess of kerJ over max(count, 0), p > D + 1:", {e: len(v) for e, v in sorted(excess.items())})
for e, v in sorted(excess.items()):
    if e != 0:
        print("  excess", e, v[:12])
for p in (3, 5, 7, 11, 13, 17):
    print("p", p, "D=1,M=2:", V.fast_nullity_m1(p, 1, 2), "D=2,M=3:", V.fast_nullity_m1(p, 2, 3), "D=3,M=4:", V.fast_nullity_m1(p, 3, 4))
