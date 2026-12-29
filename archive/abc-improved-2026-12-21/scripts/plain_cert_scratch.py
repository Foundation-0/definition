import sys
import pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_auxiliary_rank as V

def crude(p, D, j):
    M = D + j
    unknowns = sum(1 for b in range(M + 1) for a in range(p * M + 1)
                   if a + p * b <= M * p and a + 2 * p * b <= (M + D) * p)
    conditions = sum(1 for b in range(D) for a in range(p * D) if a + p * b < D * p)
    return unknowns, conditions

for p in (2, 3, 5, 7, 11):
    for D in range(1, 13):
        for j in range(0, D + 1):
            u, c = crude(p, D, j)
            assert 2 * (u - 2 * c) == p * V.count_slope_m1(D, j) + 2 * ((D + 1) + j // 2), (p, D, j)
for p in (2, 3, 5, 7, 11, 13):
    assert crude(p, 24, 11) == (600 * p + 30, 300 * p)
print("crude count identity ok")

def certificate(D, j):
    r = max(1, -(-(96 * (D + j) + 4) // (D - 2 * j)))
    assert (r * j + 48 * (D + j) + 2) * 2 <= r * D < ((r - 1) * j + 48 * (D + j) + 2) * 2 + D or r == 1
    n = (64 * (r + 1 + D + j) - 1).bit_length()
    prod = n * 9 * 211815584 * (25 * 160 * r * 2)
    return r, n, (prod - 1).bit_length()

best = {}
first = None
for D in range(1, 400):
    for j in range(0, (D + 1) // 2):
        if 2 * j < D and V.count_slope_m1(D, j) >= 0:
            if first is None:
                first = (D, j, certificate(D, j))
            r, n, e = certificate(D, j)
            best.setdefault(e, []).append((D, j, r, n))
print("least feasible:", first)
print("exponents:", {e: len(v) for e, v in sorted(best.items())})
print("least D with the least exponent:", min(best), sorted(best[min(best)])[:5])
