# Motivic Witt-Carry, Crystalline Hodge Carriers, and Stepanov-Cartier Lifts

This study proves exact algebraic laws for crystalline Hodge-Frobenius splitting on elliptic curves and Witt-vector lifts of Stepanov's derivative method. It provides a standalone Lean 4.37.1 proof module with 159 public theorems and zero external library imports, plus an independent exact-arithmetic Python verifier.

## What the proofs establish

All four results are proved universally over arbitrary commutative rings, primes `p`, and degree parameters `A`.

### 1. Crystalline Hodge carriers (`CrystallineHodgeCarrier`)

For a `2 x 2` crystalline Frobenius matrix modulo `p^2` preserving the Hodge line `F^1`, the off-diagonal curvature `b21 (mod p)` stays unchanged under every Hodge-preserving basis change. On tensor products `H^1(E_1) x H^1(E_2)`, all three `2 x 2` minors of the Hodge-Tate matrix `M_HT` factor through `a_2 - a_1`.

At any ordinary trace collision `a_1 = a_2 (mod p)`, `M_HT` collapses to a rank-1 outer product whose kernel vector has symplectic self-intersection `2 * b21_1 * b21_2`. When `b21_1 = 0` and `b21_2 != 0 (mod p)`, every Hodge-Tate class is isotropic, ruling out any prime-to-`p` isogeny at that single prime.

For any prime-to-`p` isogeny of degree `d`, curvature scales as `d * b21_2 = lam^2 * b21_1 (mod p)`. On `Sym^2`, an ordinary eigenvalue `+p` survives in `F^1` if and only if `b21 = 0 (mod p)`, while at odd supersingular primes `+p` vanishes and `-p` survives.

### 2. Stepanov-Cartier Witt cocycle (`omegaKCleared`)

For any prime `p`, `1 <= k < p`, and polynomial lift `phi_g(x) = x^p + p * g(x)`, the `k`-th Hasse derivative obeys `k * D^[k](phi_g(f)) = p * (k * Omega_k(g; x)) * f'(x^p) (mod p^2)`, where `k * Omega_k(g; x) = k * D^[k] g(x) + (-1)^(k - 1) * x^(p - k)`.

Its non-`g` term matches the Witt-carry series `-S_1(p; x, t)` and satisfies the derivative ladder `D^[k - 1](Omega_1) = k * Omega_k (mod p)`. For every degree-preserving lift (`deg g <= p`), global moments satisfy `sum_{a < p} a^(k - 1) * (k * Omega_k(g; a)) = (-1)^k (mod p)`, so no degree-preserving lift vanishes on all of `F_p`.

### 3. Length-`e` Stepanov tariff, Babbage unit-promotion, and Hilbert determinants

Using signed Stirling numbers of the first kind, `descFact(p * j, m)` truncates modulo `p^e` to degree `< e` in `j`, factoring all Hasse derivatives `0 <= k < p` through `e * A` moments per point. Babbage's congruence `p^2 | (C(n * p, p) - n)` holds for every odd prime `p`, showing why crossing `k = p` re-measures the `t = 1` moment at valuation `p^0`.

The closed-form last column `u^(A + 1)` of `(H^(A + 1))^{-1}` certifies the Hilbert determinant recurrence `det(H^(A)) / det(H^(A + 1)) = (2A + 1) * C(2A, A)^2` and proves that `det(H^(A)) = prod_{j < A} (j!)^3 / (A + j)!` is a unit modulo every prime `p >= 2A`.

### 4. Hilbert-inverse lift and `M = 2A + 1` extinction

The explicit first column `v^(A)` of `(H^(A))^{-1}` satisfies `H^(A) * v^(A) = e_0` with `v_0^(A) = A^2`. For every `A >= 2` and prime `p > 2A`, the linear lift `phi_A*(x) = x^p - (p / A^2) * x` places a nonzero kernel vector in the `A x A` leakage matrix at every point of `F_p`, refuting the naive `<= p - 1` singularity bound.

Evaluating the next derivative row `r = A` (`k = 2A`) on `v^(A)` produces `(-1)^(A - 1) * A! != 0 (mod p)`. That single row ends the rank-drop bonus immediately at `M = 2A + 1`.

## Limits and boundaries

| Boundary | Observation |
|---|---|
| Bare companion matrix `[[a_p, -p], [1, 0]] (mod p^2)` | Depends only on `a_p`; cannot separate CM from non-CM curves or algebraic from transcendental cycles |
| Naive polynomial Hasse-Witt `[x^(p - 1)] f(x)^((p - 1) / 2) (mod p^2)` | Not gauge-invariant; differs from the unit root `u_p` on CM ordinary primes |
| Distinct CM fields with equal ordinary `a_p` | Both curves are canonical lifts at `p`, hence locally `Z_p`-isogenous; single-prime invariants cannot separate them |
| Global theorems | Does not prove unconditional global isogeny theorems or full Diophantine height bounds over `Spec Z` |

## Files

| File | Purpose |
|---|---|
| `MotivicWittHodgeShtukaCore.lean` | Standalone Lean 4.37.1 module (159 public theorems, 184 total, pure `Init`) |
| `check_axioms.lean` | Explicit `#print axioms` audit script covering all 159 public theorems |
| `verify_motivic_witt_hodge_shtuka.py` | Independent exact-arithmetic Python verifier (`int` and `Fraction` only) |
| `SHA256SUMS.txt` | SHA-256 digests for all files in this study |

## Reproduce the Lean verification

Requires Lean 4.37.1 and `leanchecker`. Compile into a temporary directory so no `.olean` artifacts remain in the repository.

```sh
mkdir -p /tmp/motivic_witt_check
lean -DwarningAsError=true -M 2048 -j 1 \
  -o /tmp/motivic_witt_check/MotivicWittHodgeShtukaCore.olean \
  MotivicWittHodgeShtukaCore.lean
LEAN_PATH=/tmp/motivic_witt_check leanchecker --fresh MotivicWittHodgeShtukaCore
LEAN_PATH=/tmp/motivic_witt_check lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -rf /tmp/motivic_witt_check
```

All commands exit with status 0, zero warnings, and zero non-standard axioms.

## Reproduce the Python verification

Requires Python 3 (standard library only).

```sh
python3 -I -B verify_motivic_witt_hodge_shtuka.py
python3 -I -O -B verify_motivic_witt_hodge_shtuka.py
python3 -I -B -W error verify_motivic_witt_hodge_shtuka.py
sha256sum -c SHA256SUMS.txt
```

All three Python modes exit with status 0 and produce byte-identical output ending in `ALL_VERIFICATIONS_PASSED`.
