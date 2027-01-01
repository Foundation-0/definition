# Algebraic matrix, carry-polynomial and derivative identities

This study proves elementary algebraic laws for explicitly defined matrix and polynomial models. The legacy directory and Lean identifiers refer to motivational topics: no geometry of elliptic curves, crystalline cohomology, Hodge structures, Dieudonné modules, motives, shtukas or Tate-conjecture statement is modeled. It provides a standalone Lean 4.37.1 proof module with 159 public theorems and zero external library imports, plus an independent exact-arithmetic Python verifier.

## What the proofs establish

The theorems have the algebraic hypotheses stated in the Lean source; geometry interpretations require independent bridges. No primary upstream source or historical priority has been verified for the attributed results, so no novelty or geometric identification is claimed. Babbage's congruence and Hilbert inverse identities are classical named identities, not claimed new.

### 1. Crystalline Hodge carriers (`CrystallineHodgeCarrier`)

The carrier is four ring elements with determinant one. The lower-left entry `b21` is invariant under the defined `hodgeGauge` transformation, and the model `M_HT` has the specified minor factorization. `b21` is not identified with Serre–Tate parameters, Witt vectors, or a geometric connection; `M_HT` is not identified with a cohomology tensor product.

Under the trace-equality assumption, the algebraic `M_HT` identity is an outer-product collapse. Theorem 1.9 proves that if `p ∤ a`, `p | b1`, `p ∤ b2`, and `b1*a*c2 + a*b2*c3 ≡ 0 (mod p)`, then `p | c3` and `p | (-2*c2*c3)`. If a geometric isogeny or Tate cycle produced such a solution with `p ∤ c3`, it would contradict this; that bridge is assumed, not formalized.

Theorem 1.10 establishes `d * b21_2 = lam^2 * b21_1 (mod p)` under the stated degree and matrix-intertwining hypothesis `Phi_1 S = S Phi_2 (mod p²)`. With unit hypotheses this directly rules out differing divisibility status, making the isotropy argument redundant in that setting. The symmetric-power identities are algebraic model statements; the geometric interpretation is not proved. The curve-labelled numeral examples are Python-side model calculations (`verify_pillar_1`, `kedlaya_mod_p2`); Lean only checks the displayed numerals, not their association with curves.

### 2. Stepanov-Cartier Witt cocycle (`omegaKCleared`)

For any prime `p`, `1 <= k < p`, and polynomial lift `phi_g(x) = x^p + p * g(x)`, the `k`-th Hasse derivative obeys `k * D^[k](phi_g(f)) = p * (k * Omega_k(g; x)) * f'(x^p) (mod p^2)`, where `k * Omega_k(g; x) = k * D^[k] g(x) + (-1)^(k - 1) * x^(p - k)`.

Its non-`g` term matches the Witt-carry series `-S_1(p; x, t)` and satisfies the derivative ladder `D^[k - 1](Omega_1) = k * Omega_k (mod p)`. For every degree-preserving lift (`deg g <= p`), global moments satisfy `sum_{a < p} a^(k - 1) * (k * Omega_k(g; a)) = (-1)^k (mod p)`, so no degree-preserving lift vanishes on all of `F_p`.

### 3. Length-`e` Stepanov tariff, Babbage unit-promotion, and Hilbert determinants

Using signed Stirling numbers of the first kind, `descFact(p * j, m)` truncates modulo `p^e` to degree `< e` in `j`, factoring all Hasse derivatives `0 <= k < p` through `e * A` moments per point. Babbage's congruence `p^2 | (C(n * p, p) - n)` holds for every odd prime `p`, showing why crossing `k = p` re-measures the `t = 1` moment at valuation `p^0`.

The closed-form last column `u^(A + 1)` of `(H^(A + 1))^{-1}` certifies the Hilbert determinant recurrence `det(H^(A)) / det(H^(A + 1)) = (2A + 1) * C(2A, A)^2` and proves that `det(H^(A)) = prod_{j < A} (j!)^3 / (A + j)!` is a unit modulo every prime `p >= 2A`.

### 4. Hilbert-inverse lift and `M = 2A + 1` extinction

The explicit first column `v^(A)` of `(H^(A))^{-1}` satisfies `H^(A) * v^(A) = e_0` with `v_0^(A) = A^2`. For every `A >= 2` and prime `p > 2A`, the linear lift `phi_A*(x) = x^p - (p / A^2) * x` places a nonzero kernel vector in the `A x A` leakage matrix at every point of `F_p`, refuting the naive `<= p - 1` singularity bound.

Evaluating the next derivative row `r = A` (`k = 2A`) on `v^(A)` gives the rational value `(-1)^(A-1) / C(2A,A)`; clearing denominators by `A! * C(2A,A)` gives the integer `(-1)^(A-1) * A!`, nonzero modulo `p > 2A`. That single row ends the rank-drop bonus immediately at `M = 2A + 1`.

## Limits and boundaries

| Boundary | Observation |
|---|---|
| Bare companion matrix `[[a_p, -p], [1, 0]] (mod p^2)` | Depends only on `a_p` in this model; the geometric discrimination interpretation is unproved |
| Naive polynomial Hasse-Witt `[x^(p - 1)] f(x)^((p - 1) / 2) (mod p^2)` | Python finite model comparisons; no general geometric statement |
| Distinct CM fields with equal ordinary `a_p` | Withdrawn as an uncited and unformalized geometric claim |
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
