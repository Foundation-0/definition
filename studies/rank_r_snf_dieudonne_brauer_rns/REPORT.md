# Report: Rank-r p-adic SNF, non-commuting obstructions, Dieudonne Newton-above-Hodge, Brauer/Hilbert quaternion splitting, and divided-power Stepanov obstructions

All results below are certified by `verify_rank_r_snf_dieudonne_brauer_rns.py` (pure Python standard library, `int` and `fractions.Fraction` only: zero float literals, zero `float()` calls, zero bare `assert` statements). Run from this directory:

```sh
python3 -I -B verify_rank_r_snf_dieudonne_brauer_rns.py
python3 -I -O -B verify_rank_r_snf_dieudonne_brauer_rns.py
python3 -I -B -W error verify_rank_r_snf_dieudonne_brauer_rns.py
```

All three modes exit `0`, emit `0 B` on stderr, report `CORE=8/8 PASS` and `TRAPS=8/8 FIRED`, and produce byte-identical stdout.

---

## 1. General rank-r p-adic SNF and non-commuting obstructions (C01, C02, C07, T01, T08)

- **General rank-r determinantal-divisor SNF law (C01).** For any `M` in `Mat_r(Z)` (`r in {2,3,4}`, `p in {2,3,5,7}`), the `Foundation-0/definition` truncated index satisfies `I_n(M) = sum_{i=1}^r min(e_i, n)` where `e_k = d_k - d_{k-1}` and `d_k = min_{|I|=|J|=k} v_p(det M_{I,J})` (`e_k = inf` for singular minors). Cross-checked across 8 matrices (diagonal, non-normal shears, rotation, singular rank-deficient) directly against exhaustive brute-force kernel counts `log_p |ker(M on (Z/p^n Z)^r)|`, confirming `PlaceLattices.truncatedIndex_mono` and `truncatedIndex_sub_le` (`0 <= I_{n+1} - I_n <= r`).
- **Non-commuting composition obstruction (C02, T01, T08).** `CoreBridge.lean` currently uses commutative diagonal actions. Breaking commutativity reveals an exact `r/2`-unit splitting of `truncatedIndex_comp_le`:
  - **Rank 2 (`p = 2, 3, 5, 7`):** `A = diag(p, 1)`, `B = [[0,1],[p,0]]` share identical SNF `[0,1]` (`I_1 = 1`) and identical `det(AB) = det(BA) = -p^2`, yet `SNF(AB) = [1,1]` saturates the **upper bound** `I_1(AB) = I_1(A) + I_1(B) = 2`, while `SNF(BA) = [0,2]` hits the **lower bound** `I_1(BA) = max(I_1(A), I_1(B)) = 1` (T01).
  - **Rank 3 (`p = 3, 5`):** `SNF(AB) = [1,1,1]` (`I_1 = 3`) vs `SNF(BA) = [0,1,2]` (`I_1 = 2`).
  - **Rank 4 (`p = 3, 5`):** `SNF(AB) = [1,1,1,1]` (`I_1 = 4`, kernel `p^4 = 625` at `p = 5`) vs `SNF(BA) = [0,0,2,2]` (`I_1 = 2`, kernel `p^2 = 25`), doubling the depth-1 index gap to `+2` (25x kernel ratio, T08).
- **Coupling to `AdelicSlope.presentation_gap` (C07).** Assigning inputs `(AB, AB)` vs outputs `(BA, BA)` produces `presentation_gap(n=1) = -2 < 0` purely from non-commutativity despite identical factor SNFs and determinants, restoring `presentation_gap(n=2) = 0` at saturation depth 2.

## 2. Finite-truncated Dieudonne modules and Mazur Newton-above-Hodge convexity (C03, C07, T02, T03)

- **Exact Mazur convexity and F-V duality (C03).** On 6 explicit rank-2,3,4 finite Dieudonne modules `(M, F, V)` over `Z` (and `Z/p^k Z`) satisfying `FV = VF = p I_r`:
  1. `r = 2` ordinary (`p = 5`): `H = [0,0,1]`, `N = [0,0,1]` (gap `0`).
  2. `r = 2` supersingular (`p = 5`, `F = [[0,-5],[1,0]]`): `H = [0,0,1]`, `N = [0,1/2,1]` (strict gap `+1/2`).
  3. `r = 3` slope `1/3` (`p = 5`): `H = [0,0,0,1]`, `N = [0,1/3,2/3,1]`.
  4. `r = 4` slope `1/4` (`p = 5`): `H = [0,0,0,0,1]`, `N = [0,1/4,1/2,3/4,1]`.
  5. `r = 4` superspecial (`p = 7`): `H = [0,0,0,1,2]`, `N = [0,1/2,1,3/2,2]`.
  6. `r = 4` mixed slopes `(0, 1/2, 1/2, 1)` (`p = 5`): `H = [0,0,0,1,2]`, `N = [0,0,1/2,1,2]` (touches Hodge at break points `k = 1, 3`, strict gap `+1/2` at `k = 2`).

  Every module satisfies `N(F) >= H(F)` with exact matching endpoints `N_r = H_r = I_1(F)` and exact Dieudonne duality `SNF(V) = [1 - h_r, ..., 1 - h_1]`.
- **Katz iteration signature (C03, C07).** On `r = 2` supersingular `F_ss` vs ordinary `F_ord`, both share `I_1 = 1` and `H = [0,0,1]`, yet their squares separate cleanly at depth 1: `I_1(F_ss^2) = 2 > 1 = I_1(F_ord^2)`, with normalized Hodge `(1/2) H(F_ss^2) = [0, 1/2, 1] = N(F_ss)`.
- **Adversarial traps (T02, T03).** Naive diagonal valuation on `F = [[0,-5],[1,0]]` gives `[+inf, +inf]` above `N_1 = 1/2` (T02); non-integral `diag(1/5, 5)` drops `v_5(tr) = -1 < 0` below integral Hodge (T03).

## 3. Brauer-group / Hilbert-reciprocity bridge to quaternion RNS (C04, C05, C08, T04-T06)

- **Why quaternion RNS beats Gaussian RNS (C04, C08, T04).** Across all 25 odd primes `3 <= p <= 101`:
  - **Gaussian `Z[i]/(p)`** splits `= F_p x F_p` (verified via explicit orthogonal idempotents `e_+- = (1 +- r i)/2`) on only **12/25 (48%)** of odd primes (`p = 1 mod 4`), remaining an inert field `F_{p^2}` on **13/25** (`p = 3 mod 4`) including the RNS prime **`p = 263`** (T04).
  - **Hamilton quaternion `H(Z)/(p)`** splits `= M_2(F_p)` on **all 25/25 (100%)** odd primes `<= 101` **and** at **`p = 263`**, via an explicit realization `I = [[0,-1],[1,0]]`, `J = [[x,-y],[-y,-x]]` with `x^2 + y^2 = -1 (mod p)` (full multiplication table, basis independence, and rank-1 idempotents verified). The exact algebraic engine is **Wedderburn's little theorem (`Br(F_p) = 0`)** plus **Hilbert reciprocity (`prod_v (-1,-1)_v = +1`)**, which also explains why `Q_8` fails to embed in `M_2(Q)` (Schur index `m_Q = 2`) yet embeds into `SL_2(F_p)` for every odd `p in {3,5,7,11,13}` (C08).
- **General definite quaternion orders `(-a,-b)_Q` (C05, T05, T06).** Exact Hilbert symbols certify odd finite ramification count (matching the infinite place for even total `|Ram|`, `prod_v = +1`) across 5 definite algebras:
  - `(-1,-1)` Hamilton: `Ram_fin = [2]` (25/25 odd unramified splits; mod-16 descent proves the `Q_2` division ring, T05).
  - `(-1,-3)` Eisenstein: `Ram_fin = [3]` (24/24 splits; unramified at `p = 2` with explicit 2-adic Hensel zero-divisor `5^2 + 2^2 + 3*1^2 = 32 = 0 mod 32`; mod-3 anisotropy proves the `Q_3` division ring).
  - `(-2,-5)`: `Ram_fin = [5]` (24/24 splits; mod-5 division anisotropy).
  - `(-1,-7)`: `Ram_fin = [7]` (24/24 splits; mod-7 division anisotropy).
  - `(-3,-10)`: **`Ram_fin = [2,3,5]`** (3 finite primes, odd count matching the infinite place, total 4 even; 23/23 unramified splits for `7 <= p <= 101`; mod-16 at `p = 2` and mod-3/mod-5 anisotropy prove the division ring at all 3 ramified primes; T06 confirms flipping any single finite place breaks `prod_v = +1`).

## 4. Stepanov Hasse-Schmidt, divided-power envelope `D_p(x)`, and the Cayley mirror (C06, T07)

- **Divided-power valuation unification (C06, T07).** Verified exact Legendre formula `v_p(n!) = (n - s_p(n))/(p - 1)` (200/200 checks across `p in {2,3,5,7}`, `n = 1..50`) and exact divided-power multiplication `x^[a] x^[b] = C(a+b, a) x^[a+b]` (169/169 checks).
- **One `n!` denominator governs three seemingly separate phenomena:**
  1. The ordinary derivative `d^k/dx^k (x^k) = k!` acquires `v_p >= 1` at exact `k = p`, forcing Stepanov to use divided-power Hasse-Schmidt `D^(k)` (`v_p(D^(k)(X^p)) >= 1` for `1 <= k < p`, `0` at `k = p`), fixing the exact Stepanov Frobenius radius `p`.
  2. Unit divided powers `1/n!` in `D_p(x)` first acquire negative valuation (`v_p = -1`) at exact `n = p` (T07), setting the crystalline convergence slope `v_p(x) > 1/(p - 1)`.
  3. The Cayley tree-function Taylor coefficient `[x^n]W(x) = (-n)^{n-1}/n!` (while `W^(n)(0) = (-n)^{n-1}` has `v_p >= 0` always) breaks `Z_(p)`-integrality at exact `n = p + 1` (`v_p = -1`) for all `p in {2,3,5,7}`.

## 5. Verification receipt

- Core checks: `C01`..`C08` all PASS (`8/8`).
- Adversarial traps: `T01`..`T08` all FIRED (`8/8`).
- Three invocation modes (`-I -B`, `-I -O -B`, `-I -B -W error`): exit `0`, `0 B` stderr, byte-identical stdout with SHA-256:

```text
7fd69b45dced0416ba2bb0625dbca4ca966d6142384f594dd08e42d8db9275b2
```

## 6. Scope limits

Every check is a finite exact-arithmetic witness over the explicitly enumerated matrices, primes, and depth bounds. Nothing here extends the Lean modules, constructs general Rees pairings, or proves unrestricted global theorems; the non-commuting and Newton-above-Hodge phenomena are certified only on the listed examples.
