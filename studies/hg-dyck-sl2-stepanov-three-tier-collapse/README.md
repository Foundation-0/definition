# Dyck height laws, local Weil blindness, and three-tier positivity collapse

This study contains 138 standalone pure-`Init` Lean 4.37.1 theorems and an exact Python verifier with six mutation traps. It covers bounded-height Dyck path laws for 12-slot lattices, local-versus-global elliptic Frobenius traces, and a three-tier positivity collapse across `F_p`, `Q_l`, and finite torsion pairings. Every theorem compiles with zero Mathlib, `Std`, `sorry`, `native_decide`, or `ofReduceBool`.

## Scope and results

### Base arithmetic and valuation layer (25 theorems)

Lean proves exact integer square and power identities, a `RatQ` equivalence relation, a fuel-bounded `p`-adic valuation `vpNat` with exact power divisibility, factorial divisibility `p | g!` for `1 <= p <= g`, binomial identities, and Catalan values `C_2..C_7 = 2, 5, 14, 42, 132, 429`.

### Part 1: General-m Dyck height law and m = 6 pole absorption (39 theorems)

For all `m`, Lean proves `D(m, 1) = 1`, `D(m, 2) = 2^(m - 1)`, and `D(m, 3) = F_{2m - 1}` (odd Fibonacci numbers), with telescoping jump sums `a_{m, k} = D(m, m - k) - D(m, m - k - 1)`. Lean also proves conformal weight-`m` vanishing (`a_{m, >= m} = 0`) and the bipartition exponent cap `(j - 1) + (m - j - 1) = m - 2`.

Lean proves the star lattice lower bound (`p | cTop`, forcing `H_p / Pi_p` onto `Z / pZ` for all `m >= 2`), the gap `4m - 10 < 2^(m - 1) - 1` for all `m >= 4`, `m = 6` transversality (`130 + 130 -> 131`, cap `129`), and the reduction of general-`m` codimension `1` to spanning the `(2^(m - 1) - 1)`-dimensional level-2 layer.

Kernel checks match Kreweras reflection sums to `D(m, h)` for `m = 2..7`, verify jump profiles through `[1, 11, 52, 132, 169, 63, 1]`, and validate strict and degenerate 12-leaf Bruhat-Tits trees plus `m = 2` star level-1 vanishing. Exact Python checks full `C_6 = 132` saturations, `2^8` and `2^6` pole absorption, `H_p / Pi_p = Z / pZ`, `alpha_{nu_5}` closure, and both collapses.

### Part 2: Local Weil blindness and finite-field witnesses (40 theorems)

Lean checks `a_p^2 <= 4p` on all 41 good pairs across eight Weierstrass curves (conductors 11, 14, 15, 17, 19, 27, 32, 37) and primes `p in {2, 3, 5, 7, 11, 13}`. Universal theorems prove off-line shifts `aFake = a + k * p^e` (`aFake^2 > 4p`) preserve mod-`p^e` traces, Newton valuations, degree-`p` Honda integrality, and degree-9 `[3]_{F_a}` integrality via `3 | (a^2 - 3 - a^4)`.

For formal differentials `b_n`, Lean proves universal supersingular half-precision and CM even-level blindness whenever `p^(2m) | b_{p^{2m-1}}`. Explicit certificates check Atkin-Swinnerton-Dyer congruences at `p = 2, 3, 5`.

On the global side, Lean proves the Bombieri-Stepanov pigeonhole bound `N_aff * q_0 <= B` and checks `F_5` auxiliary polynomials vanishing on `34/34` `F_25`-points of `11a1` and `31/31` of `32a1`. It also proves the Fermat-quotient product rule and checks the finite-prime Witt-carry 2-cocycle across `p in {3, 5, 7, 11, 13}`.

### Part 3: Hodge-index unification and three-tier collapse (34 theorems)

Lean proves symbolically for all integers `p, a` that `det G_4(p, a) = -(4p - a^2)` on `E x E` and that negative definiteness on the orthogonal complement is equivalent to `a^2 < 4p`. Feeding the off-line Honda-integral trace `a = 8` at `p = 3` yields `det = +52` and a positive vector `(4, -1)` of norm `+26`.

Lean proves negative definiteness of the rank-5 supersingular complement `diag(-2, -2, -2, -6, -6)` and positive definiteness of `E_6` via a 60x integer sum-of-squares identity. It also checks the split genus-2 Jacobian `y^2 = (x^2 - 1)(x^2 - 4)(x^2 - 9)` across `p in {7, 11, 13, 17, 19}`, all 27 lines with 10-regular incidence on the cubic surface, and the Tier-1 mod-3 radical collapse (`K_X in E_6(-1) mod 3`).

For Tier 2, Lean proves odd-prime Hensel and 2-adic `sqrt(-7)` lifts, with twelve `Z_l`-isotropic witnesses (`l in {2, 3, 5, 7, 11, 13}`) in `E_6(-1)` and the rank-5 supersingular lattice. For Tier 3, Lean proves universal finite alternating skew-adjoint annihilation and checks three sharpness cases (order-9 flip, order-9 rank-2 kernel, and order-2 char-2 pairing).

## Files

| File | Lines | Role |
| --- | ---: | --- |
| `HgDyckSl2StepanovThreeTierCore.lean` | 1,870 | 138 public pure-`Init` Lean 4.37.1 theorems |
| `check_axioms.lean` | 141 | `#print axioms` check for every public theorem |
| `verify_hg_dyck_sl2_stepanov_three_tier.py` | 1,254 | Stdlib `int`/`Fraction` verifier + 6 mutation traps (0 floats, 0 asserts) |
| `SHA256SUMS.txt` | 4 | SHA-256 manifest for the study files |

## Verification

Run the Lean 4.37.1 compiler, fresh kernel checker, axiom check, three-mode Python verifier, and manifest check from this directory:

```bash
mkdir -p /tmp/hg_dyck_olean
lean -DwarningAsError=true -M 2048 -j 1 \
  -o /tmp/hg_dyck_olean/HgDyckSl2StepanovThreeTierCore.olean \
  HgDyckSl2StepanovThreeTierCore.lean
LEAN_PATH=/tmp/hg_dyck_olean leanchecker --fresh HgDyckSl2StepanovThreeTierCore
LEAN_PATH=/tmp/hg_dyck_olean lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -rf /tmp/hg_dyck_olean

python3 -I -B verify_hg_dyck_sl2_stepanov_three_tier.py
python3 -I -O -B verify_hg_dyck_sl2_stepanov_three_tier.py
python3 -I -B -W error verify_hg_dyck_sl2_stepanov_three_tier.py
sha256sum -c SHA256SUMS.txt
```

## Audit summary

| Check | Result |
| --- | --- |
| Lean 4.37.1 build | `-DwarningAsError=true` exit 0, `leanchecker --fresh` exit 0, zero Mathlib / `Std` / `sorry` / `native_decide` / `ofReduceBool` |
| Axioms (`138/138`) | 53 zero-axiom, 7 `[propext]`, 10 `[propext, Classical.choice]`, 68 `[propext, Classical.choice, Quot.sound]`, 0 forbidden |
| Uncached axiom audit (author-reported; tool not bundled) | 621 roots, 2,829 exact / 2,921 hardened nodes (`--all --compare-lean-cache --fail-on-cache-bug`), `0/0/0` violations |
| Python verifier (3 modes) | Byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error` (5,082 B, SHA-256 `2bc97339be3ae4fbd2654cb810dce83d6a89d03356e7159406c12b77a61e11a9`, payload `7b91c316085a159a6cd5f3b3203627efedef064c7a436a54bec670cadb119e07`, 6/6 mutation traps caught, 0 stderr, 0 `__pycache__`) |
