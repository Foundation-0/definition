# Exact R_abs Hopf-Witt x All-m Rosati-Selberg Hankel x A_4/Vogel Quartic Wall Convergence

Standalone exact-algebra study verifying three converging pillars with a pure-stdlib
integer/`Fraction` verifier (`verify_rabs_rosati_selberg_vogel.py`): **8/8 checks PASS,
8/8 adversarial traps FIRED, 0 float literals, 0 bare `assert`s, 0 non-stdlib imports**.
All arithmetic is exact over `Z` and `Q`; the verifier is deterministic and byte-identical
across interpreter modes. Running it writes `results.json` next to the script, so it works
from the repository root or from this folder with zero external dependencies.

## Reproduction

```sh
# from the repository root (or cd into this folder; paths are self-locating)
python3 -I -B studies/rabs_rosati_selberg_vogel_convergence/verify_rabs_rosati_selberg_vogel.py
python3 -I -O -B studies/rabs_rosati_selberg_vogel_convergence/verify_rabs_rosati_selberg_vogel.py
python3 -I -B -W error studies/rabs_rosati_selberg_vogel_convergence/verify_rabs_rosati_selberg_vogel.py
```

Each run prints the 8 checks `C01..C08` and 8 traps `T01..T08` and regenerates
`results.json` in this directory.

### Verification receipts (3-mode gate)

| Mode | Exit | stderr | stdout SHA-256 |
|---|---|---|---|
| `python3 -I -B` | 0 | 0 B | `2971a500ac03a72ac0c67b9ba579ae8333f8497de3054fbaf954bf4c4d18633a` |
| `python3 -I -O -B` | 0 | 0 B | `2971a500ac03a72ac0c67b9ba579ae8333f8497de3054fbaf954bf4c4d18633a` |
| `python3 -I -B -W error` | 0 | 0 B | `2971a500ac03a72ac0c67b9ba579ae8333f8497de3054fbaf954bf4c4d18633a` |

- Core summary: `8/8 PASS`; trap summary: `8/8 FIRED`; verdict `VERIFIED`.
- Payload SHA-256 (first 12 hex): `7853141ba715` (recorded in `results.json`).
- AST audit of the verifier: `0` `ast.Assert` nodes, `0` float literals, `0` `float()`
  calls, imports limited to `fractions`, `hashlib`, `json`, `os`, `sys`.

## Pillar 1: Art. #13 Absolute Ekedahl Equivalence `R_abs` x Big-Witt/Dieudonne

Source: `arXiv:2612.50916v1`, Art. #13 (Yuanning Zhang, *Absolute Ekedahl equivalence*,
Thm C, Ex. 4, Cor. 14), crossed with truncated big-Witt/Dieudonne ring theory.

- **Ghost-map exactness on `W_4(Z_p)` (`C01`, `T02`):** for `p in {2,3,5,7}` the exact
  ghost map `w_k = sum_i p^i a_i^(p^(k-i))` inverts over the integers (ring closure of
  sum and product), Frobenius drops `w_0`, Verschiebung shifts, and `FV = p` holds
  identically. Yet Art. #13 Ex. 4 separation is real: `V(1) = (0,1,0,0)` has ghost
  `(0,p,p,p) != (p,p,p,p) = p*1`, so the naive `F_p` identity `V(1) = p` fails in
  ghost coordinate 0 for every `p` (`T02`).
- **Exact torsion proof (`C01`):** from `dF = pFd` and `Vd = pdV` alone,
  `p^i [d, V^i F^i] = (p^i d V^i) F^i - V^i (p^i F^i d) = V^i d F^i - V^i d F^i = 0`,
  certifying exact `Z/p^i` additive order of `dV^i(1) = [d, V^i F^i]` (verified as exact
  matrix identities for `p in {3,5,7,11,13}`, `i = 1..5`, and orders
  `2,4,8,16 / 3,9,27,81 / 5,25,125,625`).
- **Unique `p = 2` faithful `4x4` Hopf realization (`C01`, `T01`):** associativity
  `(dF)V = d(FV)` forces `p*eta = 0`; combined with `2*eta = 0` this kills the Hopf
  class `eta` for every odd prime (verified `p = 3..13` on `2x2` integer matrices;
  `T01` traps the `p = 3` collapse `3*eta = eta != 0`). At `p = 2` there is an explicit
  faithful `4x4` matrix realization over `F_2[eta]/(eta^2)` on basis
  `{1, d(1), V(1), dV(1)}` matching the Cor. 14 square-zero ideal `pi_{>0} R_abs`:
  `FV = dF = Vd = 0`, `FdV(b_0) = d(b_0) + eta*b_0`, `d^2 = eta*d != 0`, `d^3 = 0`.
- **Art. #9 `TC(BP)` collapse bounds (`C02`, `T03`):** the motivic vanishing curve
  `w_a = (p^a - p)/(p - 1)` and Adams `psi^ell` sparsity `r == 1 (mod 2(p-1))`
  (verified via exact primitive roots for `p = 3,5,7,11,13`) give the sharp uniform
  `E_2`-collapse stem bounds `s_{2p} - 1 = 2(p^(2p) - p)/(p - 1) - 2p - 1`:
  **23** (`p=2`), **719** (`p=3`), **4,882,799** (`p=5`), **226,074,357,599** (`p=7`).
  `T03` traps the non-sparse differential: at `p = 5`, `d_3` is killed (`2^1 - 1 = 1`
  is a 5-adic unit) and the first admissible differential is `d_9` (`2^4 - 1 = 0 mod 5`).
- **Art. #10 `BP` window (`C02`):** the `E_n`-`MU`-algebra window
  `max(5, 2p-3) <= n <= 2p+2` is exact for `p = 2,3,5,7,11` (gap 5 for `p >= 5`).
- **Art. #1 Eisenstein `I_{2,1}^E` (`C03`):** exact `Z[omega]` Hermitian arithmetic
  (`omega^2 + omega + 1 = 0`) certifies the order-6 reflection in a norm-1 root and the
  order-2 reflection in a norm-2 root, both preserving the Hermitian norm.
- **Art. #4 Gauss degrees (`C03`):** the moving-block Gauss degrees **(56, 126, 240)**
  are reproduced exactly from Vogel dimensions: `dim E_{7.5} - dim E_7 - 1 = 56`,
  `dim E_7 - 7 = 126`, `dim E_8 - 8 = 240`.
- **Art. #5 BFM counterexamples (`C03`):** every prime `p == -1 (mod 120)` satisfies
  `p == 2 (mod 3)`, guaranteeing a nongeometric Kuznetsov component; the smallest such
  primes are **239, 359, 479, 599**.

## Pillar 2: All-`d`, All-`m` Rosati-Christoffel-Selberg-Jeffreys Hankel Theorem

- **Rosati-Jeffreys bridge (`C04`):** under `x = 4p`, the Jeffreys central-binomial
  moments `B_k = C(2k,k)` map via `(R mu)_k = 4 mu_k - mu_{k+1}` to
  `(R B)_k = 2 C_k`, the Catalan (Sato-Tate) moments, verified exactly for `k = 0..25`.
- **Monic Catalan OPs (`C04`):** `P_0 = 1`, `P_1 = x - 1`,
  `P_{k+1} = (x-2) P_k - P_{k-1}` satisfy exact orthonormality
  `<P_i, P_j>_C = delta_ij` (so `||P_k||^2 = 1`) and the Christoffel evaluation
  `P_k(4) = 2k + 1` for `k = 0..13`.
- **All-`d` Hankel laws (`C04`, direct exact determinants `d = 0..12`):**
  `det H_d(C) = 1`, `det H_d(R C) = 2d + 3`, `det H_d(B) = 2^d`,
  `det H_d(R B) = 2^(d+1)`, `det H_d(R^2 B) = 2^(d+1) (2d+3)`.
- **All-`m` Selberg-Jacobi closed form (`C05`):** for all `m, d >= 0`,

  ```
  det H_d(R^m C) = prod_{j=1}^m [ (j-1)! (2d+2j+1)! / ((2j-1)! (2d+j+1)!) ],
  det H_d(R^m B) = 2^(d+1) * det H_d(R^(m-1) C)   (m >= 1),
  ```

  verified against direct exact Hankel determinants on **all 54 grid points**
  `m = 0..5, d = 0..8`, specializing at `m = 2` to `C(2d+5, 3)` and at `d = 0` to
  `C(2m+1, m)`.
- **Traps (`T04`, `T05`):** the support-leak trap `x_0 = 5 > 4` (i.e. `p_0 = 5/4 > 1`,
  `eps = 1/1000`) keeps `det H_d(C) > 0` and `det H_d(B) > 0` through `d = 0..7` yet
  flips `det H_d(R C) < 0` at `d = 3` and `det H_d(R B) < 0` at `d = 4`; the mis-shifted
  Rosati operator `3 C_k - C_{k+1}` cuts the `[0,4]` support and flips
  `det H_2 = -1 < 0`.

## Pillar 3: Universal `A_4` Annihilator `z_4` and Vogel Plane Casimir Trace Laws

- **Universal annihilator (`C06`, `T06`):** exact birdtrack state-sum contractions plus
  polynomial interpolation prove `z_4 = D_11 - D_12 + (1/2) D_15` satisfies
  `W_{sl_N(V_N)}(z_4) = (N^2-1)[(N^2-1) + 1 - N^2] == 0` for **all** `N`
  (verified `N = 2..7` and symbolically), while
  `W_{so_M(V_M)}(z_4) = (M-1)(M-2)(M+2)/32` for all `M` (verified at 9 points
  `M in {3..8, -2, -4, -6}`), with roots at `M = 1, 2, -2` (catching
  `sp_1 = sl_2` at `M = -2`). Low-rank isomorphisms split sharply:
  `B_2 ~= C_2` gives `so_5(V_5) = +21/8` vs `sp_2(V_4) = -15/8`, and
  `A_3 ~= D_3` gives `so_6(V_6) = +5` vs `sl_4(V_4) = 0`. `T06` traps the un-deframed
  evaluation on `sl_2(V_2)`: raw `W(z_4) = 45/32 != 0`.
- **Universal Vogel plane trace laws (`C07`):** across all **14** Deligne-Vogel points
  `u | 120` (`u >= 3`), plus `A_1`, `G_2`, the classical points
  `{B_2=C_2, A_3=D_3, B_3, C_3}`, and the generic non-Lie point `(-2, 7, 11)`, the
  normalized `S^2(g)` Casimir traces obey three universal dimension-only laws:

  ```
  Tr(C_2)/(2td)    = d + 2
  Tr(C_2^2)/(4t^2 d) = 2d + 9
  Tr(C_2^3)/(8t^3 d) = 4d + 33
  ```

  together with the Deligne master formula `dim g(u) = 30u - 122 + 120/u`, the Mobius
  involution `u -> 4/u`, and `X_2 = d(d-3)/2` at all 14 points.
- **Exhaustive `u | 120` partition (`C08`):** 6 simple Lie algebras
  (`u in {3,4,5,6,8,12}`: `A_2, D_4, F_4, E_6, E_7, E_8`, with the `E_6` palindrome
  `Y_0..5(beta) = [1, 78, 650, 650, 78, 1]`), 1 degree-4 sextonion obstruction
  `E_{7.5}` (`u = 10`, `dim = 190`, `Y_4(beta) = -1045 < 0`), 2 degree-3 impostors
  (`u = 20 -> -30888`, `u = 40 -> -13658435/41`), and 5 degree-2 fractional poles
  (`u in {15, 24, 30, 60, 120}`).
- **Quartic `k = 4` wall (`T07`, `T08`):** the universal trace laws shatter at exactly
  degree 4. `B_3 = so_7` (`(-2,4,3)`) and `C_3 = sp_3` (`(-2,1,5)`) share `dim = 21`
  and identical normalized traces for `k = 1,2,3` (`23, 51, 117`), then split at
  `k = 4`: **34227/125 vs 8793/32**, the same degree-4 wall where `z_4` splits
  `so_7 (+135/16)` vs `sp_3 (-7)`. `T07` traps the impostor `u = 20` (dies at
  `Y_3(beta) = -30888`) and `E_{7.5}` (dies at `Y_4(beta) = -1045`).

## Full 13-article index of `arXiv:2612.50916v1`

Algebraic Geometry (Art. #1-6):

1. P. Engel, *Modular Interpretation of `PU(I_{12,1}^E)\\B^12`* (order-6/order-2
   Eisenstein reflectivity; verified in `C03`).
2. P. Engel & L. Marquand, *Classification of hyperkahler manifolds*
   (`b_2 >= 5` deformation types).
3. *Open problems in algebraic geometry* (7 domains).
4. *Zoo of exotic geometries* (21-dim K3 VHS; `E_7`/`E_8` moving-block Gauss degrees
   **56, 126, 240**; degree-34,425 non-Hecke correspondence on `A_4`; verified in `C03`).
5. K. Kemboi & L. Marquand, *Cubic fourfolds, lines, and Kuznetsov components*
   (disproves the BFM Conjecture via primes `p, q == -1 (mod 120) => p == 2 (mod 3)`;
   sharp FM-birational rank threshold `rk A(X) >= 13`; verified in `C03`).
6. A. Perry & S. Schreieder, *Resolution of singularities in large characteristic*
   (Jung presentations).

Algebraic Topology (Art. #7-13):

7. J. Buchanan, *Algebraic cobordism and the Lazard ring*
   (`Omega^*(X) ~= MGL^{2*,*}(X)`).
8. Devalapurkar-Hahn-Lee-Yuan, *Descendability of `L_{T(2)}K(L_{K(1)}S)`*.
9. Devalapurkar-Hahn-Lee-Yuan, *Motivic spectral sequence for `TC(BP)`* (vanishing curve
   `w_a = (p^a-p)/(p-1)`; Adams `psi^ell` sparsity `r == 1 (mod 2(p-1))`; exact collapse
   bounds **23, 719, 4,882,799, 226,074,357,599** at `p = 2,3,5,7`; verified in `C02`).
10. D. J. Lee, *Higher commutativity of `BP`* (`E_{max(5,2p-3)}` to `E_{2p+2}`
    `MU`-algebra window; verified in `C02`).
11. C. Li, *The Homotopy Index*.
12. S. Munoz-Echaniz, *Short proof of convergence of embedding calculus*.
13. Y. Zhang, *Absolute Ekedahl equivalence*
    (`D_qc(Z_p^Syn) ~= D_gr(R_abs)`; Ex. 4 torsion and Cor. 14 square-zero ideal
    verified in `C01`).

## Files

- `verify_rabs_rosati_selberg_vogel.py` - exact stdlib-only verifier (checks `C01..C08`,
  traps `T01..T08`); writes `results.json` next to itself on every run.
- `results.json` - canonical machine-readable payload of the latest run
  (payload SHA-256/12 `7853141ba715`).
- `README.md` - this exposition.
