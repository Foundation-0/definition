# Chiral CFI Cohomology, Redei-16 Cliff, and the Complete C_1..S_10 Galois Hecke Tower

A single standalone exact-arithmetic verifier, `verify_chiral_cfi_cohomology_redei16_s9_s10_tower.py`, proves three independent pillars of results using only Python `int` and `Fraction` arithmetic: zero floating point, zero bare `assert` statements, zero custom axioms. `results.json` records the full machine-readable evidence for every check.

## Pillar 1: Chiral Compact-CFI Cohomology

**Closed-form base-mixing automorphism on the infinite twin-free blow-up cycle family.**
On `C_n[I_2]` for `n = 3..7` (48 to 112 vertices, zero twins), the involution
`phi: (i; a, p, x_L0, x_R0) -> (i; p, a, x_L0, x_R0)` satisfies `phi^2 = id` and lies in
`Aut(CFI^0)` for all 5/5 family members, yet lies in `Aut(CFI^1)` for 0/5: the `H^1(G, F_2)`
twist cocycle `(1+a_0)(1+b_1)` transforms under `phi` into the gadget-parity defect
`(1+p_0)(1+p_1)`, which is not a coboundary. Chiral flips are certified on `C_3[I_2]` (`k=2`),
`C_4[I_2] = K_{4,4}` (`k=2,3`), and `C_5[I_2]` (`k=3` on `[0,8,32]`: `0->1` blind even with
individualization `I`, while `1->0` separates bare).

**Exact chiral separation gap Delta = 4 - 2 = 2 on K_{4,4}.**
An explicit 10-generator subgroup of `Aut(A_0, 0)` partitions all 249,984 ordered `k=3`
triples into 13 unordered (26 ordered) orbits, and all 26 are blind `0->1` against `A_1`
even with `I`. Bare separation appears exactly at `k=4` via `A_0[0,1,2,8]` (4-way
intersection `2` vs `{0,4}` on every `A_1` gadget-0 quad, separating all 120 ordered quads),
while `A_1(0,8)` separates all 63 pairs in `A_0` at `k=2` bare. So `k*_{0->1} = 4` and
`k*_{1->0} = 2` exactly.

**Sharp d = 4 regular false-twin uniqueness law, the 0-twin cube Q_3, and universal SUBDIV.**
For regular twin-free false-twin compact-CFI structures with `c = d`, common-neighbor counts
`(d-2k)2^(D-2)` vs `(d/2)2^(D-2)` force `4 | d`, and `d-2 > d/2` kills all `d >= 6`
(`K_{2,2,2,2}` at 256 vertices: `{0,32,64}` vs `{48}`, zero overlap; Reed-Muller uniqueness
`m+1 = 2^m - 1` iff `m = 2`, which explains `K_{4,4}`). Dropping false twins entirely, the
cubic cube `Q_3` (32 vertices, `d=3`, zero base false twins) still flips chirally at
distance-2 pair `(0,12)`: `0->1` blind `C^3` `92 == 92` vs `1->0` separating bare `89 != 97`.
Finally, the universal subdivision theorem: for every connected simple `G` with
`min_deg >= 3`, `2^(d-1) > d` gives `|V_base| > |V_edge|`, which strictly fixes the
bipartition sides, and 2-hop edge-twin recovery reconstructs all `|E|` edges and all `|V|`
base gadgets (8/8 graphs), annihilating every base-mixing automorphism and restoring the
symmetric law `k*_{0->1} == k*_{1->0}` (verified live at `k=2` bare on `SUBDIV_CFI(Q_3)`,
56 vertices, and `SUBDIV_CFI(K_{4,4})`, 96 vertices).

## Pillar 2: Redei-16 Cliff and the Universal Even-m_f vs Odd-m_f Twist Dichotomy

At `p = 193`, the factor `193c` (`S_8`, `m = 16`, `v_2 = 4`) yields `0/157` inert prime
twists below 1000 under exact-Q Manin `S_2(193)^-` computation, while `193a` (`m = 1`)
yields 4 odd-`h` split pure-prime vanishings: `-383` (`h=17`), `-1319` (`h=45`), `-1543`
(`h=19`), `-2447` (`h=37`).

Across all composite levels `{71, 73, 89, 97, 109, 113, 193}`: all 6 even-`m_f` `W=-1`
factors (`73a1:2`, `89b1:2`, `97b:8`, `113_d1:2`, `113_d2:2`, `193c:16`) have zero inert
pure-prime vanishings (genus theory forces `2 \nmid h(-q)`), while all 21/21 (100%) inert
pure-prime vanishings on odd-`m_f > 1` `W=-1` factors strictly satisfy the exact
divisibility `m_f | h(-q)` (`73c:3` with 12 hits from `-31`, `h=3`; `71a:5` with `-739`,
`h=5` and `-1367`, `h=25`; `113_d3a:7` with `-71`, `-431`, `-1163`; `109c:9` with `-199`,
`-367`, `-419`, `-1423`).

## Pillar 3: Repaired p = 2 Factorization, Canonical m_f, and the First S_9 / S_10 Hecke Fields

The `p = 2` factorization routine `factor_poly_fp(f, 2)` is repaired via squarefree
decomposition plus trace-split (certified on `[1^7, 2, 5]`), and the canonical factor order
is defined as `m_f = |T_f / (I_E cap T_f)|`, matching `gcd_l N(a_l - (l+1))` on
Gorenstein/cyclic levels.

- First unsolvable `S_9` nonic Hecke field `149b` at `p = 149` (`m = 37`): Frobenius cycle
  types at `q = 5` `(9)`, `q = 71` `(1,8)`, `q = 23` `(1,1,2,5)` give a 5th-power
  transposition, forcing `Gal = S_9` (order 362,880); 9/9 Q-Sturm Ramanujan checks and an
  exact degree-18 Ihara-Bass functional equation.
- First unsolvable `S_10` decic Hecke field `131b` at `p = 131` (`m = 65`): Frobenius cycle
  types at `q = 7` `(10)`, `q = 19` `(1,9)`, `q = 11` `(1,2,7)` give a 7th-power
  transposition, forcing `Gal = S_10` (order 3,628,800); 10/10 Q-Sturm Ramanujan checks and
  an exact degree-20 Ihara-Bass functional equation.

Together these complete the unbroken `C_1..S_10` Galois Hecke tower over levels
`{11, 23, 41, 47, 59, 83, 101, 193, 149, 131}`: 10/10 levels, each carrying 100% of `m_p`.

## Files

| File | Role |
| --- | --- |
| `verify_chiral_cfi_cohomology_redei16_s9_s10_tower.py` | Standalone exact-Q verifier (10 checks, 9 negative traps) |
| `results.json` | Machine-readable evidence for every check and trap |
| `README.md` | This summary |

## Reproduction

Run the verifier under all three invocation modes; all must exit 0 with byte-identical
stdout and zero bytes on stderr:

```sh
python3 -I -B studies/chiral_cfi_cohomology_redei16_s9_s10_tower/verify_chiral_cfi_cohomology_redei16_s9_s10_tower.py > /tmp/p126_m1.out
python3 -I -O -B studies/chiral_cfi_cohomology_redei16_s9_s10_tower/verify_chiral_cfi_cohomology_redei16_s9_s10_tower.py > /tmp/p126_m2.out
python3 -I -B -W error studies/chiral_cfi_cohomology_redei16_s9_s10_tower/verify_chiral_cfi_cohomology_redei16_s9_s10_tower.py > /tmp/p126_m3.out
sha256sum /tmp/p126_m1.out /tmp/p126_m2.out /tmp/p126_m3.out
```

Expected result: `CHECKS: 10/10 PASS | TRAPS: 9/9 FIRED`, all three stdout SHA256 values
identical (`94832704552726e7a6e34fa112094be475055ff099ae938c2ccb533d6664cf85`), payload
sha256 prefix `845bccd966ec`.

## Exact-Q scope notes

- All arithmetic uses Python `int` and `Fraction` exclusively; the source contains zero
  floating-point literals, zero float-returning calls, and zero bare `assert` statements
  (every check is an explicit conditional with a recorded verdict).
- The 9 traps are negative controls: each asserts that a perturbed or wrong-conclusion
  variant of the corresponding check fails, and all 9 fire.
- Scope is exact and finite: every claim is a certified integer/rational computation over
  explicitly constructed finite objects (graphs, cocycles, class groups, polynomial
  factorizations, Frobenius cycle types). No floating-point approximation, no probabilistic
  primality, and no unverified external data is used anywhere.
- WEIGHTS=0: this study ships no model weights, checkpoints, or binary artifacts of any
  kind; it is pure source and JSON evidence.
