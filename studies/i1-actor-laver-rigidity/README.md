# Two-operation I1 Boolean-matrix actor rigidity, Laver intertwining, FugueMax, and 11-round AES-192 audit

This study formalises finite obstruction theorems for the two-operation I1 Boolean-matrix actor axiom, Laver tables A1 through A9, the FugueMax list CRDT, and the 11-round AES-192 key schedule from ePrint 2026/3697.

It ships a standalone pure-`Init` Lean 4.37.1 development (112 public theorems, zero Mathlib or Std imports) paired with an independent exact integer Python verifier. It makes no consistency claim for I1.

## Scope

`I1ActorLaverRigidityCore.lean` (3,610 lines) organizes the formalization into four pillars above seven finite bijection lemmas.

| Pillar | Public theorems | Main results formalised |
|---|---:|---|
| Base (`Fin` helpers) | 7 | Finite pigeonhole principle and bijection equivalences on `Fin n`. |
| Pillar 1: Two-operation I1 Boolean-matrix actors | 62 | Contravariant block blow-up (`IsNorMulHom J` iff unique pullback along a surjection `Fin m -> Fin n` for `0 < m`); exact surjection counts `0, 2, 6, 0, 6, 14, 36`; destruction of identity and extensionality on proper blow-ups; automatic transpose preservation on endomorphisms; universal finite Mostowski rigidity (`J = id`); universal one-sided `{M}` row collapse and saturation `(|D|+1)|A|`; universal depth-0 rogue actors; exact multiplication-depth cliff (`2 -> 3` on `V3`, depth-1 ordinal ceiling `39` on `Ord4` through `Ord6`); non-well-founded `Quine2` and `Cycle2` non-identity actor witnesses (`10/16` Burnside stall). |
| Pillar 2: Laver tables `A1` to `A9` | 17 | Universal Laver table uniqueness from its three defining equations; universal functional-matrix rack intertwining `P_b * P_a = P_a * P_{a*b}` and composition `P_{a o b} = P_b * P_a`; universal non-quandle obstruction blocking embedding into finite `NOR` and composition actor groups; exhaustive LD, composition, and idempotent checks on `A1` through `A4`; defining-axiom verification of all 511 rows (6,479 entries) of `A9` and periods `[1, 2, 4, 4, 8, 8, 8, 8, 16]` for `A1` through `A9`; exact `Fin 16 -> Fin 8` pullback reduction showing `<P_1, P_1^T>` stalls at `[4, 25, 40]` with fiber symmetry `>= 2,304` on `A4`, while `<M_Lav, M_Lav^T>` closes in depth 2. |
| Pillar 3: FugueMax CRDT | 8 | Universal arbitrary-`k` backward-typing separation (`Fugue` severs `y^{k+1}` from `B`, `FugueMax` keeps it contiguous); exact Fig. 6 (`2 -> 1`, zero simultaneous forward and backward extensions) and Fig. 7 (`3 -> 2 -> 1`) linear-extension counts; Boolean-matrix transitive-closure Lemma 5 exception predicate (`[2]` vs `[]`); minimal 4-operation tombstone-anchor necessity witness (`(2, 3, [3])` vs `(2, 2, [3, 4])`). |
| Pillar 4: 11-round AES-192 key schedule | 18 | Exact `GF(2^8)` verification of AES S-box, inverse S-box, inverse-square table, and Lemma 1 `H17` Frobenius linearity across all 256 bytes; `f_free` dependence on `21/24` bytes (`19/24` nonlinear) across 7 `SubWord` rounds; Eq. (30) perturbation footprint (`K4=[8,12]`, `K5` 10 bytes, `K6` `16/16`, `Z6` `14/14`, `Z5` `16/16`); universal `GF(2)` linear-algebra rank theorems; FIPS-197 192-bit Jacobian right-inverse certifying ranks `(96, 144, 192)` and rank-168 sandwich `168 <= rank(c12 + K6) <= 224 - 56`; arithmetic footprint `2^240 > 2^192`; surviving 9-round fixed-padding AES-192-MMO/MP control (`[29, 35]`). |

## Verification

Every Lean gate ran on Lean `4.37.1` with zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, and zero custom axioms.

| Check | Command / Scope | Result |
|---|---|---|
| Kernel elaboration | `lean -DwarningAsError=true -M 2048 -j 1 I1ActorLaverRigidityCore.lean` | Exit 0 (0 warnings, 112 public theorems) |
| Independent kernel replay | `leanchecker --fresh I1ActorLaverRigidityCore` | Exit 0 |
| Per-theorem axiom audit | `check_axioms.lean` (112/112 public theorems) | 7 zero-axiom, 13 `[propext]`, 9 `[Quot.sound]`, 31 `[propext, Quot.sound]`, 30 `[propext, Classical.choice]`, 22 `[propext, Classical.choice, Quot.sound]`, 0 forbidden |
| Uncached dependency audit | `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | 880 roots, 2,656 exact nodes, 2,719 hardened nodes; `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| Independent Python verifier | `verify_i1_actor_laver_rigidity.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` | 3/3 byte-identical stdout SHA-256 `7120bc6d14ce2a3793c81b322c77870e1fb043fb09aaa595866fdc783f92e14b` (0 floats, 0 bare `assert`s) |

## Reproduction

Run the independent exact integer verifier from this directory:

```bash
python3 -I -B verify_i1_actor_laver_rigidity.py
python3 -I -O -B verify_i1_actor_laver_rigidity.py
python3 -I -B -W error verify_i1_actor_laver_rigidity.py
```

Compile the Lean file, replay the compiled `.olean` with `leanchecker --fresh`, and run `check_axioms.lean`:

```bash
mkdir -p /tmp/i1_actor_olean
lean -DwarningAsError=true -M 2048 -j 1 -o /tmp/i1_actor_olean/I1ActorLaverRigidityCore.olean I1ActorLaverRigidityCore.lean
LEAN_PATH=/tmp/i1_actor_olean leanchecker --fresh I1ActorLaverRigidityCore
LEAN_PATH=/tmp/i1_actor_olean lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -rf /tmp/i1_actor_olean
```

`SHA256SUMS.txt` covers the four study files (`I1ActorLaverRigidityCore.lean`, `check_axioms.lean`, `verify_i1_actor_laver_rigidity.py`, and `README.md`) and excludes itself. Run `sha256sum -c SHA256SUMS.txt` from this directory to verify all four digests.
