# P1+P2+P4 Master Cluster-Collapse Engine

This sealed pure-mathematics bundle formalises a shared bare-operator engine and checks its exact arithmetic boundaries. It gives researchers one standalone Lean module, four independent verifiers, and the supporting proofs and findings.

## Contents

`P124MasterEngine.lean` is a 1,356-line standalone Lean 4 module with 74 public theorems and 1 private theorem. It imports `Std` only and has no `sorry`, `admit`, custom `axiom`, or `native_decide` declarations. Proofs use standard foundations only. Two constructive wall theorems use no classical axioms.

The four standalone verifiers share no code and need no `refs/` directory. They make 60,059 exact integer and `Fraction` checks in total.

| Verifier | Exact checks |
| --- | ---: |
| `verify_p124_master_independent.py` | 31,147 |
| `verify_arith_p124.py` | 16,537 |
| `verify_pde_spinglass_p124.py` | 7,579 |
| `verify_motives_walls_p124.py` | 4,796 |
| **Total** | **60,059** |

## Main results

- The Joint Modular Contraction Envelope cuts the L1 k-fold blowup from `2^k` to `O(k)`, with the `L_0 + 2kG` bound.

- Discrete Concavity of `truncatedIndex` turns a 1-step plateau into a zero tail.

- The graded 2-stage `HierBlock2` identity unifies the indefinite Hodge-Riemann boost and the definite Hessian floor `gamma_Sch = ab/(a+b+at)`, beating the Gershgorin bound.

- The Dyson transfer has a universal `>2x` margin gain over 1D KAS.

- The CAT(0) binary cone-tree argument gives Bessel/Schur coercivity.

- Weissman rank integrality gives Galois-fixed collapse for `eps < 1/4`.

- Exact `NO_FORCED_LINK` walls cover 4-spin RSB non-ultrametricity, the `Z/4Z` ring, P5 viscous shear `2^(-k^2)`, the Chopra `ST_{omega^2}` `ATR_0` wall, PolySatElim `2^k` prime-implicate blowup, and the Witt superadditive tower wall.

Global Millennium conjectures and `AdelicModel.nonempty` remain open or conditional. This bundle does not claim to settle them.

## Verification

All four verifiers passed in these three modes, with empty stderr and byte-identical stdout across modes:

1. `python3 -I -B`
2. `python3 -I -O -B`
3. `python3 -I -B -W error`

No bytecode caches were created. The direct command `lean P124MasterEngine.lean` exited 0 with empty stdout and stderr. `sha256sum -c SHA256SUMS.txt` covers every file except the manifest itself.
