# Certified Four-Pillar Proof and Exact Verifier

This directory contains an independently verified mathematical proof report and
a standalone exact-arithmetic verifier covering four pillars of results.

## Contents

- `verify_tower_s5_sylvester_qldpc_cfi5_km_certified.py` -- standalone Python
  verifier (3.10+, stdlib only, zero file/network input, exact rational
  arithmetic via `fractions.Fraction`)
- `CERTIFIED_PROOF_AND_AUDIT.md` -- full proof report with audit qualifications

## The Four Pillars

### Pillar 1: Lag-1 Sato-Tate / Kesten-McKay Robin-Kalman kernel and Vogel trace inequality

- Lag-1 covariance kernel for Sato-Tate (ST) and Kesten-McKay (KM) laws
- Closed-form inverses: tridiagonal AR precision vs dense KM inverse
- Sharp uniform upper bound on the positivity threshold: `x_* - 4 < 720/(beta*w*N^5)`
- Small-weight cutoff at N=3: ST fails at w=1/222, KM(q=2) fails at w=1/72
- Uniform lower-bound repair with exact validity condition
- Symbolic all-rank Vogel trace inequality `T_4(B_n) < T_4(C_n)` for n >= 3
- Independent Weyl alternant computation at all 48 Lie algebra labels

### Pillar 2: Brandt-Hecke Galois tower B_41 / B_47 / B_53 / B_59 / B_61

- From-scratch quaternion order construction by integral ideal multipliers
- Class numbers, Eichler mass, unit counts at 9 prime levels
- S_3 cubic triple with D_K=148 collision across levels 41, 53, 61
- S_4 quartic field D_K=1957 at level 47
- First unsolvable S_5 quintic field D_K=138136 at level 59
- Cyclic C_4 quartic control repair (correcting a D_4 mislabel)
- Indexed-dart Ihara-Bass determinant factors with genuine reverse darts
- Gross vector embedding census at all 49 order discriminants for level 47
- Maximal order certificates with explicit lattice enlargements
- Elliptic curve 61a1 rank-one descent

### Pillar 3: Sylvester-Hankel inertia, Tanner codes, quantum CSS HGP codes

- Exact Sylvester-Hankel inertia congruence theorem with Sturm chain cross-check
- Brandt-Ramanujan Tanner code construction (port-ordering dependent)
- Classical Tanner codes: [120,3,52], [72,7,10], [45,5,6], [42,7,6]
- Quantum CSS HGP codes: [[450,50,4]] and [[392,8,7]] with (d_X,d_Z)=(4,4) and (7,7)
- Rate ratio 49/9 with both logical distances decreasing from 7 to 4

### Pillar 4: Counting-free 5-pebble CFI(K_5) separator and SRG(26,10,3,4) census

- Exact 5-pebble counting-free (NOR, ;) witness separating 3-WL-blind CFI(K_5)
- Incomparable-neighborhood diagonal criterion (iff symmetry + antichain)
- Independent from-scratch exhaustion of all 10 SRG(26,10,3,4) graphs
- Two independent enumeration methods: switching classes and rooted exhaustive search
- Boolean closure atom counts for all marked configurations

## Key Audit Qualifications

1. **Pillar 1 lower bound**: The published lower estimate holds on the stated
   weight grid for N >= 3 but fails at smaller positive weights (N=3 cutoff:
   ST w < 1/222, KM q=2 w < 1/72). A uniform replacement is proved.
2. **Pillar 2 quartic control**: The group of X^4-5X^2+5 is C_4, not D_4.
   A genuine dihedral control X^4-5X^2+2 is provided.
3. **Pillar 3 port ordering**: Tanner code parameters depend on the incidence
   order assigned to local checks. 20 of 120 class permutations preserve the
   [120,3,52] parameters.
4. **Pillar 3 CSS tradeoff**: The quantum rate improves by 49/9 but both
   logical distances decrease from 7 to 4. No asymptotic improvement.
5. **Pillar 4 diagonal criterion**: Requires incomparable neighborhoods;
   fails on the 4-vertex path P_4.

## Verification

Three-mode byte-identical exact replay:

```bash
# Mode 1: isolated, no bytecode
python3 -I -B experiments/certified_lag1_vogel_brandt_s5_sylvester_cfi5/verify_tower_s5_sylvester_qldpc_cfi5_km_certified.py

# Mode 2: optimized (asserts stripped -- verifier uses explicit check() calls)
python3 -I -O -B experiments/certified_lag1_vogel_brandt_s5_sylvester_cfi5/verify_tower_s5_sylvester_qldpc_cfi5_km_certified.py

# Mode 3: warnings as errors
python3 -I -B -W error experiments/certified_lag1_vogel_brandt_s5_sylvester_cfi5/verify_tower_s5_sylvester_qldpc_cfi5_km_certified.py
```

All three modes must exit 0 with empty stderr and byte-identical stdout.
See `CERTIFIED_PROOF_AND_AUDIT.md` for the recorded SHA-256 receipts.
