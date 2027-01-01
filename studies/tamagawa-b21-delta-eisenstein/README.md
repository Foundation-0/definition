# Finite modular, exponent-function, rational-series and counting identities

This package contains 105 standalone Lean 4.37.1 theorems and finite exact Python checks. It extends the repository's prior matrix study #77 without overlapping files. The legacy names in identifiers and verifier output refer to motivating draft terminology. The source trail for the Rudd, Bulka, Borger, Joyal–Buium, Nygaard and Baez attributions is not pinned by repository, commit and path/line; those attributions and claims of correspondence are withdrawn, rather than presented as verified upstream results. No priority claim is made.

## Results and scope

- **Matrix arithmetic and finite curve fixtures.** CrysFrobW2 stores four integers, with the stated matrix and basis convention. Lean checks matrix gauge invariants, congruences and a filtration-coordinate condition, not a comparison theorem with crystalline cohomology. The 55 supplied matrix entries are checked for internal consistency (trace and determinant congruences, point-count anomaly and finite group-law splitting test). The Python script separately computes matrices by a Monsky–Washnitzer-style reduction; that computation is not imported into Lean. The selection is seven explicit finite families in verify_pillar1: p=3 with (a2,a4)=(1,0), a6=1,4,7 or 2,5,8 (3+3); p=5, (0,3+5dA,5dB), dA=0..2, dB=0..4 (15); p=7, (0,7dA,5+7dB), dA=0..6,dB=0..1 (14); p=19, (0,19dA,10), dA=0,1,2,18 (4); p=5, (0,3,2+5dB), dB=0..4 (5); p=11, (0,1,5+11dB), dB=0..10 (11). These are selected fixtures, not an exhaustive classification of anomalous curves. The j-congruence examples remain finite arithmetic.
- **Positivity of the transcribed exponent function.** tamagawaExp is taken as a definition of an integer function e-L of natural p,d and two Boolean inputs. For odd p>=3, d>=1, the positivity and zero/nonpositive classifications follow for this function under the stated Boolean conditions. No local Bloch–Kato factor, Selmer group or elliptic-curve interpretation is established. The fixture called 176c2 checks the listed coefficients, discriminant, point counts and formula value -1, not a factor equal to 1/3; no external curve database correspondence is asserted.
- **Rational-series and modular arithmetic.** The universal valuation arithmetic identity at degree p is distinct from the concrete series coefficient identities at p=2,3,5, lock-wall checks at listed p=3,5 parameters and resonance examples at p=5. The latter are finite checks, not universal rigidity or integrality theorems. No Lambda-ring or shtuka is constructed.
- **Finite congruence and determinant arithmetic.** Diagonal and shift identities are stated under their displayed hypotheses; the balanced-lift matrix examples are finite at the 11 supplied (p,k) choices with p in {5,7,11,13,17,19}. The determinant is an explicit 2×2 matrix identity, not a Nygaard/syntomic geometric construction. The conductor-162 label is retained only as a legacy name for the listed-coefficient arithmetic fixture.
- **Separate counting identities.** The Boolean implication predicate has five satisfying assignments, and the prefix calculation is the identity 2·2^(k-1)=2^k (k>=1) and a related inequality. No statement about one-way functions, average-case complexity, heuristics, isolation or Baez problem 7 is established.

## Files

- `TamagawaB21DeltaEisensteinCore.lean` (105 public pure-`Init` theorems).
- `check_axioms.lean` (108 lines, `#print axioms` check for every public theorem).
- `verify_tamagawa_b21_delta_eisenstein.py` (535 lines, stdlib `int` and `Fraction` verifier, zero floats, zero bare `assert` statements).
- `SHA256SUMS.txt` (cryptographic manifest for the study files).

## Verification

Run the Lean 4.37.1 compiler, fresh kernel checker, axiom audit, and three-mode Python verifier from this directory:

```bash
mkdir -p /tmp/tamagawa_olean
lean -DwarningAsError=true -M 2048 -j 1 \
  -o /tmp/tamagawa_olean/TamagawaB21DeltaEisensteinCore.olean \
  TamagawaB21DeltaEisensteinCore.lean
LEAN_PATH=/tmp/tamagawa_olean leanchecker --fresh TamagawaB21DeltaEisensteinCore
LEAN_PATH=/tmp/tamagawa_olean lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -rf /tmp/tamagawa_olean

python3 -I -B verify_tamagawa_b21_delta_eisenstein.py
python3 -I -O -B verify_tamagawa_b21_delta_eisenstein.py
python3 -I -B -W error verify_tamagawa_b21_delta_eisenstein.py
sha256sum -c SHA256SUMS.txt
```

## Audit Summary

| Check | Result |
| --- | --- |
| Lean `4.37.1` build | `-DwarningAsError=true` exit 0, `leanchecker --fresh` exit 0, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool` |
| Axioms (`105/105`) | 6 zero-axiom, 5 `[propext]`, 94 `[propext, Classical.choice, Quot.sound]`, 0 forbidden |
| Author-reported uncached axiom audit (tool not shipped; not independently replayed) | 636 roots, 4,218 exact nodes, 4,338 hardened nodes (`--all --compare-lean-cache --fail-on-cache-bug`), `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| Python verifier | Byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error` (SHA-256 `e09f817eb2ab17da928feae9599bd3325eb4d348bacbc66c53206d32bb1dd4b8`) |
