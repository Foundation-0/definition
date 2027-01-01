# Stepanov Shtuka Skolem Motives Bridge

This folder contains a standalone Lean 4.37.1 module with 86 named theorems covering finite mathematics, algorithms on supplied certificates, and conditional implications for motivic and elliptic-curve RH. A separate Python script independently verifies the finite computations.

The module proves finite identities about ranked flags, binary linear algebra over GF(2), Hasse derivatives, linear recurrences, and positive series. Signed shifts on a closed walk sum to zero. An order-3 recurrence vanishes exactly at index 12 while an order-4 recurrence stays positive at all indices. The scalar comparison rows from two related engines can be inverted without loss.

Conditional theorems show that if certain analytic and arithmetic hypotheses hold, then RH follows for elliptic curves over Q and for pure motives. The architectural analysis explains what the proofs establish and where the arithmetic inputs remain external.

The module does NOT establish unconditional motivic RH, elliptic-curve RH, an effective Subspace theorem, or a general Skolem decision algorithm. Those remain open.

## Files

| File | What it is |
|---|---|
| `StepanovShtukaSkolemMotivesBridge.lean` | Standalone Lean 4.37.1 module, 86 named theorems, sole import `Std` |
| `verify_stepanov_shtuka_skolem.py` | Independent Python verifier using only standard-library exact arithmetic |
| `ARCHITECTURAL_ANALYSIS.md` | Detailed analysis of what the proofs establish and what remains external |
| `SHA256SUMS.txt` | SHA-256 digests of all files in this folder |

## Reproduce the Lean check

Requires Lean 4.37.1 (via elan) and `leanchecker`.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
mkdir -p /tmp/stepanov_check
lean -o /tmp/stepanov_check/StepanovShtukaSkolemMotivesBridge.olean StepanovShtukaSkolemMotivesBridge.lean
LEAN_PATH=/tmp/stepanov_check leanchecker --fresh StepanovShtukaSkolemMotivesBridge
rm -rf /tmp/stepanov_check
```

Both commands must return exit code 0 with zero warnings.

## Reproduce the Python verification

Requires Python 3. Uses only the standard library.

```sh
python3 -I -B verify_stepanov_shtuka_skolem.py
python3 -I -O -B verify_stepanov_shtuka_skolem.py
python3 -I -B -W error verify_stepanov_shtuka_skolem.py
```

All three modes must return exit code 0 with byte-identical output:

```text
A  4096 closed walks, exact signed cancellation
A  GF(2)^3 flags  697 pairs, 168 bases, signed example [-1,1,1]
A  4096 binary 3x4 matrices, 2186 GF(3) polynomials, 58 sharp bills
B  indices 0..80, order 3 hits [12], order 4 hits [], 1506 S-unit frames
B  periods 1..9, zero progression, finite class, primitive masks [3,12]
C  15000 comparison rows, 15 equality cases, weights -12..12
D  32 open thresholds, 172 primes, 1023 cubic cuts, 50 dyadic bounds, central m >= 3
PASS  independent exact finite controls
```

## Verify file integrity

```sh
sha256sum -c SHA256SUMS.txt
```
