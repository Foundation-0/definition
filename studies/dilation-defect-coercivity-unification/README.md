# Dilation-defect coercivity unification and obstructions

This folder holds a standalone Lean 4.37.1 module, two independent Python verifiers, and a monograph. They prove which finite-defect coercive operators transfer unchanged between three systems: discretely self-similar Navier-Stokes blow-up certificates, absolute shtuka definitions, and a P1+P2+P4 cluster-collapse engine. They also prove four formal obstructions where the naive analogies between these systems break.

All 63 theorems are machine-checked bare-operator and rational-certificate results. This folder does not replay any external interval-arithmetic dataset, and it does not claim human verification of any upstream proof.

## What is here

| File | Purpose |
|:--|:--|
| `DilationDefectCoercivityUnification.lean` | 63 theorems, `import Std` only, zero `sorry`, zero custom axioms, zero `native_decide` |
| `MONOGRAPH.md` | Full write-up: operators, bridge theorems, obstructions, scope boundary |
| `verify_dilation_unification.py` | Primary exact rational verifier: 8,899 checks, 12 fault-injection kills |
| `verify_dilation_unification_independent.py` | Independent verifier sharing no code with the primary: 1,469 checks, 14 tamper kills |
| `SHA256SUMS.txt` | SHA-256 manifest of every file in this folder |

## Run the checks

Python 3.10 or later, standard library only. Run from this directory:

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_dilation_unification.py
python3 -I -O -B verify_dilation_unification.py
python3 -I -B -W error verify_dilation_unification.py
python3 -I -B verify_dilation_unification_independent.py
python3 -I -O -B verify_dilation_unification_independent.py
python3 -I -B -W error verify_dilation_unification_independent.py
```

Each verifier prints one PASS line and exits 0. The output must be byte-identical across the three modes. Both verifiers use exact rational arithmetic only: no floats, no bare `assert`s, no third-party packages.

To check the Lean file, with Lean 4.37.1 and `leanchecker` on your PATH:

```sh
lean -o DilationDefectCoercivityUnification.olean DilationDefectCoercivityUnification.lean
leanchecker --fresh DilationDefectCoercivityUnification.lean
```

Both commands exit 0 with no diagnostics.
