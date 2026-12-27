# Complete Depth-Spectrum Classification & Irrational Supremum Obstruction (`F0-C`)

We classify the exact depth-step profiles attainable by `BareIntegralStructure.truncatedIndex` in the unmodified `Foundation-0/definition` Core (`PlaceLattices.lean` and `AdelicSlope.lean`), and prove that uniform rational height budgets do not guarantee rational depth suprema.

The bundle includes a pure-`Init` Lean `v4.36.0` extension (`74` explicitly declared public theorems plus `2` audited model definitions, zero Mathlib, zero `sorry`, verified by `lake env leanchecker --fresh` and checked across all `74` public theorems and `408` nonpartial constants by the Rust `nanoda` kernel), an exact-`Fraction` Python engine (`45,555` frames, `601` Fourier probes), a 4-gate `counterfactual-harness` grader (`1.000000000000`), and `45/45` kind-pinned planted-fault tests across `26` error codes.

---

## 1. Main Theorems (Built on Verbatim `Foundation-0/definition` Core)

All eight Core files under `lean/Definition/` and `lean/Definition.lean` are vendored byte-identically from upstream `Foundation-0/definition` (`f728fe89`) and verified by SHA-256 on every run.

### Pillar 1: Universal Discrete Concavity (`DepthSpectrum/Concavity.lean`)

Define the single-depth increment `depthStep L t S n := L.truncatedIndex t S (n + 1) - L.truncatedIndex t S n`. For every `BareIntegralStructure`, integral morphism `t`, and subspace `S`:

```text
depthStep_antitone:   depthStep L t S (n + 1) <= depthStep L t S n   (for all n : Nat)
depthStep_bounds:     0 <= depthStep L t S n <= R.val (R.map t S)
depthStep_eq_iff:     depthStep (n + 1) = depthStep n  <==>  Y(n + 2) + B_1 = Y(n + 1) + B_1
```

A single zero step forces permanent saturation (`depthStep_zero_implies_saturated`). Concavity lifts identically to `totalTruncatedIndex` over any finite list of strictly positive weighted places satisfying `allIntegral places t` (`totalDepthStep_antitone`).

### Pillar 2: Sharp Converse Realization (`DepthSpectrum/Realization.lean`)

Let `ConcaveProfile` package any rational sequence `Delta : Nat -> Rat` satisfying `1 >= Delta 0 >= Delta 1 >= ... >= 0`. Setting `T 0 = 1` and `T (n + 1) = Delta n` defines nonnegative atomic weights `w_j = T j - T (j + 1)` obeying `sum_{j < K} w_j + T K = 1` (and inclusively `sum_{j = 0}^K w_j + Delta K = 1`).

Using canonical eventually-constant integer exponent sequences quotiented by active-mass agreement, one unified arity-1 `BarePlaceModule` and `BareIntegralStructure` covers finite support, vanishing tails, and constant positive tails simultaneously:

```text
depth_spectrum_classification (dim <= 1):
  A rational sequence Delta is the depth-step profile of an integral morphism
  on an image of dimension <= 1  <==>  1 >= Delta 0 >= Delta 1 >= ... >= 0.
```

Whenever `partialSum Delta n <= B` uniformly, `realize_with_height_bound` embeds the realization into a `BareAdelicHeight` with `totalTruncatedIndex places tGen true n <= H.index Q` and `H.eta (H.source Q) + H.hadamardSize Q - H.eta (H.kernel Q) = B` (the explicit `budgetHeight` witness sets `H.index Q = B`). This shows a uniform height bound coexists with the profile without claiming that such a height arises from number-field arithmetic.

### Pillar 3: Irrational Supremum Obstruction & Sharpness (`DepthSpectrum/Obstruction.lean`)

Instantiating `Delta n = 1 / (n + 1)!` (`I_n = sum_{k=1}^n 1/k! <= 2`) proves `irrational_supremum_obstruction` and `height_bound_does_not_imply_rat_lub`: there exists a uniformly height-bounded `BareIntegralStructure` whose `truncatedIndex` sequence has **no rational least upper bound**.

- **Constructive gap (`fourier_no_rat_lub_int`, `irrational_supremum_gap`):** For any rational `r = p / q` (`q >= 1`), `fourier_no_rat_lub_int` takes `n = max q 2` in its cleared-denominator statement (the auxiliary `factSum_tail_strong` holds for all natural `n` after clearing denominators), establishing explicit witnesses for `r < I_{n+1}` or the tighter rational upper bound `r' = I_n + 1 / (n * n!) < r`, while `irrational_supremum_gap` exposes existential witnesses over `Rat`. Because `Init` has no real numbers, Lean states the absence of a rational least upper bound rather than naming `e - 1`.
- **Literal `[]`-axiom arithmetic core:** All `8` public theorems `shift_nonneg`, `fact_pos`, `dvd_fact`, `factSum_tail_strong`, `factSum_tail_bound`, `factSum_mono`, `factSum_upper`, and `fourier_no_rat_lub_int` depend on **zero axioms (`[]`)**. All other public theorems depend on at most `[propext, Classical.choice, Quot.sound]`, matching Lean `v4.36.0` `Rat` and upstream Core (`4` compiler-generated `_unsafe_rec` helpers are excluded by `nanoda`).
- **Sufficiency vs necessity (`telescoping_infinite_support_has_rat_lub`):** Finite active depth (`exists N, depthStep L t S N = 0`) is **sufficient** for a rational least upper bound (`finite_support_has_rat_lub`), **not necessary**. The telescoping profile `Delta n = 1/(n+1) - 1/(n+2)` has strictly positive steps at every depth yet exact rational supremum `1`. The contrapositive of finite-support sufficiency is `depthStep_pos_of_not_hasRatLub`.

---

## 2. Exact-`Q` Verifier, Counterfactual Grading & Fault Suite

The self-contained Python suite under `python/` pins all eight upstream Core files and all eleven vendored `counterfactual_harness` files by SHA-256, verifies shipped `verdict_f0c_spectrum.json` read-only without overwriting, and replays exact-`Fraction` models (`ZERO` floats) across three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

| Check | Measured Result (3-Mode `-I` Byte-Identical Parity, Zero Stderr) |
| --- | --- |
| Upstream Core & harness SHA-256 pins | `8/8` Core Lean files (`f728fe89`) and `11/11` vendored harness files verified |
| Exact-`Fraction` verification frames | `45,555` total (`18,774` axiom frames, `1,750` `IsRay` triples, `7,392` saturation frames, `420` concavity checks) |
| Prime-5 Smith & infinite-tail controls | `5I` (`[0, 2, 2, 2]`) vs `[[3,-4],[4,3]]` (`[0, 1, 2, 2]`) separated at depth `1`. Geometric `2^{-n-1}` and telescoping `1/((n+1)(n+2))` hit rational LUB `1` |
| Constructive Fourier rational probes | `601` reduced rationals (`1 <= q <= 25`, `0 <= r <= 3`): `344` exceeding-index witnesses, `257` tighter rational upper bounds |
| `counterfactual-harness` (`verdict_f0c_spectrum.json`, `eps = 1/20`) | **4/4 gates PASS**, exact `final_score = 1.000000000000` (`5/5` slices `= 1`, `decoy_collapse = 0 <= 1/10`, `chance_collapse = 0`, `equivariance = 0 <= 0` over 4 perturbations, `positive_control = 1 >= 1`, `frame_parity == 45555`) |
| Kind-pinned planted faults & clean twins | **`45/45` faults killed, `45/45` clean twins accepted** across `26` distinct error codes covering `aletheia` `#171-#175` (incl. `CORE_AXIOM_VIOLATION`, `UPSTREAM_CORE_TAMPERED`, `HELPER_DIGEST_DRIFT`, `BAD_EQUIVARIANCE`, `HARNESS_HARD_ZERO_BROKEN`, `README_INTEGRITY_FAILED`, `CLAIM_WITNESS_MISMATCH` on 3 valid witness swaps, `FLOAT_FORBIDDEN`, `BARE_ASSERT_DETECTED`, `CS33_NO_INPUT`) |

---

## 3. Prior Art & Novelty Scope

- **Classical `N0` baseline (explicitly credited):** The factorial-tail argument showing `sum_{k>=1} 1/k!` has no rational limit is classical (`Fourier (1815)` for `e - 1 not in Q`).
- **Contribution to `Foundation-0/definition` Core:** The universal discrete concavity law for arbitrary `BareIntegralStructure`, the sharp unified arity-1 converse realization theorem (`depth_spectrum_classification`), the formal proof that Core axioms plus uniform rational height budgets cannot force rational depth suprema (`height_bound_does_not_imply_rat_lub`), and the formal separation showing finite active depth is sufficient but not necessary (`telescoping_infinite_support_has_rat_lub`).

---

## 4. Tri-Family Routing Provenance & Reproducibility

Every component was routed unmodified through `ant-router` with zero self-verification:

| Slice | `ant-router` Domain & Route | `task_sha256` (prefix) | Authoring Family |
| --- | --- | --- | --- |
| Pure-`Init` Lean `v4.36.0` Library (`lean/DepthSpectrum/`) | `lean` / `ROUTE_GREEN` | `ffb9dec7550f5fa5` | Claude Code `claude-opus-5-6` (`--effort high`) |
| Exact-`Q` Verifier, Grader & Fault Suite (`python/`) | `systems` / `ROUTE_GREEN` | `f98ad56c25492e5e` | Regular Codex `gpt-6.2-sol` (`high`, normal speed) |

Reproduce the manifest, hygiene, Lean build, fresh `leanchecker`, signature and axiom receipts, exact-`Q` verifier, counterfactual grader, and `45/45` planted-fault suite with `./r4.sh` (Rust `nanoda` runs separately).
