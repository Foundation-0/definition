import Definition.PlaceLattices

/-!
# Layer 4: Bare Adelic Heights, Layer-3 Couplings, and Conditional Slope/Product Shells

Minimal-axiom formalization of the Layer-4 height interface (`AdelicModel.η`,
`AdelicModel.Presentation`, `SlopeInequality.lean`, `LocalPairing.lean`, and
`Lift/Height/Lipschitz.lean` in `lsernau/abc-lean@6b1a33c`).

## Honest separation of scope

This module is split into two explicit sections:

1. **Section 1 (`BareAdelicHeight` and Layer-1/3 coupled derivations):**
   Directly derives `deg_le_hadamard`, `deg_eq_zero_of_bot` (matching upstream
   `Presentation.deg_eq_zero`, `SlopeInequality.lean:115`), `singlePlace_bot_deg_eq_zero`
   (coupling directly to Layer 3's `BareIntegralStructure.truncatedIndex_bot`), and
   `truncatedIndex_le_of_height_bound` (matching upstream `AdelicModel.truncatedIndex_le`,
   `SlopeInequality.lean:51`).
2. **Section 2 (Conditional algebraic interface theorems):**
   `presentation_deg_add_deg_le`, `slope_inequality_row_shape`, `lipschitz_product_formula`,
   and `lipschitz_submodularity_formula` formalize the exact algebraic cancellation and
   envelope steps given explicit local-index supermodularity and envelope hypotheses. They
   do **not** derive those hypotheses from Layers 1 to 3 alone; upstream derives them in
   `Adelic/Degree/SlopeInequality.lean`, `Adelic/LocalPairing.lean`, and
   `Lift/Height/Lipschitz.lean`.
-/

namespace BareDefinition

/-! ## 1. Bare Adelic Heights and Direct Derivations Coupled to Layers 1 and 3 -/

/-- Minimal-axiom height and presentation system mirroring `AdelicModel.η`,
`AdelicModel.Presentation`, and `GlobalLattices.index`. -/
structure BareAdelicHeight where
  DefObj : Type
  directSum : DefObj → DefObj → DefObj
  η : DefObj → Rat
  η_add : ∀ A B, η (directSum A B) = η A + η B
  Presentation : Type
  source : Presentation → DefObj
  kernel : Presentation → DefObj
  logDenom : Presentation → Rat
  dimS : Presentation → Rat
  index : Presentation → Rat
  hadamardSize : Presentation → Rat
  η_kernel_add_index_le : ∀ P,
    η (kernel P) + index P ≤ η (source P) + hadamardSize P

namespace BareAdelicHeight

variable (H : BareAdelicHeight)

/-- Degree of a presentation `P`: `η(ker p) + index(P) - η(A) - (log q) * dim(S)`.
Matches `AdelicModel.Presentation.deg` (`SlopeInequality.lean:77`). -/
def deg (P : H.Presentation) : Rat :=
  H.η (H.kernel P) + H.index P - H.η (H.source P) - H.logDenom P * H.dimS P

/-- Presentation degree with local lattice pairing adjustment `pairVal`. -/
def adelicPresentationDeg (P : H.Presentation) (pairVal : Rat) : Rat :=
  H.deg P + pairVal

/-- Upper bound by Hadamard size (`Presentation.deg_le`, `SlopeInequality.lean:105`). -/
theorem deg_le_hadamard (P : H.Presentation) :
    H.deg P ≤ H.hadamardSize P - H.logDenom P * H.dimS P := by
  have h := H.η_kernel_add_index_le P
  unfold deg
  grind

/-- **Zero-subspace degree vanishes** (`Presentation.deg_eq_zero`, `SlopeInequality.lean:115`):
for a presentation of `⊥` (`kernel P = source P`, `dimS P = 0`, `index P = 0`), `deg P = 0`. -/
theorem deg_eq_zero_of_bot (P : H.Presentation)
    (hKer : H.kernel P = H.source P) (hDim : H.dimS P = 0) (hIdx : H.index P = 0) :
    H.deg P = 0 := by
  unfold deg
  rw [hKer, hDim, hIdx]
  grind

/-- **Layer 3 to Layer 4 coupling on `⊥`:** whenever a presentation's index is supplied by a
weighted `BareIntegralStructure.truncatedIndex` on `R.bot ι` for an integral matrix `t`, the
Layer-3 theorem `truncatedIndex_bot` forces `deg P = 0` automatically. -/
theorem singlePlace_bot_deg_eq_zero {M : MatrixAction} {P_pl : BarePlaceModule M}
    {R : BareRankModule M} (L : BareIntegralStructure M P_pl R)
    {ι κ : M.Arity} (t : M.Mat κ ι) (hInt : L.integral t) (n : Nat) (w : Rat)
    (Pres : H.Presentation)
    (hKer : H.kernel Pres = H.source Pres)
    (hDim : H.dimS Pres = 0)
    (hIdx : H.index Pres = w * L.truncatedIndex t (R.bot ι) n) :
    H.deg Pres = 0 := by
  apply H.deg_eq_zero_of_bot Pres hKer hDim
  rw [hIdx, L.truncatedIndex_bot t hInt n]
  grind

/-- **Local truncated index bounded by height** (`AdelicModel.truncatedIndex_le`,
`SlopeInequality.lean:51`): coupled to any `BareIntegralStructure`, a single-place kernel-index
Hadamard bound with positive prime weight `w > 0` bounds `truncatedIndex t S n` uniformly in `n`. -/
theorem truncatedIndex_le_of_height_bound {M : MatrixAction} {P_pl : BarePlaceModule M}
    {R : BareRankModule M} (L : BareIntegralStructure M P_pl R)
    {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι) (n : Nat)
    {w η_src η_ker had : Rat} (hw : 0 < w)
    (hBound : η_ker + w * L.truncatedIndex t S n ≤ η_src + had) :
    L.truncatedIndex t S n ≤ (η_src + had - η_ker) / w := by
  by_cases h : L.truncatedIndex t S n ≤ (η_src + had - η_ker) / w
  · exact h
  · have hgt : 0 < L.truncatedIndex t S n - (η_src + had - η_ker) / w := by grind
    have hmul := Rat.mul_pos hw hgt
    have hcancel : w * ((η_src + had - η_ker) / w) = η_src + had - η_ker := by
      have hne : w ≠ 0 := by grind
      have h1 : ((η_src + had - η_ker) / w) * w = η_src + had - η_ker := Rat.div_mul_cancel hne
      grind
    grind

/-! ## 2. Conditional Algebraic Interface Theorems (Bost Slope & Lifted Product Formulae)

Each theorem below isolates the exact algebraic cancellation or envelope chain under explicit
structural hypotheses (`hLocal`, `hExact`, `hLower`, `hSubadd`, `hUpper`). Those hypotheses are
discharged in upstream `lsernau/abc-lean`, not derived from bare Layers 1 to 3 alone. -/

/-- **Conditional Master Bost Slope Supermodularity for Presentations**
(`Presentation.deg_add_deg_le`, `SlopeInequality.lean:155`).

Given presentations `P` (of `S`), `Q` (of `U`), `Z` (of `S ∩ t⁻¹ U`), `V` (of `t S + U`)
satisfying direct-sum source/kernel matching, kernel-source handoff, denominator propagation,
modular dimension conservation, and local index + pairing supermodularity (`hLocal`),
the heights `η` cancel identically and the adelic degrees obey the Bost slope inequality. -/
theorem presentation_deg_add_deg_le
    {P Q Z V : H.Presentation} {pP pQ pZ pV : Rat}
    (hV_src : H.source V = H.directSum (H.source P) (H.source Q))
    (hZ_ker : H.kernel Z = H.directSum (H.kernel P) (H.kernel Q))
    (hZ_src : H.source Z = H.kernel V)
    (hZ_den : H.logDenom Z = H.logDenom P)
    (hV_den : H.logDenom V = H.logDenom Q)
    (hMod : H.dimS V + H.dimS Z = H.dimS P + H.dimS Q)
    (hLocal : (pP + H.index P) + (pQ + H.index Q) ≤ (pZ + H.index Z) + (pV + H.index V)) :
    H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ ≤
      H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q) := by
  have h1 : H.η (H.source V) = H.η (H.source P) + H.η (H.source Q) := by
    rw [hV_src, H.η_add]
  have h2 : H.η (H.kernel Z) = H.η (H.kernel P) + H.η (H.kernel Q) := by
    rw [hZ_ker, H.η_add]
  have h3 : H.η (H.source Z) = H.η (H.kernel V) := congrArg H.η hZ_src
  have hbilin :
      -H.logDenom P * H.dimS P - H.logDenom Q * H.dimS Q =
        -H.logDenom P * H.dimS Z - H.logDenom Q * H.dimS V +
          (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q) := by
    grind
  unfold adelicPresentationDeg deg
  rw [h1, h2, h3, hZ_den, hV_den]
  grind

/-- Equal-denominator specialization: supermodularity without denominator slack. -/
theorem presentation_deg_add_deg_le_eq_denom
    {P Q Z V : H.Presentation} {pP pQ pZ pV : Rat}
    (hV_src : H.source V = H.directSum (H.source P) (H.source Q))
    (hZ_ker : H.kernel Z = H.directSum (H.kernel P) (H.kernel Q))
    (hZ_src : H.source Z = H.kernel V)
    (hDen : H.logDenom P = H.logDenom Q)
    (hZ_den : H.logDenom Z = H.logDenom P)
    (hV_den : H.logDenom V = H.logDenom Q)
    (hMod : H.dimS V + H.dimS Z = H.dimS P + H.dimS Q)
    (hLocal : (pP + H.index P) + (pQ + H.index Q) ≤ (pZ + H.index Z) + (pV + H.index V)) :
    H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ ≤
      H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV := by
  have h := H.presentation_deg_add_deg_le hV_src hZ_ker hZ_src hZ_den hV_den hMod hLocal
  rw [hDen] at h
  grind

/-- **Conditional Row Slope Shape with `+ 1` Slack** (`AdelicModel.slope_inequality_row`,
`Adelic/LocalPairing.lean:81`): given the scaled box inequality (`hExact`) and `dim V ≤ 1`,
recovers the `+ 1` radius-doubling row slope inequality. -/
theorem slope_inequality_row_shape
    {degS degU degZ degV b dimV dimU : Rat}
    (hExact : degS + (degU + b * dimU) ≤ degZ + (degV + (b + 1) * dimV))
    (hDimV : dimV ≤ 1) :
    degS + degU ≤ degZ + degV + b * (dimV - dimU) + 1 := by
  grind

end BareAdelicHeight

/-- **Conditional Cone-Sum Product Formula** (`IsLocalSum.lipschitzHeight_coneAdd_sub_le`,
`Lift/Height/Lipschitz.lean:472`).

For any subadditive shifted Lipschitz height envelope `HT` bracketed between `H Λ - T` and
`H (Λ + 2G) - T`, the local pairing gain `T x + T y - T (x ∔ y)` is bounded above by the
sum of heights at constant `Λ + 2G`. -/
theorem lipschitz_product_formula {X : Type} (coneAdd : X → X → X)
    (H : Rat → X → Rat) (HT : Rat → X → Rat) (T : X → Rat) (Λ G : Rat) (x y : X)
    (hLower : H Λ (coneAdd x y) - T (coneAdd x y) ≤ HT (Λ + G) (coneAdd x y))
    (hSubadd : HT (Λ + G) (coneAdd x y) ≤ HT (Λ + G) x + HT (Λ + G) y)
    (hUpperX : HT (Λ + G) x ≤ H (Λ + 2 * G) x - T x)
    (hUpperY : HT (Λ + G) y ≤ H (Λ + 2 * G) y - T y) :
    H Λ (coneAdd x y) + (T x + T y - T (coneAdd x y)) ≤
      H (Λ + 2 * G) x + H (Λ + 2 * G) y := by
  grind

/-- **Conditional Meet/Join Submodularity Formula** (`lipschitzHeight_inf_add_sup_le`,
`Lift/Height/Lipschitz.lean:566`).

Matches the exact upstream shape for `x ⊓ y` and `x ⊔ y` (distinct from `coneAdd`): two
Lipschitz constants `Λ, Λ'` on the left, the 4-term `submodularGap = T x + T y - T (x ⊔ y) -
T (x ⊓ y)`, and enlarged constant `Λ + Λ' + 3 * G` on the right, proved from the witness
submodularity inequality and the `1`-Lipschitz / `3 G`-Lipschitz movement bounds. -/
theorem lipschitz_submodularity_formula {X : Type} (infOp supOp : X → X → X)
    (H : Rat → X → Rat) (T : X → Rat) (Λ Λ' G : Rat) (x y ξ η : X)
    (c c' D : Rat)
    (hWitness : H Λ (infOp ξ η) + H Λ' (supOp ξ η) +
        (T ξ + T η - T (supOp ξ η) - T (infOp ξ η)) ≤ c + c')
    (hMoveInf : H Λ (infOp x y) ≤ H Λ (infOp ξ η) + Λ * D)
    (hMoveSup : H Λ' (supOp x y) ≤ H Λ' (supOp ξ η) + Λ' * D)
    (hMoveGap : (T x + T y - T (supOp x y) - T (infOp x y)) ≤
        (T ξ + T η - T (supOp ξ η) - T (infOp ξ η)) + 3 * G * D)
    (hEnv : c + c' + (Λ + Λ' + 3 * G) * D ≤
        H (Λ + Λ' + 3 * G) x + H (Λ + Λ' + 3 * G) y) :
    H Λ (infOp x y) + H Λ' (supOp x y) +
        (T x + T y - T (supOp x y) - T (infOp x y)) ≤
      H (Λ + Λ' + 3 * G) x + H (Λ + Λ' + 3 * G) y := by
  grind

end BareDefinition
