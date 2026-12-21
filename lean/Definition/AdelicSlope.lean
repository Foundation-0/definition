/-!
# Bare Adelic Heights, Bost Slope Supermodularity, and the Product Formula

Minimal-axiom formalization of the height and presentation degree core of `AdelicModel`
(`lsernau/abc-lean/src/New/Model/Adelic/Defs.lean`, `Degree/SlopeInequality.lean`,
`LocalPairing.lean`, and `Lift/Height/Lipschitz.lean`).

This isolates the exact algebraic spine that feeds both the Castelnuovo-Severi branch
(RH, GRH, ERH, Artin) and the Witt vanishing branch (`abc`, Vojta, Mordell, Faltings).
-/

namespace BareDefinition

/-- Minimal-axiom height and presentation system mimicking `AdelicModel.η`,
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

/-- **Master Bost Slope Supermodularity for Presentations**
(`Presentation.deg_add_deg_le`, `SlopeInequality.lean:155`).

Given presentations `P` (of `S`), `Q` (of `U`), `Z` (of `S ∩ t⁻¹ U`), `V` (of `t S + U`)
satisfying:
1. Direct-sum source for `V`: `V.source = P.source ⊕ Q.source`,
2. Direct-sum kernel for `Z`: `Z.kernel = P.kernel ⊕ Q.kernel`,
3. Kernel-source handoff: `Z.source = V.kernel`,
4. Denominator propagation: `Z.logDenom = P.logDenom` and `V.logDenom = Q.logDenom`,
5. Modular law for dimensions: `dim V + dim Z = dim S + dim U`,
6. Local index + pairing supermodularity: `i_P + i_Q <= i_Z + i_V`,

the heights `η` cancel identically and the adelic degrees satisfy the Bost slope inequality. -/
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

/-- Equal-denominator specialization: exact supermodularity without denominator slack. -/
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

/-- Row slope inequality with radius-doubling slack `+ 1` (`slope_inequality_row`,
`LocalPairing.lean:81`). -/
theorem slope_inequality_row_shape
    {degS degU degZ degV b dimV dimU : Rat}
    (hExact : degS + (degU + b * dimU) ≤ degZ + (degV + (b + 1) * dimV))
    (hDimV : dimV ≤ 1) :
    degS + degU ≤ degZ + degV + b * (dimV - dimU) + 1 := by
  grind

end BareAdelicHeight

/-- **Abstract Product Formula on the Filtration Cone**
(`IsLocalSum.lipschitzHeight_coneAdd_sub_le`, `Lift/Height/Lipschitz.lean:472`).

For any subadditive shifted Lipschitz height envelope `H_T` bracketed between `H Λ - T` and
`H (Λ + 2G) - T`, local pairing gains `T x + T y - T (x ∔ y)` are bounded above by the
sum of heights. -/
theorem lipschitz_product_formula {X : Type} (coneAdd : X → X → X)
    (H : Rat → X → Rat) (HT : Rat → X → Rat) (T : X → Rat) (Λ G : Rat) (x y : X)
    (hLower : H Λ (coneAdd x y) - T (coneAdd x y) ≤ HT (Λ + G) (coneAdd x y))
    (hSubadd : HT (Λ + G) (coneAdd x y) ≤ HT (Λ + G) x + HT (Λ + G) y)
    (hUpperX : HT (Λ + G) x ≤ H (Λ + 2 * G) x - T x)
    (hUpperY : HT (Λ + G) y ≤ H (Λ + 2 * G) y - T y) :
    H Λ (coneAdd x y) + (T x + T y - T (coneAdd x y)) ≤
      H (Λ + 2 * G) x + H (Λ + 2 * G) y := by
  grind

end BareDefinition
