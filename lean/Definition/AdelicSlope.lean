import Definition.PlaceLattices

/-!
# Comparing heights

A height limits how much a matrix can lose. When we compare four related
presentations of subspaces, the heights cancel. What remains depends on
the losses and the local pairings.

`presentation_gap` gives this identity. The height bound is an input.
`IsEnvelope` compares costs by their greatest lower bound. The last proofs
still require inequalities on witnesses or on a shifted envelope.
References are to `lsernau/abc-lean@6b1a33c` under `src/New/`.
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
Matches `AdelicModel.Presentation.deg` (`Model/Adelic/Degree/SlopeInequality.lean:89`). -/
def deg (P : H.Presentation) : Rat :=
  H.η (H.kernel P) + H.index P - H.η (H.source P) - H.logDenom P * H.dimS P

/-- Presentation degree with local lattice pairing adjustment `pairVal`. -/
def adelicPresentationDeg (P : H.Presentation) (pairVal : Rat) : Rat :=
  H.deg P + pairVal

/-- Upper bound by Hadamard size (`Presentation.deg_le`, `Model/Adelic/Degree/SlopeInequality.lean:125`). -/
theorem deg_le_hadamard (P : H.Presentation) :
    H.deg P ≤ H.hadamardSize P - H.logDenom P * H.dimS P := by
  have h := H.η_kernel_add_index_le P
  unfold deg
  grind

/-- **Zero-subspace degree vanishes** (`Presentation.deg_eq_zero`, `Model/Adelic/Degree/SlopeInequality.lean:132`):
for a presentation of `⊥` (`kernel P = source P`, `dimS P = 0`, `index P = 0`), `deg P = 0`. -/
theorem deg_eq_zero_of_bot (P : H.Presentation)
    (hKer : H.kernel P = H.source P) (hDim : H.dimS P = 0) (hIdx : H.index P = 0) :
    H.deg P = 0 := by
  unfold deg
  rw [hKer, hDim, hIdx]
  grind

/-- A presentation with actual source `S`, kernel, image dimension and
weighted local index. The zero-image condition suffices even for nonzero `S`. -/
theorem singlePlace_bot_deg_eq_zero {M : MatrixAction} {P : BarePlaceModule M}
    {R : BareRankModule M} (L : BareIntegralStructure M P R)
    {ι κ} (t : M.Mat κ ι) (S : R.Obj ι) (ht : L.integral t) (n : Nat) (w : Rat)
    (obj : R.Obj ι → H.DefObj) (Q : H.Presentation)
    (src : H.source Q = obj S) (ker : H.kernel Q = obj (R.infKer S t))
    (dim : H.dimS Q = R.val (R.map t S))
    (idx : H.index Q = w * L.truncatedIndex t S n)
    (zero : R.map t S = R.bot κ) : H.deg Q = 0 := by
  have rn := R.rank_nullity t S
  rw [zero, R.val_bot] at rn dim
  have eq : R.infKer S t = S :=
    R.eq_of_val_le (R.mem_infComap_self S t (R.bot κ)).1 (by grind)
  apply H.deg_eq_zero_of_bot Q _ dim
  · rw [idx, L.truncatedIndex_of_map_bot t S ht zero n, Rat.mul_zero]
  · rw [ker, src, eq]

/-- Any positive-weight contribution bounded by the presentation index inherits
the height bound. The weight and the right side can be fixed for all depths.
Compare `Model/Adelic/Degree/SlopeInequality.lean:53`. -/
theorem truncatedIndex_le_of_height_bound {M : MatrixAction} {P : BarePlaceModule M}
    {R : BareRankModule M} (L : BareIntegralStructure M P R)
    {ι κ} (t : M.Mat κ ι) (S : R.Obj ι) (Q : H.Presentation)
    {w : Rat} (hw : 0 < w)
    (local_le : ∀ n, w * L.truncatedIndex t S n ≤ H.index Q) (n : Nat) :
    L.truncatedIndex t S n ≤
      (H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q)) / w := by
  apply Rat.not_lt.mp
  rw [Rat.div_lt_iff' hw]
  have := H.η_kernel_add_index_le Q
  have := local_le n
  grind

/-! ## 2. Presentation algebra -/

/-- The degree defect equals the local defect
(`Presentation.deg_add_deg_le`, `Model/Adelic/Degree/SlopeInequality.lean:174`).

Given presentations `P` (of `S`), `Q` (of `U`), `Z` (of `S ∩ t⁻¹ U`), `V` (of `t S + U`)
satisfying direct-sum source/kernel matching, kernel-source handoff, denominator propagation,
modular dimension conservation, the heights cancel. The sign of the remaining
index and pairing difference requires a separate local inequality. -/
theorem presentation_gap
    {P Q Z V : H.Presentation} {pP pQ pZ pV : Rat}
    (hV_src : H.source V = H.directSum (H.source P) (H.source Q))
    (hZ_ker : H.kernel Z = H.directSum (H.kernel P) (H.kernel Q))
    (hZ_src : H.source Z = H.kernel V)
    (hZ_den : H.logDenom Z = H.logDenom P)
    (hV_den : H.logDenom V = H.logDenom Q)
    (hMod : H.dimS V + H.dimS Z = H.dimS P + H.dimS Q)
    : H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q) -
        (H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ) =
      (pZ + H.index Z) + (pV + H.index V) - ((pP + H.index P) + (pQ + H.index Q)) := by
  have h1 : H.η (H.source V) = H.η (H.source P) + H.η (H.source Q) := by
    rw [hV_src, H.η_add]
  have h2 : H.η (H.kernel Z) = H.η (H.kernel P) + H.η (H.kernel Q) := by
    rw [hZ_ker, H.η_add]
  have h3 : H.η (H.source Z) = H.η (H.kernel V) := congrArg H.η hZ_src
  unfold adelicPresentationDeg deg
  rw [h1, h2, h3, hZ_den, hV_den]
  grind

/-- A nonnegative local defect gives the presentation inequality. -/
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
  have := H.presentation_gap (pP := pP) (pQ := pQ) (pZ := pZ) (pV := pV)
    hV_src hZ_ker hZ_src hZ_den hV_den hMod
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

/-- The scaled box inequality is an input. Rank normalization bounds the
cost of doubling the radius in a one-dimensional target by one.
Compare `Model/Adelic/LocalPairing.lean:81`. -/
theorem slope_inequality_row_shape {M : MatrixAction} (R : BareRankModule M)
    {ι κ} (hκ : M.card κ = 1) (S : R.Obj ι) (r : M.Mat κ ι) (U : R.Obj κ)
    (d : R.Obj ι → Rat) (e : R.Obj κ → Rat) (b : Rat)
    (scaled : d S + (e U + b * R.val U) ≤ d (R.infComap S r U) +
      (e (R.mapSup S r U) + (b + 1) * R.val (R.mapSup S r U))) :
    d S + e U ≤ d (R.infComap S r U) + e (R.mapSup S r U) +
      b * (R.val (R.mapSup S r U) - R.val U) + 1 := by
  have bound := R.val_le_card (R.mapSup S r U)
  rw [hκ] at bound
  grind

end BareAdelicHeight

/-! ## 3. Passing from witnesses to height envelopes

`IsEnvelope` says that the height is the greatest lower bound of the costs.
Over the rationals existence is a hypothesis. No minimizer is required.
See `Lift/Height/Lipschitz.lean:101,479,509,555`.
-/

def IsEnvelope {X : Type} (W : X → Rat → Prop) (d : X → X → Rat)
    (H T : X → Rat) (Λ : Rat) : Prop :=
  ∀ x a, a ≤ H x ↔ ∀ ξ c, W ξ c → a ≤ c - T ξ + Λ * d x ξ

/-- Compare the shifted and unshifted envelopes using only the variation
of `T`. Subadditivity of the shifted envelope remains an input. -/
theorem lipschitz_product_formula {X : Type} (add : X → X → X)
    {W : X → Rat → Prop} {d : X → X → Rat} {H HT H' T : X → Rat} {Λ G : Rat}
    (low : IsEnvelope W d H (fun _ => 0) Λ)
    (shift : IsEnvelope W d HT T (Λ + G))
    (high : IsEnvelope W d H' (fun _ => 0) (Λ + 2 * G))
    (lip : ∀ x y, T x - T y ≤ G * d x y ∧ T y - T x ≤ G * d x y)
    (subadd : ∀ x y, HT (add x y) ≤ HT x + HT y) (x y : X) :
    H (add x y) + (T x + T y - T (add x y)) ≤ H' x + H' y := by
  have lower (z) : H z - T z ≤ HT z := by
    apply (shift z _).mpr
    intro ξ c h
    have := (low z _).mp Rat.le_refl ξ c h
    have := (lip z ξ).2
    grind
  have upper (z) : HT z + T z ≤ H' z := by
    apply (high z _).mpr
    intro ξ c h
    have := (shift z _).mp Rat.le_refl ξ c h
    have := (lip z ξ).1
    grind
  have := lower (add x y)
  have := upper x
  have := upper y
  have := subadd x y
  grind

/-- Extend the meet/join inequality from pairs of witnesses to arbitrary
points. Each operation moves by at most the sum of the input distances. -/
theorem lipschitz_submodularity_formula {X : Type} (meet join : X → X → X)
    {W : X → Rat → Prop} {d : X → X → Rat} {H H' H'' T : X → Rat} {Λ Λ' G : Rat}
    (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hG : 0 ≤ G)
    (env : IsEnvelope W d H'' (fun _ => 0) (Λ + Λ' + 3 * G))
    (lip : ∀ x y, H x - H y ≤ Λ * d x y)
    (lip' : ∀ x y, H' x - H' y ≤ Λ' * d x y)
    (localLip : ∀ x y, T x - T y ≤ G * d x y ∧ T y - T x ≤ G * d x y)
    (contract : ∀ x y ξ η, d (meet x y) (meet ξ η) ≤ d x ξ + d y η ∧
      d (join x y) (join ξ η) ≤ d x ξ + d y η)
    (witness : ∀ ξ c η c', W ξ c → W η c' →
      H (meet ξ η) + H' (join ξ η) + (T ξ + T η - T (join ξ η) - T (meet ξ η)) ≤ c + c')
    (x y : X) :
    H (meet x y) + H' (join x y) + (T x + T y - T (join x y) - T (meet x y)) ≤
      H'' x + H'' y := by
  rw [Rat.le_add_iff_sub_le]
  apply (env x _).mpr
  intro ξ c hξ
  rw [← Rat.le_add_iff_sub_le, Rat.add_comm _ (H'' y), Rat.le_add_iff_sub_le]
  apply (env y _).mpr
  intro η c' hη
  obtain ⟨hm, hj⟩ := contract x y ξ η
  have := lip (meet x y) (meet ξ η)
  have := lip' (join x y) (join ξ η)
  have := (localLip x ξ).1
  have := (localLip y η).1
  have := (localLip (meet x y) (meet ξ η)).2
  have := (localLip (join x y) (join ξ η)).2
  have := witness ξ c η c' hξ hη
  have := Rat.mul_le_mul_of_nonneg_left hm hΛ
  have := Rat.mul_le_mul_of_nonneg_left hj hΛ'
  have := Rat.mul_le_mul_of_nonneg_left hm hG
  have := Rat.mul_le_mul_of_nonneg_left hj hG
  grind

end BareDefinition
