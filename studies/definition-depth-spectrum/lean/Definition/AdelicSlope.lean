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

end BareAdelicHeight

/-! ## 1b. Summing Genuine Local Losses Over a Finite Set of Places -/

/-- One weighted place over a shared generic-fibre rank module `R`: a place module `P`,
an integral structure `L` linking `P` to `R`, and a positive weight `w > 0`. -/
structure WeightedPlace {M : MatrixAction} (R : BareRankModule M) where
  P : BarePlaceModule M
  L : BareIntegralStructure M P R
  weight : Rat
  weight_pos : 0 < weight

/-- A matrix `t` is integral at every place in a finite list. -/
def allIntegral {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι) : Prop :=
  ∀ p, p ∈ places → p.L.integral t

/-- Sum of positive place weights across a finite list of places. -/
def totalWeight {M : MatrixAction} {R : BareRankModule M} :
    List (WeightedPlace R) → Rat
  | [] => 0
  | p :: ps => p.weight + totalWeight ps

theorem totalWeight_nonneg {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) : 0 ≤ totalWeight places := by
  induction places with
  | nil => simp [totalWeight]
  | cons p ps ih =>
    simp only [totalWeight]
    have hp := p.weight_pos
    grind

/-- Weighted sum of genuine Layer 3 truncated local indices across a finite list of places
over the same generic-fibre `BareRankModule R` (`GlobalLattices.index`,
`Model/Adelic/Lattices/Defs.lean:74`). -/
def totalTruncatedIndex {M : MatrixAction} {R : BareRankModule M} :
    List (WeightedPlace R) → {ι κ : M.Arity} → M.Mat κ ι → R.Obj ι → Nat → Rat
  | [], _, _, _, _, _ => 0
  | p :: ps, _, _, t, S, n =>
    p.weight * p.L.truncatedIndex t S n + totalTruncatedIndex ps t S n

theorem totalTruncatedIndex_nonneg {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : allIntegral places t) (n : Nat) :
    0 ≤ totalTruncatedIndex places t S n := by
  induction places with
  | nil =>
    simp only [totalTruncatedIndex]
    grind
  | cons p ps ih =>
    simp only [totalTruncatedIndex]
    have hp := p.L.truncatedIndex_nonneg t S (ht p (List.Mem.head ps)) n
    have hw : 0 ≤ p.weight := by have := p.weight_pos; grind
    have hmul : 0 ≤ p.weight * p.L.truncatedIndex t S n := Rat.mul_nonneg hw hp
    have hrest := ih (fun q hq => ht q (List.Mem.tail p hq))
    grind

theorem totalTruncatedIndex_zero_depth {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : allIntegral places t) :
    totalTruncatedIndex places t S 0 = 0 := by
  induction places with
  | nil => rfl
  | cons p ps ih =>
    simp only [totalTruncatedIndex]
    rw [p.L.truncatedIndex_zero_depth t S (ht p (List.Mem.head ps)),
      ih (fun q hq => ht q (List.Mem.tail p hq))]
    grind

theorem totalTruncatedIndex_of_map_bot {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : allIntegral places t) (hzero : R.map t S = R.bot κ) (n : Nat) :
    totalTruncatedIndex places t S n = 0 := by
  induction places with
  | nil => rfl
  | cons p ps ih =>
    simp only [totalTruncatedIndex]
    rw [p.L.truncatedIndex_of_map_bot t S (ht p (List.Mem.head ps)) hzero n,
      ih (fun q hq => ht q (List.Mem.tail p hq))]
    grind

theorem totalTruncatedIndex_mono {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : allIntegral places t) {n m : Nat} (h : n ≤ m) :
    totalTruncatedIndex places t S n ≤ totalTruncatedIndex places t S m := by
  induction places with
  | nil =>
    simp only [totalTruncatedIndex]
    grind
  | cons p ps ih =>
    simp only [totalTruncatedIndex]
    have hm := p.L.truncatedIndex_mono t S (ht p (List.Mem.head ps)) h
    have hw : 0 ≤ p.weight := by have := p.weight_pos; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hm hw
    have hrest := ih (fun q hq => ht q (List.Mem.tail p hq))
    grind

/-- Summing the Layer 3 depth-increment upper bound across a finite set of places. -/
theorem totalTruncatedIndex_sub_le {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : allIntegral places t) {n m : Nat} (h : n ≤ m) :
    totalTruncatedIndex places t S m - totalTruncatedIndex places t S n ≤
      totalWeight places * (((m - n : Nat) : Rat) * R.val (R.map t S)) := by
  induction places with
  | nil =>
    simp only [totalTruncatedIndex, totalWeight]
    grind
  | cons p ps ih =>
    simp only [totalTruncatedIndex, totalWeight]
    have hsub := p.L.truncatedIndex_sub_le t S (ht p (List.Mem.head ps)) h
    have hw : 0 ≤ p.weight := by have := p.weight_pos; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hsub hw
    have hrest := ih (fun q hq => ht q (List.Mem.tail p hq))
    grind

theorem totalTruncatedIndex_map_le {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ ρ : M.Arity}
    (u : M.Mat ρ κ) (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : allIntegral places t) (n : Nat) :
    totalTruncatedIndex places u (R.map t S) n ≤
      totalTruncatedIndex places (M.compMat u t) S n := by
  induction places with
  | nil =>
    simp only [totalTruncatedIndex]
    grind
  | cons p ps ih =>
    simp only [totalTruncatedIndex]
    have hm := p.L.truncatedIndex_map_le u t S (ht p (List.Mem.head ps)) n
    have hw : 0 ≤ p.weight := by have := p.weight_pos; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hm hw
    have hrest := ih (fun q hq => ht q (List.Mem.tail p hq))
    grind

theorem totalTruncatedIndex_comp_le {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ ρ : M.Arity}
    (u : M.Mat ρ κ) (t : M.Mat κ ι) (S : R.Obj ι)
    (hu : allIntegral places u) (ht : allIntegral places t) (n : Nat) :
    totalTruncatedIndex places (M.compMat u t) S n ≤
      totalTruncatedIndex places u (R.map t S) n + totalTruncatedIndex places t S n := by
  induction places with
  | nil =>
    simp only [totalTruncatedIndex]
    grind
  | cons p ps ih =>
    simp only [totalTruncatedIndex]
    have hc := p.L.truncatedIndex_comp_le u t S
      (hu p (List.Mem.head ps)) (ht p (List.Mem.head ps)) n
    have hw : 0 ≤ p.weight := by have := p.weight_pos; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hc hw
    have hrest := ih (fun q hq => hu q (List.Mem.tail p hq))
      (fun q hq => ht q (List.Mem.tail p hq))
    grind

/-- Every individual place's weighted index is bounded by the finite-place total sum. -/
theorem mem_place_le_totalTruncatedIndex {M : MatrixAction} {R : BareRankModule M}
    {places : List (WeightedPlace R)} {p : WeightedPlace R} (hp : p ∈ places)
    {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : allIntegral places t) (n : Nat) :
    p.weight * p.L.truncatedIndex t S n ≤ totalTruncatedIndex places t S n := by
  induction places with
  | nil => cases hp
  | cons q qs ih =>
    simp only [totalTruncatedIndex]
    cases hp with
    | head =>
      have hrest := totalTruncatedIndex_nonneg qs t S
        (fun r hr => ht r (List.Mem.tail p hr)) n
      grind
    | tail _ hmem =>
      have hq := q.L.truncatedIndex_nonneg t S (ht q (List.Mem.head qs)) n
      have hw : 0 ≤ q.weight := by have := q.weight_pos; grind
      have hmul : 0 ≤ q.weight * q.L.truncatedIndex t S n := Rat.mul_nonneg hw hq
      have hrest := ih hmem (fun r hr => ht r (List.Mem.tail q hr))
      grind

namespace BareAdelicHeight

variable (H : BareAdelicHeight)

/-- Zero-image degree vanishes when the presentation index is the weighted sum over any
finite set of places. -/
theorem finitePlaces_bot_deg_eq_zero {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : allIntegral places t) (n : Nat)
    (obj : R.Obj ι → H.DefObj) (Q : H.Presentation)
    (src : H.source Q = obj S) (ker : H.kernel Q = obj (R.infKer S t))
    (dim : H.dimS Q = R.val (R.map t S))
    (idx : H.index Q = totalTruncatedIndex places t S n)
    (zero : R.map t S = R.bot κ) : H.deg Q = 0 := by
  have rn := R.rank_nullity t S
  rw [zero, R.val_bot] at rn dim
  have eq : R.infKer S t = S :=
    R.eq_of_val_le (R.mem_infComap_self S t (R.bot κ)).1 (by grind)
  apply H.deg_eq_zero_of_bot Q _ dim
  · rw [idx, totalTruncatedIndex_of_map_bot places t S ht zero n]
  · rw [ker, src, eq]

/-- A uniform-in-depth height budget bounds the finite-place weighted loss sum at every depth. -/
theorem totalTruncatedIndex_le_of_height_bound {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (Q : H.Presentation)
    (total_le : ∀ n, totalTruncatedIndex places t S n ≤ H.index Q) (n : Nat) :
    totalTruncatedIndex places t S n ≤
      H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q) := by
  have hQ := H.η_kernel_add_index_le Q
  have hn := total_le n
  grind

/-- Every individual place in the finite sum inherits the uniform-in-depth height budget. -/
theorem place_truncatedIndex_le_of_height_bound {M : MatrixAction} {R : BareRankModule M}
    {places : List (WeightedPlace R)} {p : WeightedPlace R} (hp : p ∈ places)
    {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι) (ht : allIntegral places t)
    (Q : H.Presentation)
    (total_le : ∀ n, totalTruncatedIndex places t S n ≤ H.index Q) (n : Nat) :
    p.L.truncatedIndex t S n ≤
      (H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q)) / p.weight := by
  refine H.truncatedIndex_le_of_height_bound p.L t S Q p.weight_pos ?_ n
  intro m
  have h1 := mem_place_le_totalTruncatedIndex hp t S ht m
  have h2 := total_le m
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

/-- Connecting four presentations whose indices are finite-place weighted sums at depth `n`
directly into `presentation_gap`. -/
theorem finitePlaces_presentation_gap {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) (n : Nat)
    {ιP κP ιQ κQ ιZ κZ ιV κV : M.Arity}
    (tP : M.Mat κP ιP) (SP : R.Obj ιP)
    (tQ : M.Mat κQ ιQ) (SQ : R.Obj ιQ)
    (tZ : M.Mat κZ ιZ) (SZ : R.Obj ιZ)
    (tV : M.Mat κV ιV) (SV : R.Obj ιV)
    {P Q Z V : H.Presentation} {pP pQ pZ pV : Rat}
    (hV_src : H.source V = H.directSum (H.source P) (H.source Q))
    (hZ_ker : H.kernel Z = H.directSum (H.kernel P) (H.kernel Q))
    (hZ_src : H.source Z = H.kernel V)
    (hZ_den : H.logDenom Z = H.logDenom P)
    (hV_den : H.logDenom V = H.logDenom Q)
    (hMod : H.dimS V + H.dimS Z = H.dimS P + H.dimS Q)
    (hIdxP : H.index P = totalTruncatedIndex places tP SP n)
    (hIdxQ : H.index Q = totalTruncatedIndex places tQ SQ n)
    (hIdxZ : H.index Z = totalTruncatedIndex places tZ SZ n)
    (hIdxV : H.index V = totalTruncatedIndex places tV SV n) :
    H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q) -
        (H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ) =
      (pZ + totalTruncatedIndex places tZ SZ n) + (pV + totalTruncatedIndex places tV SV n) -
        ((pP + totalTruncatedIndex places tP SP n) + (pQ + totalTruncatedIndex places tQ SQ n)) := by
  rw [H.presentation_gap hV_src hZ_ker hZ_src hZ_den hV_den hMod, hIdxP, hIdxQ, hIdxZ, hIdxV]

/-- A negative local difference on four compatible finite-place presentations strictly refutes
the Bost slope inequality for that choice of pairings. -/
theorem finitePlaces_slope_fails_of_neg_local_gap {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) (n : Nat)
    {ιP κP ιQ κQ ιZ κZ ιV κV : M.Arity}
    (tP : M.Mat κP ιP) (SP : R.Obj ιP)
    (tQ : M.Mat κQ ιQ) (SQ : R.Obj ιQ)
    (tZ : M.Mat κZ ιZ) (SZ : R.Obj ιZ)
    (tV : M.Mat κV ιV) (SV : R.Obj ιV)
    {P Q Z V : H.Presentation} {pP pQ pZ pV : Rat}
    (hV_src : H.source V = H.directSum (H.source P) (H.source Q))
    (hZ_ker : H.kernel Z = H.directSum (H.kernel P) (H.kernel Q))
    (hZ_src : H.source Z = H.kernel V)
    (hZ_den : H.logDenom Z = H.logDenom P)
    (hV_den : H.logDenom V = H.logDenom Q)
    (hMod : H.dimS V + H.dimS Z = H.dimS P + H.dimS Q)
    (hIdxP : H.index P = totalTruncatedIndex places tP SP n)
    (hIdxQ : H.index Q = totalTruncatedIndex places tQ SQ n)
    (hIdxZ : H.index Z = totalTruncatedIndex places tZ SZ n)
    (hIdxV : H.index V = totalTruncatedIndex places tV SV n)
    (hNeg : (pZ + totalTruncatedIndex places tZ SZ n) + (pV + totalTruncatedIndex places tV SV n) <
      (pP + totalTruncatedIndex places tP SP n) + (pQ + totalTruncatedIndex places tQ SQ n)) :
    ¬ (H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ ≤
      H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q)) := by
  have hgap := H.finitePlaces_presentation_gap places n tP SP tQ SQ tZ SZ tV SV
    (pP := pP) (pQ := pQ) (pZ := pZ) (pV := pV)
    hV_src hZ_ker hZ_src hZ_den hV_den hMod hIdxP hIdxQ hIdxZ hIdxV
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

/-- Running minimum of `c - T ξ + Λ * d x ξ` over a finite witness list. -/
def listMinAux {X : Type} (d : X → X → Rat) (T : X → Rat) (Λ : Rat)
    (x : X) (acc : Rat) : List (X × Rat) → Rat
  | [] => acc
  | (ξ, c) :: rest =>
    let v := c - T ξ + Λ * d x ξ
    listMinAux d T Λ x (if v ≤ acc then v else acc) rest

/-- Constructive rational envelope for any nonempty finite witness list `w₀ :: ws`:
`listEnvelope d T Λ w₀ ws x = min_{(ξ, c) ∈ w₀ :: ws} (c - T ξ + Λ * d x ξ)`. -/
def listEnvelope {X : Type} (d : X → X → Rat) (T : X → Rat) (Λ : Rat)
    (w₀ : X × Rat) (ws : List (X × Rat)) (x : X) : Rat :=
  listMinAux d T Λ x (w₀.2 - T w₀.1 + Λ * d x w₀.1) ws

private theorem le_listMinAux_iff {X : Type} (d : X → X → Rat) (T : X → Rat) (Λ : Rat)
    (x : X) : ∀ (ws : List (X × Rat)) (acc a : Rat),
    a ≤ listMinAux d T Λ x acc ws ↔
      a ≤ acc ∧ ∀ ξ c, (ξ, c) ∈ ws → a ≤ c - T ξ + Λ * d x ξ
  | [], acc, a => by
    simp [listMinAux]
  | (ξ₀, c₀) :: rest, acc, a => by
    simp only [listMinAux]
    rw [le_listMinAux_iff d T Λ x rest]
    constructor
    · rintro ⟨hmin, hrest⟩
      have hle_acc : a ≤ acc := by split at hmin <;> grind
      have hle_v : a ≤ c₀ - T ξ₀ + Λ * d x ξ₀ := by split at hmin <;> grind
      refine ⟨hle_acc, ?_⟩
      intro ξ c hmem
      cases hmem with
      | head => exact hle_v
      | tail _ htail => exact hrest ξ c htail
    · rintro ⟨hacc, hall⟩
      have hv := hall ξ₀ c₀ (List.Mem.head rest)
      refine ⟨by split <;> grind, ?_⟩
      intro ξ c hmem
      exact hall ξ c (List.Mem.tail _ hmem)

/-- Any nonempty finite witness list realizes `IsEnvelope` constructively over `Rat`. -/
theorem listEnvelope_isEnvelope {X : Type} (d : X → X → Rat) (T : X → Rat) (Λ : Rat)
    (w₀ : X × Rat) (ws : List (X × Rat)) :
    IsEnvelope (fun ξ c => (ξ, c) ∈ w₀ :: ws) d (listEnvelope d T Λ w₀ ws) T Λ := by
  intro x a
  unfold listEnvelope
  rw [le_listMinAux_iff]
  constructor
  · rintro ⟨h0, hrest⟩ ξ c hmem
    cases hmem with
    | head => exact h0
    | tail _ htail => exact hrest ξ c htail
  · intro hall
    refine ⟨hall w₀.1 w₀.2 (List.Mem.head ws), ?_⟩
    intro ξ c hmem
    exact hall ξ c (List.Mem.tail _ hmem)

/-- Every finite-list envelope is `Λ`-Lipschitz whenever `Λ ≥ 0` and `d` obeys the triangle
inequality. -/
theorem listEnvelope_lip {X : Type} {d : X → X → Rat} (T : X → Rat) {Λ : Rat}
    (hΛ : 0 ≤ Λ) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (w₀ : X × Rat) (ws : List (X × Rat)) (x y : X) :
    listEnvelope d T Λ w₀ ws x - listEnvelope d T Λ w₀ ws y ≤ Λ * d x y := by
  have henv := listEnvelope_isEnvelope d T Λ w₀ ws
  have hle : listEnvelope d T Λ w₀ ws x - Λ * d x y ≤ listEnvelope d T Λ w₀ ws y := by
    apply (henv y _).mpr
    intro ξ c hmem
    have hx := (henv x _).mp Rat.le_refl ξ c hmem
    have htri' := Rat.mul_le_mul_of_nonneg_left (htri x y ξ) hΛ
    grind
  grind

/-- At any listed witness `(ξ, c)`, the finite-list envelope is at most `c - T ξ` whenever
`d ξ ξ = 0`. -/
theorem listEnvelope_le_cost {X : Type} {d : X → X → Rat} (T : X → Rat) (Λ : Rat)
    (hself : ∀ x, d x x = 0) (w₀ : X × Rat) (ws : List (X × Rat))
    {ξ : X} {c : Rat} (hmem : (ξ, c) ∈ w₀ :: ws) :
    listEnvelope d T Λ w₀ ws ξ ≤ c - T ξ := by
  have h := (listEnvelope_isEnvelope d T Λ w₀ ws ξ _).mp Rat.le_refl ξ c hmem
  rw [hself ξ] at h
  grind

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
