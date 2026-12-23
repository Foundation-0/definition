import Definition.Premodule
import Definition.CatZero
import Definition.AdelicSlope

/-!
# Concrete Satisfaction Witnesses and Obstruction Proofs

Non-vacuity witnesses for every layer of the bare root definition:
1. `m3RankModule`: the 5-element modular diamond lattice `M₃` (subspaces of `𝔽₂²` with
   normalized dimension `0, 1/2, 1`), proving the `BareRankModule` axioms are satisfied
   by a non-distributive modular lattice.
2. `tripodCone`: the 3-ray Euclidean tripod (the filtration cone of `𝔽₂²`), proving the
   `BareCatZeroCone` axioms are satisfied AND formally proving both **non-associativity**
   and **non-cancellation** of the cone sum `∔` (Obstruction O1 and the loophole that
   dissolves the classical probability paradox for local-permutation equivariance).
3. `toyAdelicHeight`: a concrete `BareAdelicHeight` model over rational heights, proving
   non-vacuity of the master Bost slope inequality.
-/

namespace BareDefinition

/-! ## 1. Finite Non-Distributive Rank Module Witness (`M₃`, subspaces of `𝔽₂²`) -/

/-- The 5 subspaces of `𝔽₂²`: zero, three distinct lines `L0, L1, L2`, and the whole plane. -/
inductive M3 where
  | bot
  | l0
  | l1
  | l2
  | top
  deriving DecidableEq, Repr

namespace M3

def val : M3 → Rat
  | .bot => 0
  | .l0  => 1 / 2
  | .l1  => 1 / 2
  | .l2  => 1 / 2
  | .top => 1

def le : M3 → M3 → Bool
  | .bot, _ => true
  | _, .top => true
  | a, b => a == b

def sup : M3 → M3 → M3
  | .bot, b => b
  | a, .bot => a
  | .top, _ => .top
  | _, .top => .top
  | .l0, .l0 => .l0
  | .l1, .l1 => .l1
  | .l2, .l2 => .l2
  | _, _ => .top

def inf : M3 → M3 → M3
  | .top, b => b
  | a, .top => a
  | .bot, _ => .bot
  | _, .bot => .bot
  | .l0, .l0 => .l0
  | .l1, .l1 => .l1
  | .l2, .l2 => .l2
  | _, _ => .bot

/-- Action of `1 × 1` matrices over `𝔽₂` (`Bool`: `false = 0`, `true = 1`) on `Unit` arity. -/
def f2UnitAction : MatrixAction where
  Arity := Unit
  card _ := 1
  Mat _ _ := Bool
  idMat _ := true
  compMat a b := a && b
  id_comp := by intro _ _ t; cases t <;> rfl
  comp_id := by intro _ _ t; cases t <;> rfl
  comp_assoc := by intro _ _ _ _ r s t; cases r <;> cases s <;> cases t <;> rfl

def hom : M3 → M3 → Bool → Prop
  | _, _, false => True
  | a, b, true => le a b = true

def mapSup (a : M3) (t : Bool) (b : M3) : M3 :=
  if t then sup a b else b

def infComap (a : M3) (t : Bool) (b : M3) : M3 :=
  if t then inf a b else a

/-- Concrete finite `BareRankModule` witness on the non-distributive lattice `M₃`. -/
def rankModule : BareRankModule f2UnitAction where
  Obj _ := M3
  hom a b t := hom a b t
  mapSup a t b := mapSup a t b
  infComap a t b := infComap a t b
  val a := val a
  one_mem := by intro ι a; cases a <;> simp [hom, le, f2UnitAction]
  mul_mem := by
    intro _ _ _ a b c s t hs ht
    cases a <;> cases b <;> cases c <;> cases s <;> cases t <;> simp_all [hom, le, f2UnitAction]
  mem_mapSup := by
    intro _ _ _ a b y s t
    cases a <;> cases b <;> cases y <;> cases s <;> cases t <;>
      simp [hom, le, mapSup, sup, f2UnitAction]
  mem_infComap := by
    intro _ _ _ a b x s t
    cases a <;> cases b <;> cases x <;> cases s <;> cases t <;>
      simp [hom, le, infComap, inf, f2UnitAction]
  val_mono := by
    intro _ a b h
    cases a <;> cases b <;> simp [hom, le, val, f2UnitAction] at h ⊢ <;> grind
  modular := by
    intro _ _ a t b
    cases a <;> cases t <;> cases b <;> simp [mapSup, infComap, sup, inf, val] <;> grind
  eq_of_val_le := by
    intro _ a b h hv
    cases a <;> cases b <;> simp [hom, le, val, f2UnitAction] at h hv ⊢ <;> grind
  bot _ := .bot
  top _ := .top
  bot_le := by intro ι a; cases a <;> simp [hom, le, f2UnitAction]
  le_top := by intro ι a; cases a <;> simp [hom, le, f2UnitAction]
  val_bot _ := rfl
  val_top _ := rfl

/-- `M₃` is genuinely non-distributive: `l0 ∩ (l1 + l2) = l0 ≠ bot = (l0 ∩ l1) + (l0 ∩ l2)`. -/
theorem non_distributive :
    inf .l0 (sup .l1 .l2) ≠ sup (inf .l0 .l1) (inf .l0 .l2) := by
  decide

end M3

/-! ## 2. CAT(0) Cone Witness: The 3-Ray Tripod (Filtration Cone of `𝔽₂²`) -/

/-- Exact canonical representation of the 3-ray Euclidean tripod over `Rat`:
either the apex `0`, or a positive distance `r > 0` along branch `b ∈ {0, 1, 2}`.
Models filtrations of `𝔽₂²` with jump `+r` on line `L_b` and `-r` on `𝔽₂² / L_b`. -/
inductive Tripod where
  | apex
  | ray (b : Fin 3) (r : Rat) (hr : 0 < r)
  deriving DecidableEq

namespace Tripod

def smul (a : Rat) (_ha : 0 ≤ a) : Tripod → Tripod
  | .apex => .apex
  | .ray b r hr =>
    if h : 0 < a then
      .ray b (a * r) (Rat.mul_pos h hr)
    else
      .apex

def coneAdd : Tripod → Tripod → Tripod
  | .apex, y => y
  | x, .apex => x
  | .ray b1 r1 hr1, .ray b2 r2 hr2 =>
    if b1 = b2 then
      .ray b1 (r1 + r2) (by grind)
    else if h1 : r2 < r1 then
      .ray b1 (r1 - r2) (by grind)
    else if h2 : r1 < r2 then
      .ray b2 (r2 - r1) (by grind)
    else
      .apex

def inner : Tripod → Tripod → Rat
  | .apex, _ => 0
  | _, .apex => 0
  | .ray b1 r1 _, .ray b2 r2 _ =>
    if b1 = b2 then r1 * r2 else -(r1 * r2)

def distSq : Tripod → Tripod → Rat
  | .apex, .apex => 0
  | .apex, .ray _ r _ => r * r
  | .ray _ r _, .apex => r * r
  | .ray b1 r1 _, .ray b2 r2 _ =>
    if b1 = b2 then (r1 - r2) * (r1 - r2) else (r1 + r2) * (r1 + r2)

private theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg hn hn
    grind

private theorem eq_zero_of_mul_self_eq_zero {x : Rat} (h : x * x = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · by_cases hp : 0 < x
    · have := Rat.mul_pos hp hp; grind
    · have hn : 0 < -x := by grind
      have := Rat.mul_pos hn hn; grind

/-- Concrete `BareCatZeroCone` witness on the 3-ray tripod. -/
def cone : BareCatZeroCone Tripod where
  zero := .apex
  smul := smul
  coneAdd := coneAdd
  inner := inner
  distSq := distSq
  distSq_nonneg := by
    intro x y
    cases x with
    | apex =>
      cases y with
      | apex => simp [distSq]
      | ray _ r _ => exact sq_nonneg r
    | ray b1 r1 _ =>
      cases y with
      | apex => exact sq_nonneg r1
      | ray b2 r2 _ =>
        dsimp [distSq]
        split
        · exact sq_nonneg (r1 - r2)
        · exact sq_nonneg (r1 + r2)
  distSq_self := by
    intro x
    cases x with
    | apex => rfl
    | ray b r _ => simp [distSq]; grind
  distSq_comm := by
    intro x y
    cases x with
    | apex => cases y <;> rfl
    | ray b1 r1 _ =>
      cases y with
      | apex => rfl
      | ray b2 r2 _ =>
        dsimp [distSq]
        by_cases h : b1 = b2
        · subst h; simp; grind
        · have h' : b2 ≠ b1 := fun he => h he.symm
          simp [h, h']; grind
  eq_of_distSq_zero := by
    intro x y h
    cases x with
    | apex =>
      cases y with
      | apex => rfl
      | ray b r hr =>
        dsimp [distSq] at h
        have := eq_zero_of_mul_self_eq_zero h
        grind
    | ray b1 r1 hr1 =>
      cases y with
      | apex =>
        dsimp [distSq] at h
        have := eq_zero_of_mul_self_eq_zero h
        grind
      | ray b2 r2 hr2 =>
        dsimp [distSq] at h
        split at h
        · rename_i hb
          subst hb
          have hd := eq_zero_of_mul_self_eq_zero h
          have heq : r1 = r2 := by grind
          subst heq
          rfl
        · have hd := eq_zero_of_mul_self_eq_zero h
          grind
  inner_eq := by
    intro x y
    cases x with
    | apex => cases y <;> simp [inner, distSq] <;> grind
    | ray b1 r1 _ =>
      cases y with
      | apex => simp [inner, distSq]; grind
      | ray b2 r2 _ =>
        dsimp [inner, distSq]
        split <;> grind
  inner_smul_left := by
    intro a ha x y
    cases x with
    | apex => simp [smul, inner]
    | ray b1 r1 hr1 =>
      cases y with
      | apex =>
        dsimp [smul]
        split <;> simp [inner]
      | ray b2 r2 hr2 =>
        dsimp [smul]
        split
        · dsimp [inner]
          split <;> grind
        · have ha0 : a = 0 := by grind
          subst ha0
          simp [inner]
  inner_add_inner_le := by
    intro z x y
    cases z with
    | apex => simp [inner]; grind
    | ray bz rz hrz =>
      cases x with
      | apex => simp [coneAdd, inner]; grind
      | ray b1 r1 hr1 =>
        cases y with
        | apex => simp [coneAdd, inner]; grind
        | ray b2 r2 hr2 =>
          dsimp [coneAdd]
          by_cases h12 : b1 = b2
          · subst h12
            simp only [↓reduceIte, inner]
            split <;> grind
          · simp only [h12, ↓reduceIte]
            by_cases hlt1 : r2 < r1
            · simp only [hlt1, ↓reduceDIte, inner]
              by_cases hz1 : bz = b1
              · subst hz1
                simp only [↓reduceIte, h12]
                grind
              · by_cases hz2 : bz = b2
                · subst hz2
                  simp only [hz1, ↓reduceIte]
                  grind
                · simp only [hz1, hz2, ↓reduceIte]
                  have hpos : 0 < rz * r2 := Rat.mul_pos hrz hr2
                  grind
            · simp only [hlt1, ↓reduceDIte]
              by_cases hlt2 : r1 < r2
              · simp only [hlt2, ↓reduceDIte, inner]
                by_cases hz2 : bz = b2
                · subst hz2
                  have h21 : bz ≠ b1 := fun he => h12 he.symm
                  simp only [h21, ↓reduceIte]
                  grind
                · by_cases hz1 : bz = b1
                  · subst hz1
                    simp only [hz2, ↓reduceIte]
                    grind
                  · simp only [hz1, hz2, ↓reduceIte]
                    have hpos : 0 < rz * r1 := Rat.mul_pos hrz hr1
                    grind
              · simp only [hlt2, ↓reduceDIte, inner]
                have heq : r1 = r2 := by grind
                subst heq
                by_cases hz1 : bz = b1
                · subst hz1
                  simp only [↓reduceIte, h12]
                  grind
                · by_cases hz2 : bz = b2
                  · subst hz2
                    simp only [hz1, ↓reduceIte]
                    grind
                  · simp only [hz1, hz2, ↓reduceIte]
                    have hpos : 0 < rz * r1 := Rat.mul_pos hrz hr1
                    grind
  inner_coneAdd_self_le := by
    intro x y
    cases x with
    | apex => simp [coneAdd, inner]; grind
    | ray b1 r1 hr1 =>
      cases y with
      | apex => simp [coneAdd, inner]; grind
      | ray b2 r2 hr2 =>
        dsimp [coneAdd]
        by_cases h12 : b1 = b2
        · subst h12
          simp only [↓reduceIte, inner]
          grind
        · simp only [h12, ↓reduceIte]
          by_cases hlt1 : r2 < r1
          · simp only [hlt1, ↓reduceDIte, inner, h12]
            grind
          · simp only [hlt1, ↓reduceDIte]
            by_cases hlt2 : r1 < r2
            · simp only [hlt2, ↓reduceDIte, inner, h12]
              grind
            · simp only [hlt2, ↓reduceDIte, inner, h12]
              have heq : r1 = r2 := by grind
              subst heq
              grind

/-- Unit basis ray along branch `b ∈ {0, 1, 2}`. -/
def unitRay (b : Fin 3) : Tripod :=
  .ray b 1 (by decide)

/-- **Strict CAT(0) curvature**: on the tripod, `⟪e₂, e₀⟫ + ⟪e₂, e₁⟫ = -2 < 0 = ⟪e₂, e₀ ∔ e₁⟫`. -/
theorem strict_superadditivity :
    cone.inner (unitRay 2) (unitRay 0) + cone.inner (unitRay 2) (unitRay 1) <
      cone.inner (unitRay 2) (cone.coneAdd (unitRay 0) (unitRay 1)) := by
  simp [cone, unitRay, inner, coneAdd]
  grind

/-- **Formal proof of Non-Cancellation (the Gaussian-model loophole)**:
`e₀ ∔ e₁ = 0 = e₀ ∔ e₂`, yet `e₁ ≠ e₂`.
This is the exact 3-line phenomenon in `Gaussian/Model/Basic.lean:56` that allows
local-permutation equivariance to coexist with Gaussian additivity without collapsing. -/
theorem non_cancellative :
    cone.coneAdd (unitRay 0) (unitRay 1) = cone.coneAdd (unitRay 0) (unitRay 2) ∧
      unitRay 1 ≠ unitRay 2 := by
  constructor
  · simp [cone, unitRay, coneAdd]
  · intro h
    cases h

/-- **Formal proof of Non-Associativity (Obstruction O1)**:
`(e₀ ∔ e₁) ∔ e₂ = e₂ ≠ e₀ = e₀ ∔ (e₁ ∔ e₂)`.
No group action or path-independent reversible subtraction exists on `∔`. -/
theorem non_associative :
    cone.coneAdd (cone.coneAdd (unitRay 0) (unitRay 1)) (unitRay 2) ≠
      cone.coneAdd (unitRay 0) (cone.coneAdd (unitRay 1) (unitRay 2)) := by
  simp [cone, unitRay, coneAdd]

end Tripod

/-! ## 3. Concrete Satisfaction Witness for `BareAdelicHeight` -/

/-- Minimal rational presentation witness verifying non-vacuity of `BareAdelicHeight`
and the conditional Bost slope inequality.

Note on scope: `toyAdelicHeight` instantiates the bare structure `BareAdelicHeight`, not
upstream `AdelicModel`. In upstream `AdelicModel`, `Presentation.deg_eq_zero`
(`SlopeInequality.lean:115`) forces `deg P = 0` whenever `S = ⊥`; `toy_slope_witness`
does not impose that extra law (`deg Z = 2`), while `toy_slope_witness_zero_bot` below
also satisfies `deg Z = 0` on the `dimS = 0` presentation `Z`. -/
structure ToyPres where
  srcHeight : Rat
  kerHeight : Rat
  logDenom : Rat
  dimS : Rat
  idx : Rat
  hadamard : Rat
  bound : kerHeight + idx ≤ srcHeight + hadamard

def toyAdelicHeight : BareAdelicHeight where
  DefObj := Rat
  directSum a b := a + b
  η a := a
  η_add _ _ := rfl
  Presentation := ToyPres
  source p := p.srcHeight
  kernel p := p.kerHeight
  logDenom p := p.logDenom
  dimS p := p.dimS
  index p := p.idx
  hadamardSize p := p.hadamard
  η_kernel_add_index_le p := p.bound

/-- Concrete non-trivial instantiation of `BareAdelicHeight.presentation_deg_add_deg_le`. -/
theorem toy_slope_witness :
    let P : ToyPres := ⟨1, 1, 2, 1/2, 1, 2, by grind⟩
    let Q : ToyPres := ⟨2, 1, 3, 1/2, 1, 2, by grind⟩
    let V : ToyPres := ⟨3, 2, 3, 1,   1, 3, by grind⟩
    let Z : ToyPres := ⟨2, 2, 2, 0,   2, 3, by grind⟩
    toyAdelicHeight.adelicPresentationDeg P 0 + toyAdelicHeight.adelicPresentationDeg Q 0 ≤
      toyAdelicHeight.adelicPresentationDeg Z 0 + toyAdelicHeight.adelicPresentationDeg V 0 +
        (Q.logDenom - P.logDenom) * (V.dimS - Q.dimS) := by
  intro P Q V Z
  exact toyAdelicHeight.presentation_deg_add_deg_le
    (P := P) (Q := Q) (Z := Z) (V := V) (pP := 0) (pQ := 0) (pZ := 0) (pV := 0)
    (by simp [toyAdelicHeight, P, Q, V]; grind)
    (by simp [toyAdelicHeight, P, Q, Z]; grind)
    (by simp [toyAdelicHeight, V, Z])
    (by simp [toyAdelicHeight, P, Z])
    (by simp [toyAdelicHeight, Q, V])
    (by simp [toyAdelicHeight, P, Q, V, Z]; grind)
    (by simp [toyAdelicHeight, P, Q, V, Z]; grind)

/-- Companion rational witness of `presentation_deg_add_deg_le` that also satisfies
upstream `Presentation.deg_eq_zero` (`deg Z = 0`, `kernel Z = source Z`, `index Z = 0`)
on the `dimS = 0` presentation `Z`. -/
theorem toy_slope_witness_zero_bot :
    let P : ToyPres := ⟨1, 1, 2, 1/2, 0, 2, by grind⟩
    let Q : ToyPres := ⟨2, 1, 3, 1/2, 0, 2, by grind⟩
    let V : ToyPres := ⟨3, 2, 3, 1,   0, 3, by grind⟩
    let Z : ToyPres := ⟨2, 2, 2, 0,   0, 3, by grind⟩
    toyAdelicHeight.deg Z = 0 ∧
      toyAdelicHeight.adelicPresentationDeg P 0 + toyAdelicHeight.adelicPresentationDeg Q 0 ≤
        toyAdelicHeight.adelicPresentationDeg Z 0 + toyAdelicHeight.adelicPresentationDeg V 0 +
          (Q.logDenom - P.logDenom) * (V.dimS - Q.dimS) := by
  intro P Q V Z
  refine ⟨?_, ?_⟩
  · exact toyAdelicHeight.deg_eq_zero_of_bot Z rfl rfl rfl
  · exact toyAdelicHeight.presentation_deg_add_deg_le
      (P := P) (Q := Q) (Z := Z) (V := V) (pP := 0) (pQ := 0) (pZ := 0) (pV := 0)
      (by simp [toyAdelicHeight, P, Q, V]; grind)
      (by simp [toyAdelicHeight, P, Q, Z]; grind)
      (by simp [toyAdelicHeight, V, Z])
      (by simp [toyAdelicHeight, P, Z])
      (by simp [toyAdelicHeight, Q, V])
      (by simp [toyAdelicHeight, P, Q, V, Z]; grind)
      (by simp [toyAdelicHeight, P, Q, V, Z])

/-! ## 4. Dense Continuous-Dimension Witness (`[0, 1] ∩ ℚ`) -/

/-- Abstract non-vacuity witness for `BareRankModule` whose dimension spectrum fills all of
`[0, 1] ∩ ℚ` (ordered as a chain `(min, max)` over the trivial `1 × 1` action `f2UnitAction`).
As noted in `PEELING_AND_FRONTIERS.md` (Obstruction O5), this is a pure consistency witness
and carries no arithmetic content. -/
structure UnitDim where
  d : Rat
  h0 : 0 ≤ d
  h1 : d ≤ 1

namespace ContinuousRank

def hom : UnitDim → UnitDim → Bool → Prop
  | _, _, false => True
  | a, b, true => a.d ≤ b.d

def sup (a b : UnitDim) : UnitDim :=
  if a.d ≤ b.d then b else a

def inf (a b : UnitDim) : UnitDim :=
  if a.d ≤ b.d then a else b

def mapSup (a : UnitDim) (t : Bool) (b : UnitDim) : UnitDim :=
  if t then sup a b else b

def infComap (a : UnitDim) (t : Bool) (b : UnitDim) : UnitDim :=
  if t then inf a b else a

/-- Concrete `BareRankModule` witness whose dimension spectrum fills all of `[0, 1] ∩ ℚ`. -/
def rankModule : BareRankModule M3.f2UnitAction where
  Obj _ := UnitDim
  hom a b t := hom a b t
  mapSup a t b := mapSup a t b
  infComap a t b := infComap a t b
  val a := a.d
  one_mem := by intro _ a; simp [hom, M3.f2UnitAction]
  mul_mem := by
    intro _ _ _ a b c s t hs ht
    cases s <;> cases t <;> simp [hom, M3.f2UnitAction] at hs ht ⊢ <;> grind
  mem_mapSup := by
    intro _ _ _ a b y s t
    cases s <;> cases t <;> simp [hom, mapSup, sup, M3.f2UnitAction] <;> try split <;> grind
  mem_infComap := by
    intro _ _ _ a b x s t
    cases s <;> cases t <;> simp [hom, infComap, inf, M3.f2UnitAction] <;> try split <;> grind
  val_mono := by
    intro _ a b h
    simpa [hom, M3.f2UnitAction] using h
  modular := by
    intro _ _ a t b
    cases t <;> simp [mapSup, infComap, sup, inf] <;> (try split) <;> grind
  eq_of_val_le := by
    intro _ a b h hv
    have hle : a.d ≤ b.d := by simpa [hom, M3.f2UnitAction] using h
    have heq : a.d = b.d := by grind
    cases a; cases b
    simp at heq
    subst heq
    rfl
  bot _ := ⟨0, by grind, by grind⟩
  top _ := ⟨1, by grind, by grind⟩
  bot_le := by intro _ a; simp [hom, M3.f2UnitAction]; exact a.h0
  le_top := by intro _ a; simp [hom, M3.f2UnitAction]; exact a.h1
  val_bot _ := rfl
  val_top _ := rfl

/-- Every rational `q ∈ [0, 1]` is attained as the dimension of an object in `rankModule`. -/
theorem dense_spectrum (q : Rat) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∃ A : rankModule.Obj (), rankModule.val A = q :=
  ⟨⟨q, h0, h1⟩, rfl⟩

end ContinuousRank

end BareDefinition
