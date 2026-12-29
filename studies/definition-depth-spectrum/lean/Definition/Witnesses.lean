import Definition.Premodule
import Definition.CatZero
import Definition.AdelicSlope

/-!
# What can go wrong with addition?

Two different points can give the same sum when added to a third.
The three branches of a tripod give a small example.

Obstruction O1 in `PEELING_AND_FRONTIERS.md` concerns cancellation and
associativity. Compare `lsernau/abc-lean@6b1a33c`,
`src/New/Model/Gaussian/Model/Basic.lean:56-65`. The centred tripod
exhibits the same failure of cancellation as the three lines in a plane.

`M3.rankModule` and `RationalRank.rankModule` use one arity. The height
example checks a presentation inequality. These are separate examples.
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

/-! ## 2. CAT(0) Cone Witness: The 3-Ray Tripod (Centred Filtrations of `𝔽₂²`) -/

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

/-- Strict superadditivity: on the tripod, `⟪e₂, e₀⟫ + ⟪e₂, e₁⟫ = -2 < 0 = ⟪e₂, e₀ ∔ e₁⟫`. -/
theorem strict_superadditivity :
    cone.inner (unitRay 2) (unitRay 0) + cone.inner (unitRay 2) (unitRay 1) <
      cone.inner (unitRay 2) (cone.coneAdd (unitRay 0) (unitRay 1)) := by
  simp [cone, unitRay, inner, coneAdd]
  grind

/-- Distinct unit rays give the same sum with a third ray.

In the bit example at `Gaussian/Model/Basic.lean:56` cited above, cancelling
the common summand would identify two different bits. Here both sums
are the apex. This is the non-cancellation loophole in O1. -/
theorem non_cancellative :
    cone.coneAdd (unitRay 0) (unitRay 1) = cone.coneAdd (unitRay 0) (unitRay 2) ∧
      unitRay 1 ≠ unitRay 2 := by
  constructor
  · simp [cone, unitRay, coneAdd]
  · intro h
    cases h

/-- Changing the order of the brackets changes the answer.

In O1 this prevents regrouping a sum to cancel an opposite. The two
bracketings here return branch 2 and branch 0 respectively. -/
theorem non_associative :
    cone.coneAdd (cone.coneAdd (unitRay 0) (unitRay 1)) (unitRay 2) ≠
      cone.coneAdd (unitRay 0) (cone.coneAdd (unitRay 1) (unitRay 2)) := by
  simp [cone, unitRay, coneAdd]

end Tripod

/-! ## 3. Concrete Satisfaction Witness for `BareAdelicHeight` -/

/-- Rational data for one presentation, including its height bound. -/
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

/-- The two inputs have positive indices. The zero-dimensional output
has equal source and kernel, zero index and zero degree. -/
theorem toy_slope_witness :
    let P : ToyPres := ⟨1, 1, 2, 1/2, 1, 2, by grind⟩
    let Q : ToyPres := ⟨2, 1, 3, 1/2, 1, 2, by grind⟩
    let V : ToyPres := ⟨3, 2, 3, 1,   3, 3, by grind⟩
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
      (by simp [toyAdelicHeight, P, Q, V, Z]; grind)

/-! ## 4. Rational Chain (`[0, 1] ∩ ℚ`) -/

/-- Abstract non-vacuity witness for `BareRankModule` whose dimension spectrum fills all of
`[0, 1] ∩ ℚ` (ordered as a chain `(min, max)` over the `1 × 1` action `f2UnitAction`).
As noted in `PEELING_AND_FRONTIERS.md` (Obstruction O5), this is a pure consistency witness
and carries no arithmetic content. -/
structure UnitDim where
  d : Rat
  h0 : 0 ≤ d
  h1 : d ≤ 1

namespace RationalRank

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

end RationalRank

/-! ## 5. Two-Place Finite-Sum Witness (Independent Saturation at `p = 2` and `p = 3`) -/

/-- Multiplicative monoid of `1 × 1` `{2, 3}`-adic rationals `2 ^ exp2 · 3 ^ exp3 · unit`
with `gcd(unit, 6) = 1`. Allows two distinct places to share one generic rank module while
having independent valuations and independent saturation depths. -/
structure PairDMat where
  exp2 : Int
  exp3 : Int
  unit : Nat
  unit_pos : 1 ≤ unit
  unit_odd : unit % 2 = 1
  unit_not_div3 : unit % 3 ≠ 0

namespace PairDMat

def one : PairDMat := ⟨0, 0, 1, Nat.le_refl 1, rfl, by decide⟩

def mul (a b : PairDMat) : PairDMat where
  exp2 := a.exp2 + b.exp2
  exp3 := a.exp3 + b.exp3
  unit := a.unit * b.unit
  unit_pos := Nat.mul_le_mul a.unit_pos b.unit_pos
  unit_odd := by rw [Nat.mul_mod, a.unit_odd, b.unit_odd]
  unit_not_div3 := by
    rw [Nat.mul_mod]
    have ha := a.unit_not_div3
    have hb := b.unit_not_div3
    have ha3 : a.unit % 3 < 3 := Nat.mod_lt _ (by decide)
    have hb3 : b.unit % 3 < 3 := Nat.mod_lt _ (by decide)
    have ha' : a.unit % 3 = 1 ∨ a.unit % 3 = 2 := by omega
    have hb' : b.unit % 3 = 1 ∨ b.unit % 3 = 2 := by omega
    rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> rw [h1, h2] <;> decide

@[ext] theorem ext {a b : PairDMat}
    (h2 : a.exp2 = b.exp2) (h3 : a.exp3 = b.exp3) (hu : a.unit = b.unit) : a = b := by
  cases a; cases b
  simp only at h2 h3 hu
  subst h2; subst h3; subst hu
  rfl

end PairDMat

def pairDMatAction : MatrixAction where
  Arity := Unit
  card _ := 1
  Mat _ _ := PairDMat
  idMat _ := PairDMat.one
  compMat r s := PairDMat.mul r s
  id_comp := by
    intro _ _ t
    apply PairDMat.ext <;> simp [PairDMat.mul, PairDMat.one]
  comp_id := by
    intro _ _ t
    apply PairDMat.ext <;> simp [PairDMat.mul, PairDMat.one]
  comp_assoc := by
    intro _ _ _ _ r s t
    apply PairDMat.ext <;> simp [PairDMat.mul, Int.add_assoc, Nat.mul_assoc]

/-- Shared one-dimensional generic-fibre rank module over `pairDMatAction`. -/
def pairRankModule : BareRankModule pairDMatAction where
  Obj _ := Bool
  hom S T _ := S = false ∨ T = true
  mapSup S _ T := S || T
  infComap S _ T := S && T
  val S := if S then 1 else 0
  one_mem := by intro _ A; cases A <;> simp
  mul_mem := by intro _ _ _ A B C _ _ hBC hAB; cases A <;> cases B <;> cases C <;> simp_all
  mem_mapSup := by intro _ _ _ A B Y _ _; cases A <;> cases B <;> cases Y <;> simp
  mem_infComap := by intro _ _ _ A B X _ _; cases A <;> cases B <;> cases X <;> simp
  val_mono := by intro _ A B h; cases A <;> cases B <;> simp_all <;> grind
  modular := by intro _ _ A _ B; cases A <;> cases B <;> simp <;> grind
  eq_of_val_le := by intro _ A B h1 h2; cases A <;> cases B <;> simp_all <;> grind
  bot _ := false
  top _ := true
  bot_le := by intro _ A; cases A <;> simp
  le_top := by intro _ A; cases A <;> simp
  val_bot _ := rfl
  val_top _ := rfl

/-- Generic coordinatewise place module over `pairDMatAction` reading an additive valuation
`v : PairDMat → Int`. -/
def pairPlaceModuleOf (v : PairDMat → Int) (hv1 : v PairDMat.one = 0)
    (hvmul : ∀ a b, v (PairDMat.mul a b) = v a + v b) :
    BarePlaceModule pairDMatAction where
  Obj _ := Int
  hom A B t := B ≤ A + v t
  mapSup A t B := min (A + v t) B
  infComap A t B := max A (B - v t)
  val A := -(A : Rat)
  one_mem := by
    intro _ A
    show A ≤ A + v PairDMat.one
    rw [hv1]; omega
  mul_mem := by
    intro _ _ _ A B C s t hBC hAB
    have hst : v (pairDMatAction.compMat s t) = v s + v t := hvmul s t
    change C ≤ A + v (pairDMatAction.compMat s t)
    rw [hst]
    omega
  mem_mapSup := by
    intro _ _ _ A B Y s t
    have hst : v (pairDMatAction.compMat s t) = v s + v t := hvmul s t
    change Y ≤ min (A + v t) B + v s ↔ Y ≤ A + v (pairDMatAction.compMat s t) ∧ Y ≤ B + v s
    rw [hst, ← Int.min_add_right (A + v t) B (v s), Std.le_min_iff]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
  mem_infComap := by
    intro _ _ _ A B X s t
    have hts : v (pairDMatAction.compMat t s) = v t + v s := hvmul t s
    change max A (B - v t) ≤ X + v s ↔ A ≤ X + v s ∧ B ≤ X + v (pairDMatAction.compMat t s)
    rw [hts, Std.max_le_iff]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
  val_mono := by
    intro _ A B h
    change B ≤ A + v PairDMat.one at h
    rw [hv1] at h
    have hBA : B ≤ A := by omega
    have hcast : (B : Rat) ≤ (A : Rat) := by exact_mod_cast hBA
    show -(A : Rat) ≤ -(B : Rat)
    grind
  modular := by
    intro _ _ A t B
    have h : min (A + v t) B + max A (B - v t) = A + B := by omega
    have hcast : ((min (A + v t) B : Int) : Rat) + ((max A (B - v t) : Int) : Rat) =
        (A : Rat) + (B : Rat) := by exact_mod_cast h
    show -((min (A + v t) B : Int) : Rat) + -((max A (B - v t) : Int) : Rat) =
      -(A : Rat) + -(B : Rat)
    grind
  eq_of_val_le := by
    intro _ A B h1 h2
    change B ≤ A + v PairDMat.one at h1
    rw [hv1] at h1
    have hBA_rat : (A : Rat) ≤ (B : Rat) := by
      change -(B : Rat) ≤ -(A : Rat) at h2; grind
    have hBA : A ≤ B := by exact_mod_cast hBA_rat
    omega
  Arity1 := ()
  arity1_card := rfl
  basePow _ := 0
  twist _ s A := A + s
  twist_zero := by intro _ S; omega
  twist_add := by intro _ s t S; omega
  twist_hom := by intro _ _ s A B t h; show B + s ≤ A + s + v t; omega
  val_basePow := by intro _; show -((0 : Int) : Rat) = 0; grind
  val_twist := by
    intro _ s S
    show -((S + s : Int) : Rat) = -((S : Int) : Rat) - (s : Rat) * ((1 : Nat) : Rat)
    push_cast
    grind
  twist_basePow_le := by
    intro _
    show (0 : Int) ≤ (0 : Int) + 1 + v PairDMat.one
    rw [hv1]
    omega

def pairLat (S : Bool) (n : Nat) : Int :=
  match S with
  | false => (n : Int)
  | true => 0

/-- Integral structure on `pairPlaceModuleOf v` where `t` is integral iff `0 ≤ v t`. -/
def pairIntegralOf (v : PairDMat → Int) (hv1 : v PairDMat.one = 0)
    (hvmul : ∀ a b, v (PairDMat.mul a b) = v a + v b) :
    BareIntegralStructure pairDMatAction (pairPlaceModuleOf v hv1 hvmul) pairRankModule where
  integral := fun {_ _} (t : PairDMat) => 0 ≤ v t
  lat := fun {_} (S : Bool) (n : Nat) => pairLat S n
  isRay := by
    intro _ S k n l
    simp only [BarePremodule.sup, BarePremodule.inf, BarePlaceModule.ball,
      pairPlaceModuleOf, pairDMatAction, pairLat, hv1]
    cases S <;> simp <;> omega
  val_lat := by
    intro _ S n
    cases S
    · simp only [pairLat, pairPlaceModuleOf, pairRankModule, pairDMatAction]
      push_cast; grind
    · simp only [pairLat, pairPlaceModuleOf, pairRankModule, pairDMatAction]
      push_cast; grind
  isLax := by
    intro _ _ S T t hInt hT n
    simp only [pairRankModule] at hT
    simp only [pairPlaceModuleOf, pairLat]
    cases S <;> cases T
    · show (n : Int) ≤ (n : Int) + v t; omega
    · show (0 : Int) ≤ (n : Int) + v t; omega
    · exfalso; exact absurd hT (by decide)
    · show (0 : Int) ≤ (0 : Int) + v t; omega

/-- The 2-adic place (weight `1`) and 3-adic place (weight `2`) over the same generic rank
module `pairRankModule`. -/
def place2 : WeightedPlace pairRankModule where
  P := pairPlaceModuleOf PairDMat.exp2 rfl (fun _ _ => rfl)
  L := pairIntegralOf PairDMat.exp2 rfl (fun _ _ => rfl)
  weight := 1
  weight_pos := by decide

def place3 : WeightedPlace pairRankModule where
  P := pairPlaceModuleOf PairDMat.exp3 rfl (fun _ _ => rfl)
  L := pairIntegralOf PairDMat.exp3 rfl (fun _ _ => rfl)
  weight := 2
  weight_pos := by decide

def twoPlaces : List (WeightedPlace pairRankModule) := [place2, place3]

def pairMat2 : PairDMat := ⟨1, 0, 1, Nat.le_refl 1, rfl, by decide⟩
def pairMat3 : PairDMat := ⟨0, 1, 1, Nat.le_refl 1, rfl, by decide⟩
def pairMat18 : PairDMat := ⟨1, 2, 1, Nat.le_refl 1, rfl, by decide⟩

theorem twoPlaces_mat18_integral :
    allIntegral twoPlaces (ι := ()) (κ := ()) pairMat18 := by
  intro p hp
  cases hp with
  | head => show (0 : Int) ≤ 1; omega
  | tail _ hp' =>
    cases hp' with
    | head => show (0 : Int) ≤ 2; omega
    | tail _ hnil => cases hnil

/-- Closed form for the weighted two-place index on `W`: `min(e_2, n) + 2 min(e_3, n)`. -/
theorem twoPlaces_totalTruncatedIndex_formula (t : PairDMat) (n : Nat) :
    totalTruncatedIndex twoPlaces (ι := ()) (κ := ()) t true n =
      ((min t.exp2 (n : Int) : Int) : Rat) + 2 * ((min t.exp3 (n : Int) : Int) : Rat) := by
  simp only [totalTruncatedIndex, twoPlaces, place2, place3,
    BareIntegralStructure.truncatedIndex, pairIntegralOf, pairPlaceModuleOf,
    pairRankModule, pairDMatAction, pairLat, BareRankModule.map, BarePlaceModule.ball]
  have h0 : (0 : Int) + t.exp2 = t.exp2 := by omega
  have h1 : (0 : Int) + t.exp3 = t.exp3 := by omega
  have h2 : (0 : Int) + (n : Int) = (n : Int) := by omega
  simp [h0, h1, h2]
  grind

/-- For `t = 18 = 2^1 · 3^2`, place 2 saturates at depth 1 while place 3 keeps growing to depth 2:
the total weighted index moves `3 → 5 → 5` at depths `1, 2, 3`. -/
theorem twoPlaces_mat18_saturation_profile :
    totalTruncatedIndex twoPlaces (ι := ()) (κ := ()) pairMat18 true 1 = 3 ∧
      totalTruncatedIndex twoPlaces (ι := ()) (κ := ()) pairMat18 true 2 = 5 ∧
      totalTruncatedIndex twoPlaces (ι := ()) (κ := ()) pairMat18 true 3 = 5 := by
  rw [twoPlaces_totalTruncatedIndex_formula, twoPlaces_totalTruncatedIndex_formula,
    twoPlaces_totalTruncatedIndex_formula]
  simp [pairMat18]
  have h2 : min (2 : Int) 1 = 1 := by decide
  have h3 : min (1 : Int) 2 = 1 := by decide
  have h5 : min (1 : Int) 3 = 1 := by decide
  have h6 : min (2 : Int) 3 = 2 := by decide
  simp [h2, h3, h5, h6]
  grind

/-- Four compatible presentations whose indices are actual depth-2 two-place weighted sums
(`1, 2, 0, 5` for `t = 2, 3, ⊥, 18`): zero pairings give local gap `+2 ≥ 0` (Bost slope holds),
while pairings `(3, 0, 0, 0)` give local gap `-1 < 0` and strictly refute the slope inequality
via `finitePlaces_slope_fails_of_neg_local_gap`. -/
theorem twoPlaces_presentation_positive_and_negative_test :
    let P : ToyPres := ⟨1, 1, 2, 1/2, 1, 2, by grind⟩
    let Q : ToyPres := ⟨2, 1, 3, 1/2, 2, 3, by grind⟩
    let V : ToyPres := ⟨3, 2, 3, 1,   5, 5, by grind⟩
    let Z : ToyPres := ⟨2, 2, 2, 0,   0, 3, by grind⟩
    toyAdelicHeight.deg Z = 0 ∧
      (toyAdelicHeight.adelicPresentationDeg P 0 + toyAdelicHeight.adelicPresentationDeg Q 0 ≤
        toyAdelicHeight.adelicPresentationDeg Z 0 + toyAdelicHeight.adelicPresentationDeg V 0 +
          (Q.logDenom - P.logDenom) * (V.dimS - Q.dimS)) ∧
      ¬ (toyAdelicHeight.adelicPresentationDeg P 3 + toyAdelicHeight.adelicPresentationDeg Q 0 ≤
        toyAdelicHeight.adelicPresentationDeg Z 0 + toyAdelicHeight.adelicPresentationDeg V 0 +
          (Q.logDenom - P.logDenom) * (V.dimS - Q.dimS)) := by
  intro P Q V Z
  have hP : toyAdelicHeight.index P =
      totalTruncatedIndex twoPlaces (ι := ()) (κ := ()) pairMat2 true 2 := by
    rw [twoPlaces_totalTruncatedIndex_formula]
    have h1 : min (1 : Int) 2 = 1 := by decide
    have h2 : min (0 : Int) 2 = 0 := by decide
    simp [toyAdelicHeight, P, pairMat2, h1, h2]
    grind
  have hQ : toyAdelicHeight.index Q =
      totalTruncatedIndex twoPlaces (ι := ()) (κ := ()) pairMat3 true 2 := by
    rw [twoPlaces_totalTruncatedIndex_formula]
    have h1 : min (0 : Int) 2 = 0 := by decide
    have h2 : min (1 : Int) 2 = 1 := by decide
    simp [toyAdelicHeight, Q, pairMat3, h1, h2]
    grind
  have hZ : toyAdelicHeight.index Z =
      totalTruncatedIndex twoPlaces (ι := ()) (κ := ()) pairMat2 false 2 := by
    have hzero : pairRankModule.map (ι := ()) (κ := ()) pairMat2 false =
        pairRankModule.bot () := rfl
    have hint : allIntegral twoPlaces (ι := ()) (κ := ()) pairMat2 := by
      intro p hp
      cases hp with
      | head => show (0 : Int) ≤ 1; omega
      | tail _ hp' =>
        cases hp' with
        | head => show (0 : Int) ≤ 0; omega
        | tail _ hnil => cases hnil
    rw [totalTruncatedIndex_of_map_bot twoPlaces pairMat2 false hint hzero 2]
    rfl
  have hV : toyAdelicHeight.index V =
      totalTruncatedIndex twoPlaces (ι := ()) (κ := ()) pairMat18 true 2 := by
    rw [twoPlaces_mat18_saturation_profile.2.1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · exact toyAdelicHeight.deg_eq_zero_of_bot Z rfl rfl rfl
  · exact toyAdelicHeight.presentation_deg_add_deg_le
      (P := P) (Q := Q) (Z := Z) (V := V) (pP := 0) (pQ := 0) (pZ := 0) (pV := 0)
      (by simp [toyAdelicHeight, P, Q, V]; grind)
      (by simp [toyAdelicHeight, P, Q, Z]; grind)
      (by simp [toyAdelicHeight, V, Z])
      (by simp [toyAdelicHeight, P, Z])
      (by simp [toyAdelicHeight, Q, V])
      (by simp [toyAdelicHeight, P, Q, V, Z]; grind)
      (by simp [toyAdelicHeight, P, Q, V, Z]; grind)
  · exact toyAdelicHeight.finitePlaces_slope_fails_of_neg_local_gap
      twoPlaces 2 (ιP := ()) (κP := ()) pairMat2 true
      (ιQ := ()) (κQ := ()) pairMat3 true
      (ιZ := ()) (κZ := ()) pairMat2 false
      (ιV := ()) (κV := ()) pairMat18 true
      (P := P) (Q := Q) (Z := Z) (V := V) (pP := 3) (pQ := 0) (pZ := 0) (pV := 0)
      (by simp [toyAdelicHeight, P, Q, V]; grind)
      (by simp [toyAdelicHeight, P, Q, Z]; grind)
      (by simp [toyAdelicHeight, V, Z])
      (by simp [toyAdelicHeight, P, Z])
      (by simp [toyAdelicHeight, Q, V])
      (by simp [toyAdelicHeight, P, Q, V, Z]; grind)
      hP hQ hZ hV
      (by rw [← hP, ← hQ, ← hZ, ← hV]; simp [toyAdelicHeight, P, Q, V, Z]; grind)

/-! ## 6. Nontrivial Finite `IsEnvelope` Witness on the Diamond `M₃` -/

namespace M3

/-- Four active witnesses on `M₃`: `(bot, 1), (l0, 5/4), (l1, 5/4), (top, 1)`. The fifth point
`l2` is not listed, so its envelope value depends strictly on the Lipschitz slope `Λ`. -/
def envelopeW0 : M3 × Rat := (.bot, 1)
def envelopeWs : List (M3 × Rat) := [(.l0, 5 / 4), (.l1, 5 / 4), (.top, 1)]

/-- Non-modular `1`-Lipschitz shift function on `M₃`: `T(l0) = T(l1) = T(top) = 1/2`,
`T(bot) = T(l2) = 0`, giving strictly positive `submodularGap T l0 l1 = 1/2`. -/
def envelopeT : M3 → Rat
  | .bot => 0
  | .l0  => 1 / 2
  | .l1  => 1 / 2
  | .l2  => 0
  | .top => 1 / 2

def envelopeH : M3 → Rat :=
  listEnvelope (rankModule.dist (ι := ())) (fun _ => 0) 1 envelopeW0 envelopeWs

def envelopeHT : M3 → Rat :=
  listEnvelope (rankModule.dist (ι := ())) envelopeT 2 envelopeW0 envelopeWs

def envelopeHMid : M3 → Rat :=
  listEnvelope (rankModule.dist (ι := ())) (fun _ => 0) 3 envelopeW0 envelopeWs

def envelopeHHigh : M3 → Rat :=
  listEnvelope (rankModule.dist (ι := ())) (fun _ => 0) 5 envelopeW0 envelopeWs

private theorem dist_m3_eq (x y : M3) :
    rankModule.dist (ι := ()) x y = 2 * val (sup x y) - val x - val y := rfl

private theorem sup_m3_eq (x y : M3) : rankModule.sup (ι := ()) x y = sup x y := rfl

private theorem inf_m3_eq (x y : M3) : rankModule.inf (ι := ()) x y = inf x y := rfl

private theorem envelopeH_eq (x : M3) :
    envelopeH x = match x with
      | .bot => 1
      | .l0 => 5 / 4
      | .l1 => 5 / 4
      | .l2 => 3 / 2
      | .top => 1 := by
  cases x <;>
    (simp only [envelopeH, listEnvelope, listMinAux, envelopeW0, envelopeWs, dist_m3_eq, sup, val];
     grind)

private theorem envelopeHT_eq (x : M3) :
    envelopeHT x = match x with
      | .bot => 1
      | .l0 => 3 / 4
      | .l1 => 3 / 4
      | .l2 => 3 / 2
      | .top => 1 / 2 := by
  cases x <;>
    (simp only [envelopeHT, envelopeT, listEnvelope, listMinAux, envelopeW0, envelopeWs,
      dist_m3_eq, sup, val];
     grind)

private theorem envelopeHHigh_eq (x : M3) :
    envelopeHHigh x = match x with
      | .bot => 1
      | .l0 => 5 / 4
      | .l1 => 5 / 4
      | .l2 => 7 / 2
      | .top => 1 := by
  cases x <;>
    (simp only [envelopeHHigh, listEnvelope, listMinAux, envelopeW0, envelopeWs,
      dist_m3_eq, sup, val];
     grind)

theorem envelopeT_lip (x y : M3) :
    envelopeT x - envelopeT y ≤ 1 * rankModule.dist (ι := ()) x y ∧
      envelopeT y - envelopeT x ≤ 1 * rankModule.dist (ι := ()) x y := by
  rw [dist_m3_eq]
  cases x <;> cases y <;> simp only [envelopeT, sup, val] <;> grind

theorem envelopeT_submodularGap_pos :
    0 < envelopeT .l0 + envelopeT .l1 -
      envelopeT (rankModule.sup (ι := ()) .l0 .l1) -
      envelopeT (rankModule.inf (ι := ()) .l0 .l1) := by
  rw [sup_m3_eq, inf_m3_eq]
  simp only [envelopeT, sup, inf]
  grind

/-- The finite envelope on `M₃` is genuinely non-constant and separates `Λ = 1` from `Λ = 5`
at the unlisted line `l2` (`3/2 < 7/2`). -/
theorem envelope_values_nontrivial :
    envelopeH .bot = 1 ∧ envelopeH .l0 = 5 / 4 ∧ envelopeH .l1 = 5 / 4 ∧
      envelopeH .l2 = 3 / 2 ∧ envelopeH .top = 1 ∧ envelopeHHigh .l2 = 7 / 2 := by
  simp only [envelopeH_eq, envelopeHHigh_eq]
  grind

/-- The pairwise witness inequality holds on all 16 pairs of `envelopeW0 :: envelopeWs`,
attaining tight equality `5/2 = 5/2` on the incomparable pair `(l0, l1)`. -/
theorem envelope_witness_ineq (ξ : M3) (c : Rat) (η : M3) (c' : Rat)
    (hξ : (ξ, c) ∈ envelopeW0 :: envelopeWs)
    (hη : (η, c') ∈ envelopeW0 :: envelopeWs) :
    envelopeH (rankModule.inf (ι := ()) ξ η) + envelopeH (rankModule.sup (ι := ()) ξ η) +
        (envelopeT ξ + envelopeT η -
          envelopeT (rankModule.sup (ι := ()) ξ η) -
          envelopeT (rankModule.inf (ι := ()) ξ η)) ≤ c + c' := by
  rw [sup_m3_eq, inf_m3_eq, envelopeH_eq, envelopeH_eq]
  simp only [envelopeW0, envelopeWs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    at hξ hη
  rcases hξ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hη with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [envelopeT, sup, inf] <;>
    grind

/-- **Verified finite `IsEnvelope` submodularity on `M₃`**: combines Layer 1 contraction
(`rankModule.dist_inf_and_sup_le`), constructive rational envelopes (`listEnvelope_isEnvelope`,
`listEnvelope_lip`), non-modular `1`-Lipschitz `envelopeT`, and `envelope_witness_ineq` inside
`lipschitz_submodularity_formula` with zero unproved hypotheses. -/
theorem envelope_submodularity (x y : M3) :
    envelopeH (rankModule.inf (ι := ()) x y) + envelopeH (rankModule.sup (ι := ()) x y) +
        (envelopeT x + envelopeT y -
          envelopeT (rankModule.sup (ι := ()) x y) -
          envelopeT (rankModule.inf (ι := ()) x y)) ≤
      envelopeHHigh x + envelopeHHigh y := by
  have h5 : (1 : Rat) + 1 + 3 * 1 = 5 := by grind
  have henv5 : IsEnvelope (fun ξ c => (ξ, c) ∈ envelopeW0 :: envelopeWs)
      (rankModule.dist (ι := ())) envelopeHHigh (fun _ => 0) (1 + 1 + 3 * 1) := by
    rw [h5]
    exact listEnvelope_isEnvelope _ _ 5 envelopeW0 envelopeWs
  exact lipschitz_submodularity_formula
    (rankModule.inf (ι := ())) (rankModule.sup (ι := ()))
    (by decide) (by decide) (by decide)
    henv5
    (listEnvelope_lip (fun _ => 0) (by decide) (rankModule.dist_triangle (ι := ())) _ _)
    (listEnvelope_lip (fun _ => 0) (by decide) (rankModule.dist_triangle (ι := ())) _ _)
    envelopeT_lip
    (rankModule.dist_inf_and_sup_le (ι := ()))
    envelope_witness_ineq
    x y

/-- Shifted envelope subadditivity on `M₃` under join (`sup`), checked on all 25 pairs. -/
theorem envelopeHT_subadd (x y : M3) :
    envelopeHT (rankModule.sup (ι := ()) x y) ≤ envelopeHT x + envelopeHT y := by
  rw [sup_m3_eq, envelopeHT_eq, envelopeHT_eq, envelopeHT_eq]
  cases x <;> cases y <;> simp only [sup] <;> grind

/-- **Verified finite `IsEnvelope` product formula on `M₃`**: combines constructive envelopes
at `Λ = 1`, `Λ + G = 2`, `Λ + 2G = 3`, `envelopeT_lip`, and `envelopeHT_subadd` inside
`lipschitz_product_formula`. -/
theorem envelope_product (x y : M3) :
    envelopeH (rankModule.sup (ι := ()) x y) +
        (envelopeT x + envelopeT y - envelopeT (rankModule.sup (ι := ()) x y)) ≤
      envelopeHMid x + envelopeHMid y := by
  have h2 : (1 : Rat) + 1 = 2 := by grind
  have h3 : (1 : Rat) + 2 * 1 = 3 := by grind
  have hlow : IsEnvelope (fun ξ c => (ξ, c) ∈ envelopeW0 :: envelopeWs)
      (rankModule.dist (ι := ())) envelopeH (fun _ => 0) 1 :=
    listEnvelope_isEnvelope _ _ 1 envelopeW0 envelopeWs
  have hshift : IsEnvelope (fun ξ c => (ξ, c) ∈ envelopeW0 :: envelopeWs)
      (rankModule.dist (ι := ())) envelopeHT envelopeT (1 + 1) := by
    rw [h2]
    exact listEnvelope_isEnvelope _ _ 2 envelopeW0 envelopeWs
  have hhigh : IsEnvelope (fun ξ c => (ξ, c) ∈ envelopeW0 :: envelopeWs)
      (rankModule.dist (ι := ())) envelopeHMid (fun _ => 0) (1 + 2 * 1) := by
    rw [h3]
    exact listEnvelope_isEnvelope _ _ 3 envelopeW0 envelopeWs
  exact lipschitz_product_formula (rankModule.sup (ι := ()))
    hlow hshift hhigh envelopeT_lip envelopeHT_subadd x y

end M3

end BareDefinition
