import Init.Data.Order.Lemmas
import Definition.Premodule

/-!
# Measuring the part of an image a matrix misses

Multiplication by two misses the odd integers. Looking at more binary digits
does not change that loss. Multiplication by four loses a second digit as
soon as we keep two. The final example computes this loss at every depth.

`IsRay` relates the lattices at different depths. The proofs of
`truncatedIndex_mono` and `truncatedIndex_comp_le` bound the loss when the
depth changes or a second matrix acts. Sources in `lsernau/abc-lean@6b1a33c`

- `src/New/Foundations/Place/Basic.lean:98` (`PlaceModule`; `twist_base_le` at `:107`,
  `val_base_pow` at `:109`),
- `src/New/Foundations/RankModule/Hom.lean:39` (`IsLax`),
- `src/New/Foundations/Place/IntegralStructure.lean:41,55,59,82` (`IntegralStructure`,
  `val_lattice`, `isLax_lattice`, `truncatedIndex`),
- `src/New/Model/Adelic/Lattices/Defs.lean:38,74` (`LocalLattices`, the weighted `index`).

## Design

Upstream `PlaceModule` is a `ValuedModule` (no bottom, no top), while `RankModule` is the
valued module of the generic fibre, with bottom `0` and top `W ^ ι`. A place module is not a
rank module: `π o ≤ o` and `val (π^s o) = -s` coexist only because there is no bottom lattice.
Extending `BareRankModule` instead is inconsistent, since `bot ≤ twist s base` together with
`val (twist s base) = -s` and `val bot = 0` force `s ≤ 0` for every `s`. The bare place module
therefore extends `BareValuedModule`, and `BareIntegralStructure` couples it to a separate
`BareRankModule` for the generic fibre, as upstream
`IntegralStructure (P : PlaceModule R) (M : RankModule K)` does.

`basePow ι` stands for the power `o ^ ι` and the ball is `ball ι n = twist ι n (basePow ι) =
π^n o^ι`. Upstream the twist is a map of valued modules on all arities; here it is a family of
matrix-equivariant homotheties on each arity with `twist_add`, `twist_zero`, `twist_hom`
(commuting with every `t : hom A B`), and the log-volume shift `val_twist`.

The second half of the file gives the concrete witness: the 2-adic place module in arity one
(lattices `2^a ℤ_2`), the one-dimensional rank module (`0` and `W`) over the same matrix
action, an integral structure with `lat 0 n = π^n o^ι` and `lat W n = o^ι`, and the local
index of the matrix `t = 2` on `W` at depth `1`, which is `1 > 0`. This refutes the kill
condition "every bare witness is forced to index 0".
-/

namespace BareDefinition

/-! ## 1. Bare place modules -/

/-- A **bare place module**: a valued module (no bottom, no top) with a power `o ^ ι` of the base
lattice in each arity and homotheties `twist ι s` standing for `π ^ s`. The axioms mirror
`PlaceModule`: `π o ≤ o` (`twist_basePow_le`), `val (π^s o^ι) = -s |ι|` (`val_twist`), and the
twist is an action (`twist_zero`, `twist_add`) by maps of valued modules (`twist_hom`, the
matrix equivariance of upstream `PlaceModule.twist`; its identity-matrix case is `twist_le`). -/
structure BarePlaceModule (M : MatrixAction) extends BareValuedModule M where
  /-- The arity standing for the unit index type. -/
  Arity1 : M.Arity
  /-- Its cardinality is one. -/
  arity1_card : M.card Arity1 = 1
  /-- The power `o ^ ι` of the base lattice. -/
  basePow : (ι : M.Arity) → Obj ι
  /-- The homothety `twist ι s S`, standing for `π ^ s S`. -/
  twist : (ι : M.Arity) → Int → Obj ι → Obj ι
  /-- `π ^ 0 = 1`. -/
  twist_zero : ∀ ι S, twist ι 0 S = S
  /-- `π ^ (s + t) = π ^ s π ^ t`. -/
  twist_add : ∀ ι s t S, twist ι (s + t) S = twist ι s (twist ι t S)
  /-- `π ^ s` is a map of valued modules: it commutes with every matrix morphism
  (`PlaceModule.twist` is an automorphism of `P.toValuedModule`). -/
  twist_hom : ∀ {ι κ : M.Arity} (s : Int) {A : Obj ι} {B : Obj κ} {t : M.Mat κ ι},
    hom A B t → hom (twist ι s A) (twist κ s B) t
  /-- The log volume of `o ^ ι` is zero. -/
  val_basePow : ∀ ι, val (basePow ι) = 0
  /-- Multiplication by `π ^ s` lowers the log volume by `s |ι|`. -/
  val_twist : ∀ ι (s : Int) (S : Obj ι),
    val (twist ι s S) = val S - (s : Rat) * (M.card ι : Rat)
  /-- `π o ≤ o` (`PlaceModule.twist_base_le`). -/
  twist_basePow_le : ∀ ι, hom (twist ι 1 (basePow ι)) (basePow ι) (M.idMat ι)

namespace BarePlaceModule

variable {M : MatrixAction} (P : BarePlaceModule M)

/-- The base lattice `o` in arity one. -/
abbrev base : P.Obj P.Arity1 := P.basePow P.Arity1

/-- The ball `B_n = π ^ n o ^ ι` of depth `n` (`PlaceModule.ball`, `Place/Basic.lean:120`). -/
def ball (ι : M.Arity) (n : Int) : P.Obj ι := P.twist ι n (P.basePow ι)

/-- `π ^ s` is monotone on inclusions: the identity-matrix case of `twist_hom`. -/
theorem twist_le {ι : M.Arity} (s : Int) {A B : P.Obj ι} (h : P.le A B) :
    P.le (P.twist ι s A) (P.twist ι s B) :=
  P.twist_hom (t := M.idMat ι) s h

/-- `π ^ s` carries the matrix relation `t (o ^ ι) ≤ o ^ κ` to `t (B_s) ≤ B_s`. -/
theorem hom_ball_of_hom_basePow {ι κ : M.Arity} (s : Int) {t : M.Mat κ ι}
    (h : P.hom (P.basePow ι) (P.basePow κ) t) :
    P.hom (P.ball ι s) (P.ball κ s) t :=
  P.twist_hom s h

/-- The cardinality of `P.Arity1` as a `Rat` is `1`. -/
theorem arity1_card_rat : (M.card P.Arity1 : Rat) = 1 := by
  exact_mod_cast P.arity1_card

/-- The base lattice has log volume zero. -/
theorem val_base : P.val P.base = 0 := P.val_basePow P.Arity1

/-- The log volume of `π ^ s o` is `-s` (`PlaceModule.val_base_pow` at arity one). -/
theorem val_twist_base (s : Int) : P.val (P.twist P.Arity1 s P.base) = -(s : Rat) := by
  rw [P.val_twist, P.val_base, P.arity1_card_rat]
  grind

/-- The log volume of a ball: `val (B_n) = -n |ι|` (`PlaceModule.val_ball`). -/
theorem val_ball (ι : M.Arity) (n : Int) :
    P.val (P.ball ι n) = -(n : Rat) * (M.card ι : Rat) := by
  rw [ball, P.val_twist, P.val_basePow]
  grind

/-- The ball of depth zero is `o ^ ι`. -/
theorem ball_zero (ι : M.Arity) : P.ball ι 0 = P.basePow ι := P.twist_zero ι _

/-- The log volume of the ball of depth zero is zero. -/
theorem val_ball_zero (ι : M.Arity) : P.val (P.ball ι 0) = 0 := by
  rw [ball_zero, P.val_basePow]

/-- `π ^ s` adds to the depth of a ball (`PlaceModule.twist_ball`). -/
theorem twist_ball (ι : M.Arity) (s n : Int) :
    P.twist ι s (P.ball ι n) = P.ball ι (s + n) := by
  show P.twist ι s (P.twist ι n (P.basePow ι)) =
    P.twist ι (s + n) (P.basePow ι)
  rw [P.twist_add ι s n (P.basePow ι)]

/-- `π ^ s` and `π ^ (-s)` are inverse homotheties. -/
theorem twist_neg_twist (ι : M.Arity) (s : Int) (S : P.Obj ι) :
    P.twist ι s (P.twist ι (-s) S) = S := by
  rw [← P.twist_add]
  have h : s + -s = 0 := by omega
  rw [h, P.twist_zero]

/-- The reverse composition of `π ^ s` and `π ^ (-s)`. -/
theorem twist_twist_neg (ι : M.Arity) (s : Int) (S : P.Obj ι) :
    P.twist ι (-s) (P.twist ι s S) = S := by
  rw [← P.twist_add]
  have h : -s + s = 0 := by omega
  rw [h, P.twist_zero]

/-- For nonnegative `s`, the ball of depth `s` lies in `o ^ ι`: `π o ≤ o` iterated. -/
private theorem twist_basePow_le_nat : ∀ (n : Nat) (ι : M.Arity),
    P.le (P.twist ι (n : Int) (P.basePow ι)) (P.basePow ι)
  | 0, ι => by
    change P.le (P.twist ι 0 (P.basePow ι)) (P.basePow ι)
    rw [P.twist_zero]
    exact P.le_refl _
  | n + 1, ι => by
    have ih := twist_basePow_le_nat n ι
    have he : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    have h1 : P.le (P.twist ι ((n + 1 : Nat) : Int) (P.basePow ι))
        (P.twist ι (n : Int) (P.basePow ι)) := by
      rw [he, P.twist_add]
      exact P.twist_le (n : Int) (P.twist_basePow_le ι)
    exact P.le_trans h1 ih

/-- For nonnegative `s`, `π ^ s o ^ ι ≤ o ^ ι`. -/
theorem twist_basePow_le_of_nonneg {ι : M.Arity} {s : Int} (h : 0 ≤ s) :
    P.le (P.twist ι s (P.basePow ι)) (P.basePow ι) := by
  have hs : s = (s.toNat : Int) := (Int.toNat_of_nonneg h).symm
  rw [hs]
  exact twist_basePow_le_nat P s.toNat ι

/-- Balls are antitone in the depth (`PlaceModule.ball_antitone`): deeper is smaller. -/
theorem ball_antitone {ι : M.Arity} {a b : Int} (h : a ≤ b) :
    P.le (P.ball ι b) (P.ball ι a) := by
  have hd : 0 ≤ b - a := by omega
  have hb : P.ball ι b = P.twist ι a (P.twist ι (b - a) (P.basePow ι)) := by
    show P.twist ι b (P.basePow ι) = P.twist ι a (P.twist ι (b - a) (P.basePow ι))
    rw [← P.twist_add ι a (b - a) (P.basePow ι)]
    congr 1
    omega
  rw [hb]
  show P.le (P.twist ι a (P.twist ι (b - a) (P.basePow ι)))
    (P.twist ι a (P.basePow ι))
  exact P.twist_le a (twist_basePow_le_of_nonneg P hd)

/-- `π o ^ ι` lies in `o ^ ι`. -/
theorem ball_one_le_basePow (ι : M.Arity) :
    P.le (P.ball ι 1) (P.basePow ι) :=
  twist_basePow_le_of_nonneg P (by decide)

/-- `π ^ s` is an equivalence on matrix morphisms: `t (π^s A) ≤ π^s B ↔ t A ≤ B`. -/
theorem twist_hom_iff {ι κ : M.Arity} (s : Int) {A : P.Obj ι} {B : P.Obj κ} {t : M.Mat κ ι} :
    P.hom (P.twist ι s A) (P.twist κ s B) t ↔ P.hom A B t := by
  constructor
  · intro h
    have h' := P.twist_hom (-s) h
    rwa [P.twist_twist_neg, P.twist_twist_neg] at h'
  · exact P.twist_hom s

/-- Because `π ^ s` is an automorphism of valued modules, it commutes with `infComap`. -/
theorem twist_infComap {ι κ : M.Arity} (s : Int) (A : P.Obj ι) (t : M.Mat κ ι) (B : P.Obj κ) :
    P.twist ι s (P.infComap A t B) = P.infComap (P.twist ι s A) t (P.twist κ s B) := by
  apply P.le_antisymm
  · rw [BarePremodule.le, P.mem_infComap, M.comp_id]
    obtain ⟨hA, hB⟩ := P.mem_infComap_self A t B
    exact ⟨P.twist_le s hA, P.twist_hom s hB⟩
  · have h : P.le (P.twist ι (-s) (P.infComap (P.twist ι s A) t (P.twist κ s B)))
        (P.infComap A t B) := by
      rw [BarePremodule.le, P.mem_infComap, M.comp_id]
      obtain ⟨hA, hB⟩ := P.mem_infComap_self (P.twist ι s A) t (P.twist κ s B)
      refine ⟨?_, ?_⟩
      · have hA' := P.twist_le (-s) hA
        rwa [P.twist_twist_neg] at hA'
      · have hB' := P.twist_hom (-s) hB
        rwa [P.twist_twist_neg] at hB'
    have h' := P.twist_le s h
    rwa [P.twist_neg_twist] at h'

/-- `π ^ s` commutes with meets (`inf`). -/
theorem twist_inf {ι : M.Arity} (s : Int) (A B : P.Obj ι) :
    P.twist ι s (P.inf A B) = P.inf (P.twist ι s A) (P.twist ι s B) :=
  P.twist_infComap s A (M.idMat ι) B

/-- Twisting a deeper ball `B_{k + n}` up by `-k` recovers `B_n` inside `o ^ ι`. -/
theorem basePow_inf_twist_ball (ι : M.Arity) (k n : Nat) :
    P.inf (P.basePow ι) (P.twist ι (-(k : Int)) (P.ball ι ((k + n : Nat) : Int))) =
      P.ball ι (n : Int) := by
  have htw : P.twist ι (-(k : Int)) (P.ball ι ((k + n : Nat) : Int)) = P.ball ι (n : Int) := by
    rw [P.twist_ball]
    congr 1
    omega
  rw [htw]
  apply P.le_antisymm
  · exact (P.mem_infComap_self ..).2
  · rw [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id]
    exact ⟨P.twist_basePow_le_of_nonneg (by omega), P.le_refl _⟩

end BarePlaceModule

/-! ## 2. Bare integral structures and the local index -/

/-- The shift by `(k, l)` reads the middle `n` digits at depth `k + n + l`.
See `src/New/Foundations/Place/Basic.lean:209` and `Ray.lean:43,62` in
`lsernau/abc-lean@6b1a33c`. -/
def BarePlaceModule.IsRay {M : MatrixAction} (P : BarePlaceModule M) {ι : M.Arity}
    (X : Nat → P.Obj ι) : Prop :=
  ∀ k n l : Nat, P.sup (P.inf (P.basePow ι) (P.twist ι (-(k : Int)) (X (k + n + l))))
    (P.ball ι n) = X n

/-- Each subspace has a lattice ray with prescribed volume. We use one abstract
matrix action and a predicate for integrality in place of the two base changes. -/
structure BareIntegralStructure (M : MatrixAction) (P : BarePlaceModule M)
    (R : BareRankModule M) where
  /-- The integral matrices of the base ring `O`. -/
  integral : {ι κ : M.Arity} → M.Mat κ ι → Prop
  /-- The lattice `lat S n`, the member at depth `n` of the ray of `S`. -/
  lat : {ι : M.Arity} → R.Obj ι → Nat → P.Obj ι
  isRay : ∀ {ι} (S : R.Obj ι), P.IsRay (lat S)
  /-- `val (lat S n) = n (dim S - |ι|)`. -/
  val_lat : ∀ {ι} (S : R.Obj ι) (n : Nat),
    P.val (lat S n) = (n : Rat) * (R.val S - (M.card ι : Rat))
  /-- `IsLax`: an integral matrix `t` with `t S ≤ T` maps `lat S n` into `lat T n`. -/
  isLax : ∀ {ι κ : M.Arity} {S : R.Obj ι} {T : R.Obj κ} {t : M.Mat κ ι},
    integral t → R.hom S T t → ∀ n, P.hom (lat S n) (lat T n) t

namespace BareIntegralStructure

variable {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
  (L : BareIntegralStructure M P R)

theorem ball_le_lat {ι} (S : R.Obj ι) (n : Nat) :
    P.le (P.ball ι n) (L.lat S n) := by
  conv => rhs; rw [← L.isRay S 0 n 0]
  exact (P.mem_mapSup_self ..).2

theorem lat_le_basePow {ι} (S : R.Obj ι) (n : Nat) :
    P.le (L.lat S n) (P.basePow ι) := by
  rw [← L.isRay S 0 n 0, BarePremodule.le, BarePremodule.sup, P.mem_mapSup, M.id_comp]
  exact ⟨(P.mem_infComap_self ..).1, P.twist_basePow_le_of_nonneg (by omega)⟩

/-- Reducing a deeper lattice modulo the shallower ball recovers that depth. -/
theorem lat_sup_ball {ι} (S : R.Obj ι) {n m : Nat} (h : n ≤ m) :
    P.sup (L.lat S m) (P.ball ι n) = L.lat S n := by
  have ray := L.isRay S 0 n (m - n)
  rw [Nat.zero_add, Nat.add_sub_of_le h, Int.ofNat_zero, Int.neg_zero, P.twist_zero] at ray
  have eq : P.inf (P.basePow ι) (L.lat S m) = L.lat S m := by
    apply P.le_antisymm
    · exact (P.mem_infComap_self ..).2
    · rw [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id]
      exact ⟨L.lat_le_basePow S m, P.one_mem _⟩
  rwa [eq] at ray

theorem lat_antitone {ι} (S : R.Obj ι) {n m : Nat} (h : n ≤ m) :
    P.le (L.lat S m) (L.lat S n) := by
  rw [← L.lat_sup_ball S h]
  exact (P.mem_mapSup_self ..).1

theorem lat_zero_eq_basePow {ι} (S : R.Obj ι) : L.lat S 0 = P.basePow ι := by
  apply P.le_antisymm (L.lat_le_basePow S 0)
  simpa only [Int.ofNat_zero, P.ball_zero] using L.ball_le_lat S 0

/-- The local index modulo `π ^ n` of the matrix `t` on the subspace `S`:
`val (lat (t S) n) - val (t (lat S n) + B_n)`, the length of `lat (t S) / t (lat S)` modulo
`π ^ n` (`PlaceModule.truncatedIndex`). -/
def truncatedIndex {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι) (n : Nat) : Rat :=
  P.val (L.lat (R.map t S) n) - P.val (P.mapSup (L.lat S n) t (P.ball κ (n : Int)))

/-- **Laxness at the image**: `t (lat S n) + B_n ≤ lat (t S) n` for integral `t`
(`PlaceModule.mapSup_lattice_le`). -/
theorem mapSup_lat_le_lat_map {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (hInt : L.integral t) (n : Nat) :
    P.le (P.mapSup (L.lat S n) t (P.ball κ (n : Int))) (L.lat (R.map t S) n) := by
  rw [BarePremodule.le]
  refine (P.mem_mapSup (A := L.lat S n) (B := P.ball κ (n : Int))
    (Y := L.lat (R.map t S) n) (s := M.idMat κ) (t := t)).mpr ⟨?_, ?_⟩
  · rw [M.id_comp]
    exact L.isLax hInt (R.mem_mapSup_self S t (R.bot κ)).1 n
  · exact L.ball_le_lat (R.map t S) n

/-- An integral matrix maps the ball `B_n` into the ball `B_n`: laxness at depth zero
(`lat_zero_eq_basePow`) followed by matrix equivariance of the twist (`twist_hom`). -/
theorem isLax_ball {ι κ : M.Arity} {t : M.Mat κ ι} (hInt : L.integral t)
    (n : Int) : P.hom (P.ball ι n) (P.ball κ n) t := by
  apply P.hom_ball_of_hom_basePow
  have h := L.isLax hInt (R.mem_mapSup_self (R.bot ι) t (R.bot κ)).1 0
  simpa only [L.lat_zero_eq_basePow] using h

/-- The local index is nonnegative (`PlaceModule.truncatedIndex_nonneg`). -/
theorem truncatedIndex_nonneg {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (hInt : L.integral t) (n : Nat) : 0 ≤ L.truncatedIndex t S n := by
  have h := P.val_mono (L.mapSup_lat_le_lat_map t S hInt n)
  unfold truncatedIndex
  grind

/-- The index with the log volume of `lat (t S) n` expanded by `val_lat`. -/
theorem truncatedIndex_eq_formula {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι) (n : Nat) :
    L.truncatedIndex t S n =
      (n : Rat) * (R.val (R.map t S) - (M.card κ : Rat)) -
        P.val (P.mapSup (L.lat S n) t (P.ball κ (n : Int))) := by
  unfold truncatedIndex
  rw [L.val_lat (R.map t S) n]

end BareIntegralStructure

/-! ## 3. Concrete witness: the 2-adic place module in arity one -/

/-- The multiplicative monoid of positive dyadic rationals in coordinates `2 ^ exp · unit`, where
`unit` is a positive odd natural. It supplies the `1 × 1` matrices of the witness. -/
structure DMat where
  exp : Int
  unit : Nat
  unit_pos : 1 ≤ unit
  unit_odd : unit % 2 = 1

namespace DMat

/-- The identity matrix `1 = 2 ^ 0 · 1`. -/
def one : DMat := ⟨0, 1, Nat.le_refl 1, rfl⟩

/-- Matrix multiplication: exponents add and odd parts multiply. -/
def mul (a b : DMat) : DMat where
  exp := a.exp + b.exp
  unit := a.unit * b.unit
  unit_pos := Nat.mul_le_mul a.unit_pos b.unit_pos
  unit_odd := by
    rw [Nat.mul_mod, a.unit_odd, b.unit_odd]

@[ext] theorem ext {a b : DMat} (he : a.exp = b.exp) (hu : a.unit = b.unit) : a = b := by
  cases a
  cases b
  simp only at he hu
  subst he
  subst hu
  rfl

end DMat

/-- The witness matrix action: one arity of cardinality one, matrices the monoid `DMat`. -/
def dMatAction : MatrixAction where
  Arity := Unit
  card := fun _ => 1
  Mat := fun _ _ => DMat
  idMat := fun _ => DMat.one
  compMat := fun r s => DMat.mul r s
  id_comp := by
    intro ι κ t
    apply DMat.ext
    · simp [DMat.mul, DMat.one]
    · simp [DMat.mul, DMat.one]
  comp_id := by
    intro ι κ t
    apply DMat.ext
    · simp [DMat.mul, DMat.one]
    · simp [DMat.mul, DMat.one]
  comp_assoc := by
    intro ι κ μ ν r s t
    apply DMat.ext
    · simp [DMat.mul, Int.add_assoc]
    · simp [DMat.mul, Nat.mul_assoc]

namespace DMat

theorem action_id_exp (ι : dMatAction.Arity) : (dMatAction.idMat ι).exp = 0 := rfl

theorem action_comp_exp (ι κ μ : dMatAction.Arity)
    (s : dMatAction.Mat μ κ) (t : dMatAction.Mat κ ι) :
    (dMatAction.compMat (ι := ι) (κ := κ) (μ := μ) s t).exp = s.exp + t.exp := rfl

end DMat

/-- The one-dimensional generic-fibre rank module over the witness matrix action: the two
subspaces `0` (dimension `0`, `false`) and `W` (dimension `1`, `true`). Every nonzero matrix
is an isomorphism, so `hom S T t` depends only on `dim S ≤ dim T`. -/
def unitRankModule : BareRankModule dMatAction where
  Obj := fun _ => Bool
  hom := fun {_ _} (S T : Bool) (_ : DMat) => S = false ∨ T = true
  mapSup := fun (S : Bool) (_ : DMat) (T : Bool) => S || T
  infComap := fun (S : Bool) (_ : DMat) (T : Bool) => S && T
  val := fun (S : Bool) => match S with | false => (0 : Rat) | true => 1
  one_mem := by intro ι A; cases A <;> simp
  mul_mem := by
    intro ι κ μ A B C s t hBC hAB
    cases A <;> cases B <;> cases C <;> simp_all
  mem_mapSup := by
    intro ι κ μ A B Y s t
    cases A <;> cases B <;> cases Y <;> simp
  mem_infComap := by
    intro ι κ μ A B X s t
    cases A <;> cases B <;> cases X <;> simp
  val_mono := by
    intro ι A B h
    cases A <;> cases B <;> simp_all <;> grind
  modular := by
    intro ι κ A t B
    cases A <;> cases B <;> simp <;> grind
  eq_of_val_le := by
    intro ι A B h1 h2
    cases A <;> cases B <;> simp_all <;> grind
  bot := fun _ => false
  top := fun _ => true
  bot_le := by intro ι A; cases A <;> simp
  le_top := by intro ι A; cases A <;> simp
  val_bot := by intro ι; show (0 : Rat) = 0; rfl
  val_top := by intro ι; show (1 : Rat) = ((1 : Nat) : Rat); rfl

/-- The witness place module: lattices `2 ^ a ℤ_2` (`a : Int`) in arity one, with
`val a = -a`, `hom a b t ↔ b ≤ a + t.exp`, `mapSup = min`, `infComap = max`, base lattice
`o = ℤ_2` (`a = 0`) and twist `s` adding `s`. -/
def unitPlaceModule : BarePlaceModule dMatAction where
  Obj := fun _ => Int
  hom := fun {_ _} (A B : Int) (t : DMat) => B ≤ A + t.exp
  mapSup := fun (A : Int) (t : DMat) (B : Int) => min (A + t.exp) B
  infComap := fun (A : Int) (t : DMat) (B : Int) => max A (B - t.exp)
  val := fun (A : Int) => -(A : Rat)
  one_mem := by
    intro ι A
    show A ≤ A + (dMatAction.idMat ι).exp
    change A ≤ A + 0
    omega
  mul_mem := by
    intro ι κ μ A B C s t hBC hAB
    show C ≤ A + (dMatAction.compMat s t).exp
    rw [DMat.action_comp_exp]
    omega
  mem_mapSup := by
    intro ι κ μ A B Y s t
    show Y ≤ min (A + t.exp) B + s.exp ↔
      Y ≤ A + (dMatAction.compMat s t).exp ∧ Y ≤ B + s.exp
    rw [DMat.action_comp_exp]
    rw [← Int.min_add_right (A + t.exp) B s.exp, Std.le_min_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  mem_infComap := by
    intro ι κ μ A B X s t
    show max A (B - t.exp) ≤ X + s.exp ↔
      A ≤ X + s.exp ∧ B ≤ X + (dMatAction.compMat t s).exp
    rw [DMat.action_comp_exp]
    rw [Std.max_le_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  val_mono := by
    intro ι A B h
    rw [DMat.action_id_exp] at h
    have hBA : B ≤ A := by omega
    have hcast : (B : Rat) ≤ (A : Rat) := by exact_mod_cast hBA
    show -((A : Int) : Rat) ≤ -((B : Int) : Rat)
    grind
  modular := by
    intro ι κ A t B
    have h : min (A + t.exp) B + max A (B - t.exp) = A + B := by omega
    have hcast : ((min (A + t.exp) B : Int) : Rat) + ((max A (B - t.exp) : Int) : Rat) =
        (A : Rat) + (B : Rat) := by exact_mod_cast h
    show -((min (A + t.exp) B : Int) : Rat) + -((max A (B - t.exp) : Int) : Rat) =
      -((A : Int) : Rat) + -((B : Int) : Rat)
    grind
  eq_of_val_le := by
    intro ι A B h1 h2
    rw [DMat.action_id_exp] at h1
    have hAB : B ≤ A := by omega
    have hBA_rat : (A : Rat) ≤ (B : Rat) := by grind
    have hBA : A ≤ B := by exact_mod_cast hBA_rat
    show A = B
    omega
  Arity1 := ()
  arity1_card := rfl
  basePow := fun _ => 0
  twist := fun _ s A => A + s
  twist_zero := by intro ι S; omega
  twist_add := by intro ι s t S; omega
  twist_hom := by
    intro ι κ s A B t h
    show B + s ≤ A + s + t.exp
    omega
  val_basePow := by
    intro ι
    show -((0 : Int) : Rat) = (0 : Rat)
    grind
  val_twist := by
    intro ι s S
    show -((S + s : Int) : Rat) = -((S : Int) : Rat) - (s : Rat) * ((1 : Nat) : Rat)
    push_cast
    grind
  twist_basePow_le := by
    intro ι
    show (0 : Int) ≤ (0 : Int) + 1 + (dMatAction.idMat ι).exp
    change (0 : Int) ≤ (0 : Int) + 1 + 0
    omega

/-- The lattice ray of the witness: `lat true n = o` (depth zero) and
`lat false n = π ^ n o`, as for the zero subspace and the whole line. -/
def witnessLat (S : Bool) (n : Nat) : Int :=
  match S with
  | false => (n : Int)
  | true => 0

/-- The witness integral structure: `t` is integral when `t.exp ≥ 0` (its value is an odd
integer times a nonnegative power of `2`). -/
def unitIntegralStructure :
    BareIntegralStructure dMatAction unitPlaceModule unitRankModule where
  integral := fun {_ _} (t : DMat) => 0 ≤ t.exp
  lat := fun {_} (S : Bool) (n : Nat) => witnessLat S n
  isRay := by
    intro ι S k n l
    simp only [BarePremodule.sup, BarePremodule.inf, BarePlaceModule.ball,
      unitPlaceModule, dMatAction, DMat.one, witnessLat]
    cases S <;> simp <;> omega
  val_lat := by
    intro ι S n
    cases S
    · simp only [witnessLat, unitPlaceModule, unitRankModule, dMatAction]
      push_cast
      grind
    · simp only [witnessLat, unitPlaceModule, unitRankModule, dMatAction]
      push_cast
      grind
  isLax := by
    intro ι κ S T t hInt hT n
    simp only [unitRankModule] at hT
    simp only [unitPlaceModule, witnessLat]
    cases S <;> cases T
    · show (n : Int) ≤ (n : Int) + t.exp
      omega
    · show (0 : Int) ≤ (n : Int) + t.exp
      omega
    · exfalso
      exact absurd hT (by decide)
    · show (0 : Int) ≤ (0 : Int) + t.exp
      omega

/-- The witness integral matrix `t = 2 = 2 ^ 1 · 1`. -/
def twoMatrix : DMat := ⟨1, 1, Nat.le_refl 1, rfl⟩

/-- `t = 2` is integral in the witness integral structure. -/
theorem twoMatrix_integral :
    unitIntegralStructure.integral (ι := ()) (κ := ()) twoMatrix := by
  show (0 : Int) ≤ (1 : Int)
  omega

/-- The local index of `t = 2` on the line `W` modulo `π ^ 1 = 2` is `1 > 0`. -/
theorem witness_truncatedIndex_eq_one :
    unitIntegralStructure.truncatedIndex (ι := ()) (κ := ()) twoMatrix true 1 = 1 := by
  simp only [BareIntegralStructure.truncatedIndex, unitIntegralStructure, unitPlaceModule,
    unitRankModule, dMatAction, DMat.one, witnessLat, twoMatrix, BareRankModule.map,
    BarePlaceModule.ball]
  simp
  push_cast
  grind

/-- The local index of `t = 2` on `W` at depth `1` is strictly positive: the Layer 3 bare
axioms have a witness with positive index, refuting the kill condition that every bare
witness is forced to `index = 0`. -/
theorem witness_index_positive :
    0 < unitIntegralStructure.truncatedIndex (ι := ()) (κ := ()) twoMatrix true 1 := by
  rw [witness_truncatedIndex_eq_one]
  decide

/-- **Kill-gate refutation.** There is a bare Layer 3 witness (integral structure over the
witness place and rank modules, integral matrix, subspace and depth) with strictly positive
local index. -/
theorem positive_index_witness :
    ∃ (L : BareIntegralStructure dMatAction unitPlaceModule unitRankModule)
      (t : DMat) (S : Bool) (n : Nat),
      L.integral (ι := ()) (κ := ()) t ∧
      0 < L.truncatedIndex (ι := ()) (κ := ()) t S n :=
  ⟨unitIntegralStructure, twoMatrix, true, 1, twoMatrix_integral, witness_index_positive⟩

/-- The local index of `t = 2` on the zero subspace is zero (only the whole line contributes). -/
theorem witness_truncatedIndex_zero_subspace :
    unitIntegralStructure.truncatedIndex (ι := ()) (κ := ()) twoMatrix false 1 = 0 := by
  simp only [BareIntegralStructure.truncatedIndex, unitIntegralStructure, unitPlaceModule,
    unitRankModule, dMatAction, DMat.one, witnessLat, twoMatrix, BareRankModule.map,
    BarePlaceModule.ball]
  simp
  have hmin : min (2 : Int) 1 = 1 := by decide
  rw [hmin]
  push_cast
  grind

/-- The witness place module's twist has the right log-volume shift on the line:
`val (π ^ n o) = -n`. -/
theorem witness_val_twist_base (n : Int) :
    unitPlaceModule.val (unitPlaceModule.twist () n (unitPlaceModule.basePow ())) = -(n : Rat) := by
  simp only [unitPlaceModule]
  push_cast
  grind

/-! ## 4. Cross-Layer Index Identities (Derived Directly from Layers 1 and 3) -/

namespace BareIntegralStructure

variable {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
  (L : BareIntegralStructure M P R)

/-- The lattice of the zero subspace at depth `n` is the ball `B_n`
(`IntegralStructure.lattice_bot`, `Place/IntegralStructure.lean:70`). -/
theorem lat_bot_eq_ball (ι : M.Arity) (n : Nat) :
    L.lat (R.bot ι) n = P.ball ι (n : Int) := by
  refine (P.eq_of_val_le (L.ball_le_lat (R.bot ι) n) ?_).symm
  rw [L.val_lat (R.bot ι) n, R.val_bot ι, P.val_ball ι (n : Int)]
  push_cast
  grind

/-- The image modulo the ball has nonnegative length. This upper bound
requires no integrality and is attained by multiplication by 2 at depth 1. -/
theorem truncatedIndex_le_rank {ι κ} (t : M.Mat κ ι) (S : R.Obj ι) (n : Nat) :
    L.truncatedIndex t S n ≤ (n : Rat) * R.val (R.map t S) := by
  have h := P.val_mono (P.mem_mapSup_self (L.lat S n) t (P.ball κ n)).2
  rw [P.val_ball] at h
  push_cast at h
  rw [L.truncatedIndex_eq_formula]
  grind

theorem truncatedIndex_zero_depth {ι κ} (t : M.Mat κ ι) (S : R.Obj ι)
    (hInt : L.integral t) : L.truncatedIndex t S 0 = 0 := by
  have := L.truncatedIndex_nonneg t S hInt 0
  have := L.truncatedIndex_le_rank t S 0
  grind

/-- The image can vanish even when the source is nonzero. -/
theorem truncatedIndex_of_map_bot {ι κ} (t : M.Mat κ ι) (S : R.Obj ι)
    (hInt : L.integral t) (h : R.map t S = R.bot κ) (n : Nat) :
    L.truncatedIndex t S n = 0 := by
  have := L.truncatedIndex_nonneg t S hInt n
  have bound := L.truncatedIndex_le_rank t S n
  rw [h, R.val_bot] at bound
  grind

theorem truncatedIndex_bot {ι κ} (t : M.Mat κ ι) (hInt : L.integral t) (n : Nat) :
    L.truncatedIndex t (R.bot ι) n = 0 :=
  L.truncatedIndex_of_map_bot t _ hInt (R.map_bot t) n

/-- Truncating to a shallower depth can only decrease the index.
The loss in volume of the image is bounded by that of its ambient lattice. -/
theorem truncatedIndex_mono {ι κ} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) {n m : Nat} (h : n ≤ m) :
    L.truncatedIndex t S n ≤ L.truncatedIndex t S m := by
  let B := P.ball κ n
  let I := P.mapSup (L.lat S m) t (P.ball κ m)
  let A := L.lat (R.map t S) m
  have vi : P.val (P.sup I B) ≤ P.val (P.mapSup (L.lat S n) t B) :=
    P.val_sup_le (P.mapSup_mono (L.lat_antitone S h) (P.ball_antitone (by omega)))
      (P.mem_mapSup_self ..).2
  have hI : P.le I A := L.mapSup_lat_le_lat_map t S ht m
  have meet := P.val_mono (P.infComap_mono (t := M.idMat κ) hI (P.le_refl B))
  have modI := P.modular I (M.idMat κ) B
  have modA := P.modular A (M.idMat κ) B
  change P.val (L.lat (R.map t S) n) - P.val (P.mapSup (L.lat S n) t B) ≤ P.val A - P.val I
  rw [← L.lat_sup_ball (R.map t S) h]
  change P.val (P.sup A B) - _ ≤ _
  unfold BarePremodule.sup at vi ⊢
  grind

/-- **Kernel formula for the local index** (`IntegralStructure.truncatedIndex_eq_val_infComap_sub`,
`Place/IntegralStructure.lean:141`), derived directly from Layer 1 (`BarePremodule.modular`,
`BareRankModule.rank_nullity`) and Layer 3 (`BarePlaceModule.val_ball`, `BareIntegralStructure.val_lat`):
`truncatedIndex t S n = val (lat S n ∩ t⁻¹ B_n) - val (lat (S ∩ ker t) n)`. -/
theorem truncatedIndex_eq_val_infComap_sub {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι) (n : Nat) :
    L.truncatedIndex t S n =
      P.val (P.infComap (L.lat S n) t (P.ball κ (n : Int))) - P.val (L.lat (R.infKer S t) n) := by
  have hmod := P.modular (L.lat S n) t (P.ball κ (n : Int))
  have hrn := R.rank_nullity t S
  have hvS := L.val_lat S n
  have hvIm := L.val_lat (R.map t S) n
  have hvKer := L.val_lat (R.infKer S t) n
  have hvB := P.val_ball κ (n : Int)
  unfold truncatedIndex
  push_cast at hvB
  grind

/-- Only the first map must be integral. The composite maps the original
lattice into the outer image by laxness and composition of morphisms. -/
theorem truncatedIndex_map_le {ι κ ρ : M.Arity}
    (u : M.Mat ρ κ) (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (n : Nat) :
    L.truncatedIndex u (R.map t S) n ≤ L.truncatedIndex (M.compMat u t) S n := by
  obtain ⟨hu, hb⟩ := P.mem_mapSup_self (L.lat (R.map t S) n) u (P.ball ρ n)
  have le : P.le (P.mapSup (L.lat S n) (M.compMat u t) (P.ball ρ n))
      (P.mapSup (L.lat (R.map t S) n) u (P.ball ρ n)) := by
    rw [BarePremodule.le, P.mem_mapSup, M.id_comp]
    exact ⟨P.mul_mem hu (L.isLax ht (R.mem_mapSup_self S t (R.bot κ)).1 n), hb⟩
  have := P.val_mono le
  unfold truncatedIndex
  rw [R.map_comp]
  grind

/-- For two integral maps the increase under composition is at most
the index of the first map. Use modularity to bound the volume lost when
replacing the intermediate lattice by the image modulo the ball. -/
theorem truncatedIndex_comp_le {ι κ ρ} (u : M.Mat ρ κ) (t : M.Mat κ ι) (S : R.Obj ι)
    (hu : L.integral u) (ht : L.integral t) (n : Nat) :
    L.truncatedIndex (M.compMat u t) S n ≤
      L.truncatedIndex u (R.map t S) n + L.truncatedIndex t S n := by
  let I := P.mapSup (L.lat S n) t (P.ball κ n)
  let A := L.lat (R.map t S) n
  have le : P.le I A := L.mapSup_lat_le_lat_map t S ht n
  have meet := P.val_mono (P.infComap_mono (t := u) le (P.le_refl (P.ball ρ n)))
  have mi := P.modular I u (P.ball ρ n)
  have ma := P.modular A u (P.ball ρ n)
  have collapse : P.mapSup I u (P.ball ρ n) = P.mapSup (L.lat S n) (M.compMat u t) (P.ball ρ n) :=
    P.mapSup_mapSup (L.isLax_ball hu n)
  rw [collapse] at mi
  unfold truncatedIndex
  rw [R.map_comp]
  grind

/-! ### 4b. Depth Increments, Full `IsRay` Kernel Shift, and Saturation -/

/-- Twisting `lat S (k + n)` up by `-k` and intersecting with `o ^ ι` recovers `lat S n`
(the full `k > 0` shift law of `IsRay`, `Foundations/Place/Ray.lean:160`). -/
theorem basePow_inf_twist_lat {ι : M.Arity} (S : R.Obj ι) (k n : Nat) :
    P.inf (P.basePow ι) (P.twist ι (-(k : Int)) (L.lat S (k + n))) = L.lat S n := by
  have ray := L.isRay S k n 0
  rw [Nat.add_zero] at ray
  have hball : P.le (P.ball ι (n : Int))
      (P.inf (P.basePow ι) (P.twist ι (-(k : Int)) (L.lat S (k + n)))) := by
    rw [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id]
    refine ⟨P.twist_basePow_le_of_nonneg (by omega), ?_⟩
    have hle := P.twist_le (-(k : Int)) (L.ball_le_lat S (k + n))
    rw [P.twist_ball] at hle
    have hk : -(k : Int) + ((k + n : Nat) : Int) = (n : Int) := by omega
    rwa [hk] at hle
  have habs : P.sup (P.inf (P.basePow ι) (P.twist ι (-(k : Int)) (L.lat S (k + n))))
      (P.ball ι (n : Int)) =
      P.inf (P.basePow ι) (P.twist ι (-(k : Int)) (L.lat S (k + n))) := by
    apply P.le_antisymm
    · rw [BarePremodule.le, BarePremodule.sup, P.mem_mapSup, M.id_comp]
      exact ⟨P.le_refl _, hball⟩
    · exact (P.mem_mapSup_self ..).1
  rwa [habs] at ray

/-- For integral `t`, intersecting with `o ^ ι` distributes across `infComap`
because `t (o ^ ι) ≤ o ^ κ`. -/
theorem basePow_inf_infComap {ι κ : M.Arity} {t : M.Mat κ ι} (ht : L.integral t)
    (A : P.Obj ι) (B : P.Obj κ) :
    P.inf (P.basePow ι) (P.infComap A t B) =
      P.infComap (P.inf (P.basePow ι) A) t (P.inf (P.basePow κ) B) := by
  have h0 : P.hom (P.basePow ι) (P.basePow κ) t := by
    have h := L.isLax_ball ht 0
    rwa [P.ball_zero, P.ball_zero] at h
  apply P.le_antisymm
  · rw [BarePremodule.le, P.mem_infComap, M.comp_id]
    obtain ⟨hO, hAB⟩ := P.mem_infComap_self (P.basePow ι) (M.idMat ι) (P.infComap A t B)
    rw [P.mem_infComap, M.comp_id] at hAB
    refine ⟨?_, ?_⟩
    · simp only [BarePremodule.inf, P.mem_infComap, M.comp_id]
      exact ⟨hO, hAB.1⟩
    · simp only [BarePremodule.inf, P.mem_infComap, M.id_comp]
      have h1 := P.mul_mem h0 hO
      rw [M.comp_id] at h1
      exact ⟨h1, hAB.2⟩
  · simp only [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id]
    obtain ⟨hOA, hOB⟩ := P.mem_infComap_self (P.inf (P.basePow ι) A) t (P.inf (P.basePow κ) B)
    simp only [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id, M.id_comp] at hOA hOB
    exact ⟨hOA.1, hOA.2, hOB.2⟩

/-- Volume of the kernel-solution lattice `Y[n + k] = lat S (n + k) ∩ t⁻¹ B_{n + k}` reduced
modulo `B_n` (`IsRay.val_infComap_sup_ball`, `Foundations/Place/Ray.lean:233`). -/
theorem val_infComap_sup_ball {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (n k : Nat) :
    P.val (P.sup (P.infComap (L.lat S (n + k)) t (P.ball κ ((n + k : Nat) : Int)))
        (P.ball ι (n : Int))) =
      P.val (P.infComap (L.lat S (n + k)) t (P.ball κ ((n + k : Nat) : Int))) -
        P.val (P.infComap (L.lat S k) t (P.ball κ (k : Int))) := by
  let Ynk := P.infComap (L.lat S (n + k)) t (P.ball κ ((n + k : Nat) : Int))
  let Yk := P.infComap (L.lat S k) t (P.ball κ (k : Int))
  have hdiv : P.inf (P.basePow ι) (P.twist ι (-(n : Int)) Ynk) = Yk := by
    show P.inf (P.basePow ι)
        (P.twist ι (-(n : Int)) (P.infComap (L.lat S (n + k)) t (P.ball κ ((n + k : Nat) : Int)))) =
      P.infComap (L.lat S k) t (P.ball κ (k : Int))
    rw [P.twist_infComap, L.basePow_inf_infComap ht, L.basePow_inf_twist_lat S n k,
      P.basePow_inf_twist_ball κ n k]
  have hmeet : P.inf (P.ball ι (n : Int)) Ynk = P.twist ι (n : Int) Yk := by
    rw [← hdiv, P.twist_inf, P.twist_neg_twist]
    rfl
  have hcomm : P.val (P.inf Ynk (P.ball ι (n : Int))) = P.val (P.inf (P.ball ι (n : Int)) Ynk) := by
    have h1 : P.le (P.inf Ynk (P.ball ι (n : Int))) (P.inf (P.ball ι (n : Int)) Ynk) := by
      simp only [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id]
      obtain ⟨ha, hb⟩ := P.mem_infComap_self Ynk (M.idMat ι) (P.ball ι (n : Int))
      exact ⟨hb, ha⟩
    have h2 : P.le (P.inf (P.ball ι (n : Int)) Ynk) (P.inf Ynk (P.ball ι (n : Int))) := by
      simp only [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id]
      obtain ⟨ha, hb⟩ := P.mem_infComap_self (P.ball ι (n : Int)) (M.idMat ι) Ynk
      exact ⟨hb, ha⟩
    exact congrArg P.val (P.le_antisymm h1 h2)
  have hmod := P.modular Ynk (M.idMat ι) (P.ball ι (n : Int))
  change P.val (P.sup Ynk (P.ball ι (n : Int))) + P.val (P.inf Ynk (P.ball ι (n : Int))) =
    P.val Ynk + P.val (P.ball ι (n : Int)) at hmod
  rw [hcomm, hmeet, P.val_twist, P.val_ball] at hmod
  grind

/-- **Exact upstream depth-increment identity** (`IntegralStructure.truncatedIndex_add_sub`,
`Foundations/Place/IntegralStructure.lean:154`): the growth of the local index from depth `k`
to `n + k` equals the excess of the modulo-`π^{n+k}` kernel solutions reduced modulo `π^n`
over `lat (S ∩ ker t) n`. -/
theorem truncatedIndex_add_sub {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (n k : Nat) :
    L.truncatedIndex t S (n + k) - L.truncatedIndex t S k =
      P.val (P.sup (P.infComap (L.lat S (n + k)) t (P.ball κ ((n + k : Nat) : Int)))
          (P.ball ι (n : Int))) -
        P.val (L.lat (R.infKer S t) n) := by
  rw [L.truncatedIndex_eq_val_infComap_sub t S (n + k),
    L.truncatedIndex_eq_val_infComap_sub t S k,
    L.val_infComap_sup_ball t S ht n k,
    L.val_lat (R.infKer S t) (n + k), L.val_lat (R.infKer S t) k, L.val_lat (R.infKer S t) n]
  push_cast
  grind

/-- Reducing the deeper image lattice `t (lat S m) + B_m` modulo the shallower ball `B_n`
recovers `t (lat S n) + B_n` (`IsRay.mapSup_sup_ball`, `Foundations/Place/Ray.lean:219`). -/
theorem mapSup_lat_sup_ball_eq {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) {n m : Nat} (h : n ≤ m) :
    P.sup (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int)) =
      P.mapSup (L.lat S n) t (P.ball κ (n : Int)) := by
  have h1 : P.sup (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int)) =
      P.mapSup (L.lat S m) t (P.ball κ (n : Int)) := by
    have hball : P.hom (P.ball κ (m : Int)) (P.ball κ (n : Int)) (M.idMat κ) :=
      P.ball_antitone (by omega)
    have hm := P.mapSup_mapSup (A := L.lat S m) (B := P.ball κ (m : Int))
      (D := P.ball κ (n : Int)) (t := t) (u := M.idMat κ) hball
    rw [M.id_comp] at hm
    exact hm
  have h2 : P.mapSup (L.lat S n) t (P.ball κ (n : Int)) =
      P.mapSup (L.lat S m) t (P.ball κ (n : Int)) := by
    rw [← L.lat_sup_ball S h]
    have hm := P.mapSup_mapSup (A := L.lat S m) (B := P.ball ι (n : Int))
      (D := P.ball κ (n : Int)) (t := M.idMat ι) (u := t) (L.isLax_ball ht (n : Int))
    rw [M.comp_id] at hm
    exact hm
  exact h1.trans h2.symm

/-- **Target-side exact increment identity**: the growth `I_m - I_n` equals the volume gap
between `lat (t S) m ∩ B_n` and `(t (lat S m) + B_m) ∩ B_n`. -/
theorem truncatedIndex_sub_eq_inf_diff {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) {n m : Nat} (h : n ≤ m) :
    L.truncatedIndex t S m - L.truncatedIndex t S n =
      P.val (P.inf (L.lat (R.map t S) m) (P.ball κ (n : Int))) -
        P.val (P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int))) := by
  let A := L.lat (R.map t S) m
  let J := P.mapSup (L.lat S m) t (P.ball κ (m : Int))
  let B := P.ball κ (n : Int)
  have hA := P.modular A (M.idMat κ) B
  have hJ := P.modular J (M.idMat κ) B
  change P.val (P.sup A B) + P.val (P.inf A B) = P.val A + P.val B at hA
  change P.val (P.sup J B) + P.val (P.inf J B) = P.val J + P.val B at hJ
  have hAsup : P.sup A B = L.lat (R.map t S) n := L.lat_sup_ball (R.map t S) h
  have hJsup : P.sup J B = P.mapSup (L.lat S n) t B := L.mapSup_lat_sup_ball_eq t S ht h
  rw [hAsup] at hA
  rw [hJsup] at hJ
  unfold truncatedIndex
  grind

/-- **Exact depth-increment formula against the rank ceiling**:
`I_m - I_n = (m - n) dim(t S) - (val((t (lat S m) + B_m) ∩ B_n) - val(B_m))`. -/
theorem truncatedIndex_sub_eq_exact {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) {n m : Nat} (h : n ≤ m) :
    L.truncatedIndex t S m - L.truncatedIndex t S n =
      ((m - n : Nat) : Rat) * R.val (R.map t S) -
        (P.val (P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int))) -
          P.val (P.ball κ (m : Int))) := by
  let J := P.mapSup (L.lat S m) t (P.ball κ (m : Int))
  let B := P.ball κ (n : Int)
  have hJ := P.modular J (M.idMat κ) B
  change P.val (P.sup J B) + P.val (P.inf J B) = P.val J + P.val B at hJ
  rw [L.mapSup_lat_sup_ball_eq t S ht h] at hJ
  have hv1 := L.val_lat (R.map t S) m
  have hv2 := L.val_lat (R.map t S) n
  have hBm := P.val_ball κ (m : Int)
  have hBn := P.val_ball κ (n : Int)
  have hmn : ((m - n : Nat) : Rat) = (m : Rat) - (n : Rat) := by
    have hnat : m - n + n = m := Nat.sub_add_cancel h
    have hrat : (((m - n + n : Nat) : Rat)) = (m : Rat) := congrArg (fun k : Nat => (k : Rat)) hnat
    push_cast at hrat
    grind
  unfold truncatedIndex
  rw [hv1, hv2, hmn]
  push_cast at hBm hBn
  grind

/-- **Upper depth-increment bound**: increasing the depth from `n` to `m` raises the local
index by at most `(m - n) dim(t S)`. -/
theorem truncatedIndex_sub_le {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) {n m : Nat} (h : n ≤ m) :
    L.truncatedIndex t S m - L.truncatedIndex t S n ≤
      ((m - n : Nat) : Rat) * R.val (R.map t S) := by
  have hBm_le : P.le (P.ball κ (m : Int))
      (P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int))) := by
    rw [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id]
    exact ⟨(P.mem_mapSup_self ..).2, P.ball_antitone (by omega)⟩
  have hv := P.val_mono hBm_le
  rw [L.truncatedIndex_sub_eq_exact t S ht h]
  grind

/-- **Single-step increment window**: each extra digit adds between `0` and `dim(t S)` to the
local index. -/
theorem truncatedIndex_succ_sub_le {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (n : Nat) :
    0 ≤ L.truncatedIndex t S (n + 1) - L.truncatedIndex t S n ∧
      L.truncatedIndex t S (n + 1) - L.truncatedIndex t S n ≤ R.val (R.map t S) := by
  refine ⟨?_, ?_⟩
  · have h := L.truncatedIndex_mono t S ht (Nat.le_succ n)
    grind
  · have h := L.truncatedIndex_sub_le t S ht (Nat.le_succ n)
    have h1 : n + 1 - n = 1 := by omega
    rw [h1] at h
    grind

/-- **Exact maximal-growth characterization**: the depth increment attains `(m - n) dim(t S)`
if and only if the image lattice `(t (lat S m) + B_m)` meets `B_n` trivially (just `B_m`). -/
theorem truncatedIndex_sub_eq_max_iff {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) {n m : Nat} (h : n ≤ m) :
    L.truncatedIndex t S m - L.truncatedIndex t S n =
        ((m - n : Nat) : Rat) * R.val (R.map t S) ↔
      P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int)) =
        P.ball κ (m : Int) := by
  have hBm_le : P.le (P.ball κ (m : Int))
      (P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int))) := by
    rw [BarePremodule.le, BarePremodule.inf, P.mem_infComap, M.comp_id]
    exact ⟨(P.mem_mapSup_self ..).2, P.ball_antitone (by omega)⟩
  rw [L.truncatedIndex_sub_eq_exact t S ht h]
  constructor
  · intro heq
    have hval : P.val (P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int))) ≤
        P.val (P.ball κ (m : Int)) := by grind
    exact (P.eq_of_val_le hBm_le hval).symm
  · intro heq
    rw [heq]
    grind

/-- **Exact saturation characterization**: the local index stops growing between depths `n` and
`m` if and only if `(t (lat S m) + B_m) ∩ B_n` already fills `lat (t S) m ∩ B_n`. -/
theorem truncatedIndex_eq_iff_saturation {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) {n m : Nat} (h : n ≤ m) :
    L.truncatedIndex t S m = L.truncatedIndex t S n ↔
      P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int)) =
        P.inf (L.lat (R.map t S) m) (P.ball κ (n : Int)) := by
  have hle : P.le (P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int)))
      (P.inf (L.lat (R.map t S) m) (P.ball κ (n : Int))) :=
    P.infComap_mono (t := M.idMat κ) (L.mapSup_lat_le_lat_map t S ht m) (P.le_refl _)
  have hdiff := L.truncatedIndex_sub_eq_inf_diff t S ht h
  constructor
  · intro heq
    have hval : P.val (P.inf (L.lat (R.map t S) m) (P.ball κ (n : Int))) ≤
        P.val (P.inf (P.mapSup (L.lat S m) t (P.ball κ (m : Int))) (P.ball κ (n : Int))) := by
      grind
    exact P.eq_of_val_le hle hval
  · intro heq
    rw [heq] at hdiff
    grind

end BareIntegralStructure

/-- General closed form for the 2-adic witness: for every `t = 2^e · odd`
and every depth `n`, `truncatedIndex t W n = min(e, n)`. -/
theorem witness_truncatedIndex_formula (t : DMat) (n : Nat) :
    unitIntegralStructure.truncatedIndex (ι := ()) (κ := ()) t true n =
      ((min t.exp (n : Int) : Int) : Rat) := by
  simp only [BareIntegralStructure.truncatedIndex, unitIntegralStructure, unitPlaceModule,
    unitRankModule, dMatAction, DMat.one, witnessLat, BareRankModule.map, BarePlaceModule.ball]
  have h0 : (0 : Int) + t.exp = t.exp := by omega
  have h1 : (0 : Int) + (n : Int) = (n : Int) := by omega
  simp [h0, h1]
  grind

/-- Before saturation (`n ≤ m ≤ t.exp`), the dyadic witness attains exact maximal depth
growth `I_m - I_n = m - n`. -/
theorem witness_truncatedIndex_sub_before_saturation (t : DMat) {n m : Nat}
    (hnm : n ≤ m) (hme : (m : Int) ≤ t.exp) :
    unitIntegralStructure.truncatedIndex (ι := ()) (κ := ()) t true m -
        unitIntegralStructure.truncatedIndex (ι := ()) (κ := ()) t true n =
      ((m - n : Nat) : Rat) := by
  rw [witness_truncatedIndex_formula, witness_truncatedIndex_formula]
  have hm : min t.exp (m : Int) = (m : Int) := by omega
  have hn : min t.exp (n : Int) = (n : Int) := by omega
  rw [hm, hn]
  have hnat : m - n + n = m := Nat.sub_add_cancel hnm
  have hrat : (((m - n + n : Nat) : Rat)) = (m : Rat) := congrArg (fun k : Nat => (k : Rat)) hnat
  push_cast at hrat ⊢
  grind

/-- After saturation (`t.exp ≤ n ≤ m`), the dyadic witness has zero depth gain (`I_m - I_n = 0`). -/
theorem witness_truncatedIndex_sub_after_saturation (t : DMat) {n m : Nat}
    (hen : t.exp ≤ (n : Int)) (hnm : n ≤ m) :
    unitIntegralStructure.truncatedIndex (ι := ()) (κ := ()) t true m -
        unitIntegralStructure.truncatedIndex (ι := ()) (κ := ()) t true n = 0 := by
  rw [witness_truncatedIndex_formula, witness_truncatedIndex_formula]
  have hm : min t.exp (m : Int) = t.exp := by omega
  have hn : min t.exp (n : Int) = t.exp := by omega
  rw [hm, hn]
  grind

end BareDefinition
