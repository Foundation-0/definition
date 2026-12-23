import Definition
import Explorations.ResidualExamples
import Explorations.S6Parent.AdelicAlignment

/-!
# Bridging Exploratory Counterexamples to the Core Layer 3 and Layer 4 Interfaces

Two matrices over `ℤ` can share the exact same Gram matrix (`25 I₂`) and the exact same
determinant (`25`) yet lose different amounts of information modulo `5`: `5 I₂` has a
25-element kernel modulo `5` while `[[3, -4], [4, 3]]` has a 5-element kernel
(`ResidualExamples.p5_gram_index_null`).

In a unimodular `ℤ₅`-basis (Smith normal form), `5 I₂` acts as `diag(5, 5)` (exponents `(1, 1)`)
and `[[3, -4], [4, 3]]` acts as `diag(1, 25)` (exponents `(0, 2)`). This file models both
operators inside an actual rank-2 `BarePlaceModule` and `BareIntegralStructure` over `ℤ₅²`,
proving:

1. At depth `1`, the Core `truncatedIndex` separates the two operators (`I_1(5I) = 2 > 1 = I_1(B)`),
   matching the `5² = 25` vs `5¹ = 5` kernel counts of `ResidualExamples.p5_gram_index_null`.
2. At depth `2`, both indices merge to `v_5(det) = 2`: `5 I₂` is already saturated at depth `1`
   (zero increment, certified by `BareIntegralStructure.truncatedIndex_eq_iff_saturation`), while
   `[[3, -4], [4, 3]]` gains `+1` from depth `1` to depth `2` inside the Core increment window
   `0 ≤ I_2 - I_1 ≤ (2 - 1) · dim(W²) = 2`.
3. The negative local-index defect from `S6Parent.AdelicAlignment` (`2` in, `0` out) realizes an
   explicit `BareAdelicHeight` failure of the Bost slope inequality via Core `presentation_gap`.
-/

namespace BareDefinition.CoreBridge

/-! ## 1. Rank-2 `5`-Adic `BarePlaceModule` and `BareIntegralStructure` -/

abbrev P5Mat : Bool → Bool → Type
  | false, false => Int
  | true, true => Int × Int
  | false, true => Empty
  | true, false => Empty

def p5IdMat : (ι : Bool) → P5Mat ι ι
  | false => (0 : Int)
  | true => ((0 : Int), (0 : Int))

def p5CompMat : {ι κ μ : Bool} → P5Mat μ κ → P5Mat κ ι → P5Mat μ ι
  | false, false, false, r, s => r + s
  | true, true, true, r, s => (r.1 + s.1, r.2 + s.2)
  | false, false, true, r, _ => Empty.elim r
  | false, true, false, _, s => Empty.elim s
  | false, true, true, _, s => Empty.elim s
  | true, false, false, _, s => Empty.elim s
  | true, false, true, _, s => Empty.elim s
  | true, true, false, r, _ => Empty.elim r

abbrev p5Rank2Action : MatrixAction where
  Arity := Bool
  card b := if b then 2 else 1
  Mat := P5Mat
  idMat := p5IdMat
  compMat := p5CompMat
  id_comp := by
    intro ι κ t
    cases ι <;> cases κ
    · exact Int.zero_add t
    · exact Empty.elim t
    · exact Empty.elim t
    · cases t with | mk a b => exact Prod.ext (Int.zero_add a) (Int.zero_add b)
  comp_id := by
    intro ι κ t
    cases ι <;> cases κ
    · exact Int.add_zero t
    · exact Empty.elim t
    · exact Empty.elim t
    · cases t with | mk a b => exact Prod.ext (Int.add_zero a) (Int.add_zero b)
  comp_assoc := by
    intro ι κ μ ν r s t
    cases ι <;> cases κ <;> cases μ <;> cases ν
    · exact Int.add_assoc r s t
    · exact Empty.elim r
    · exact Empty.elim s
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim s
    · exact Empty.elim s
    · exact Empty.elim r
    · cases r; cases s; cases t
      exact Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)

abbrev P5RankObj : Bool → Type
  | false => Bool
  | true => Bool × Bool

def p5RankHom : {ι κ : Bool} → P5RankObj ι → P5RankObj κ → P5Mat κ ι → Prop
  | false, false, a, b, _ => a = false ∨ b = true
  | true, true, a, b, _ => (a.1 = false ∨ b.1 = true) ∧ (a.2 = false ∨ b.2 = true)
  | false, true, _, _, t => Empty.elim t
  | true, false, _, _, t => Empty.elim t

def p5RankMapSup : {ι κ : Bool} → P5RankObj ι → P5Mat κ ι → P5RankObj κ → P5RankObj κ
  | false, false, a, _, b => a || b
  | true, true, a, _, b => (a.1 || b.1, a.2 || b.2)
  | false, true, _, t, _ => Empty.elim t
  | true, false, _, t, _ => Empty.elim t

def p5RankInfComap : {ι κ : Bool} → P5RankObj ι → P5Mat κ ι → P5RankObj κ → P5RankObj ι
  | false, false, a, _, b => a && b
  | true, true, a, _, b => (a.1 && b.1, a.2 && b.2)
  | false, true, _, t, _ => Empty.elim t
  | true, false, _, t, _ => Empty.elim t

def p5RankVal : {ι : Bool} → P5RankObj ι → Rat
  | false, a => if a then 1 else 0
  | true, a => (if a.1 then 1 else 0) + (if a.2 then 1 else 0)

def p5Rank2RankModule : BareRankModule p5Rank2Action where
  Obj := P5RankObj
  hom := p5RankHom
  mapSup := p5RankMapSup
  infComap := p5RankInfComap
  val := p5RankVal
  one_mem := by
    intro ι A
    cases ι
    · cases A <;> simp [p5RankHom]
    · cases A with | mk a1 a2 => cases a1 <;> cases a2 <;> simp [p5RankHom]
  mul_mem := by
    intro ι κ μ A B C s t hBC hAB
    cases ι <;> cases κ <;> cases μ
    · cases A <;> cases B <;> cases C <;> simp_all [p5RankHom]
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim s
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases C with | mk c1 c2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
        simp_all [p5RankHom]
  mem_mapSup := by
    intro ι κ μ A B Y s t
    cases ι <;> cases κ <;> cases μ
    · cases A <;> cases B <;> cases Y <;> simp [p5RankHom, p5RankMapSup]
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim s
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases Y with | mk y1 y2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases y1 <;> cases y2 <;>
        simp [p5RankHom, p5RankMapSup]
  mem_infComap := by
    intro ι κ μ A B X s t
    cases ι <;> cases κ <;> cases μ
    · cases A <;> cases B <;> cases X <;> simp [p5RankHom, p5RankInfComap]
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim s
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim s
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases X with | mk x1 x2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases x1 <;> cases x2 <;>
        simp [p5RankHom, p5RankInfComap]
  val_mono := by
    intro ι A B h
    cases ι
    · cases A <;> cases B <;> simp_all [p5RankHom, p5RankVal] <;> grind
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
        simp_all [p5RankHom, p5RankVal] <;> grind
  modular := by
    intro ι κ A t B
    cases ι <;> cases κ
    · cases A <;> cases B <;> simp [p5RankMapSup, p5RankInfComap, p5RankVal] <;> grind
    · exact Empty.elim t
    · exact Empty.elim t
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
        simp [p5RankMapSup, p5RankInfComap, p5RankVal] <;> grind
  eq_of_val_le := by
    intro ι A B h1 h2
    cases ι
    · cases A <;> cases B <;> simp_all [p5RankHom, p5RankVal] <;> grind
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
        simp_all [p5RankHom, p5RankVal] <;> grind
  bot ι := match ι with | false => false | true => (false, false)
  top ι := match ι with | false => true | true => (true, true)
  bot_le := by
    intro ι A
    cases ι
    · cases A <;> simp [p5RankHom]
    · cases A with | mk a1 a2 => cases a1 <;> cases a2 <;> simp [p5RankHom]
  le_top := by
    intro ι A
    cases ι
    · cases A <;> simp [p5RankHom]
    · cases A with | mk a1 a2 => cases a1 <;> cases a2 <;> simp [p5RankHom]
  val_bot := by
    intro ι
    cases ι
    · rfl
    · show (0 : Rat) + 0 = 0; grind
  val_top := by
    intro ι
    cases ι
    · rfl
    · show (1 : Rat) + 1 = ((2 : Nat) : Rat); grind

abbrev P5LatObj : Bool → Type
  | false => Int
  | true => Int × Int

def p5LatHom : {ι κ : Bool} → P5LatObj ι → P5LatObj κ → P5Mat κ ι → Prop
  | false, false, a, b, e => b ≤ a + e
  | true, true, a, b, e => b.1 ≤ a.1 + e.1 ∧ b.2 ≤ a.2 + e.2
  | false, true, _, _, t => Empty.elim t
  | true, false, _, _, t => Empty.elim t

def p5LatMapSup : {ι κ : Bool} → P5LatObj ι → P5Mat κ ι → P5LatObj κ → P5LatObj κ
  | false, false, a, e, b => min (a + e) b
  | true, true, a, e, b => (min (a.1 + e.1) b.1, min (a.2 + e.2) b.2)
  | false, true, _, t, _ => Empty.elim t
  | true, false, _, t, _ => Empty.elim t

def p5LatInfComap : {ι κ : Bool} → P5LatObj ι → P5Mat κ ι → P5LatObj κ → P5LatObj ι
  | false, false, a, e, b => max a (b - e)
  | true, true, a, e, b => (max a.1 (b.1 - e.1), max a.2 (b.2 - e.2))
  | false, true, _, t, _ => Empty.elim t
  | true, false, _, t, _ => Empty.elim t

def p5LatVal : {ι : Bool} → P5LatObj ι → Rat
  | false, a => -(a : Rat)
  | true, a => -(a.1 : Rat) - (a.2 : Rat)

def p5LatBasePow : (ι : Bool) → P5LatObj ι
  | false => (0 : Int)
  | true => ((0 : Int), (0 : Int))

def p5LatTwist : (ι : Bool) → Int → P5LatObj ι → P5LatObj ι
  | false, s, a => a + s
  | true, s, a => (a.1 + s, a.2 + s)

private theorem int_mem_mapSup_iff (a b y s t : Int) :
    y ≤ min (a + t) b + s ↔ y ≤ a + (s + t) ∧ y ≤ b + s := by
  rw [← Int.min_add_right, Std.le_min_iff]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)

private theorem int_mem_infComap_iff (a b x s t : Int) :
    max a (b - t) ≤ x + s ↔ a ≤ x + s ∧ b ≤ x + (t + s) := by
  rw [Std.max_le_iff]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)

def p5Rank2PlaceModule : BarePlaceModule p5Rank2Action where
  Obj := P5LatObj
  hom := p5LatHom
  mapSup := p5LatMapSup
  infComap := p5LatInfComap
  val := p5LatVal
  one_mem := by
    intro ι A
    cases ι
    · exact Int.le_of_eq (Int.add_zero A).symm
    · cases A with | mk a1 a2 => dsimp [p5Rank2Action, p5IdMat, p5LatHom]; omega
  mul_mem := by
    intro ι κ μ A B C s t hBC hAB
    cases ι <;> cases κ <;> cases μ
    · let a : Int := A; let b : Int := B; let c : Int := C; let es : Int := s; let et : Int := t
      have h1 : c ≤ b + es := hBC
      have h2 : b ≤ a + et := hAB
      change c ≤ a + (es + et); omega
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim s
    · cases A; cases B; cases C; cases s; cases t
      dsimp [p5Rank2Action, p5CompMat, p5LatHom] at hBC hAB ⊢; omega
  mem_mapSup := by
    intro ι κ μ A B Y s t
    cases ι <;> cases κ <;> cases μ
    · exact int_mem_mapSup_iff A B Y s t
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim t
    · exact Empty.elim s
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases Y with | mk y1 y2 =>
      cases s with | mk s1 s2 =>
      cases t with | mk t1 t2 =>
      have h1 := int_mem_mapSup_iff a1 b1 y1 s1 t1
      have h2 := int_mem_mapSup_iff a2 b2 y2 s2 t2
      dsimp [p5Rank2Action, p5CompMat, p5LatHom, p5LatMapSup]
      grind
  mem_infComap := by
    intro ι κ μ A B X s t
    cases ι <;> cases κ <;> cases μ
    · exact int_mem_infComap_iff A B X s t
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim s
    · exact Empty.elim s
    · exact Empty.elim t
    · exact Empty.elim s
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases X with | mk x1 x2 =>
      cases s with | mk s1 s2 =>
      cases t with | mk t1 t2 =>
      have h1 := int_mem_infComap_iff a1 b1 x1 s1 t1
      have h2 := int_mem_infComap_iff a2 b2 x2 s2 t2
      dsimp [p5Rank2Action, p5CompMat, p5LatHom, p5LatInfComap]
      grind
  val_mono := by
    intro ι A B h
    cases ι
    · have hBA : (B : Int) ≤ (A : Int) := by
        have h' : (B : Int) ≤ (A : Int) + 0 := h
        rw [Int.add_zero] at h'; exact h'
      have hcast : ((B : Int) : Rat) ≤ ((A : Int) : Rat) := by exact_mod_cast hBA
      show -((A : Int) : Rat) ≤ -((B : Int) : Rat)
      grind
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      change b1 ≤ a1 + 0 ∧ b2 ≤ a2 + 0 at h
      have h1 : b1 ≤ a1 := by omega
      have h2 : b2 ≤ a2 := by omega
      have hc1 : (b1 : Rat) ≤ (a1 : Rat) := by exact_mod_cast h1
      have hc2 : (b2 : Rat) ≤ (a2 : Rat) := by exact_mod_cast h2
      show -(a1 : Rat) - (a2 : Rat) ≤ -(b1 : Rat) - (b2 : Rat)
      grind
  modular := by
    intro ι κ A t B
    cases ι <;> cases κ
    · have h : min ((A : Int) + (t : Int)) (B : Int) + max (A : Int) ((B : Int) - (t : Int)) =
          (A : Int) + (B : Int) := by
        let a : Int := A; let b : Int := B; let e : Int := t
        change min (a + e) b + max a (b - e) = a + b; omega
      have hcast : ((min ((A : Int) + (t : Int)) (B : Int) : Int) : Rat) +
          ((max (A : Int) ((B : Int) - (t : Int)) : Int) : Rat) =
          ((A : Int) : Rat) + ((B : Int) : Rat) := by exact_mod_cast h
      show -((min ((A : Int) + (t : Int)) (B : Int) : Int) : Rat) +
          -((max (A : Int) ((B : Int) - (t : Int)) : Int) : Rat) =
        -((A : Int) : Rat) + -((B : Int) : Rat)
      grind
    · exact Empty.elim t
    · exact Empty.elim t
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      cases t with | mk e1 e2 =>
      have h1 : min (a1 + e1) b1 + max a1 (b1 - e1) = a1 + b1 := by omega
      have h2 : min (a2 + e2) b2 + max a2 (b2 - e2) = a2 + b2 := by omega
      have hc1 : ((min (a1 + e1) b1 : Int) : Rat) + ((max a1 (b1 - e1) : Int) : Rat) =
          (a1 : Rat) + (b1 : Rat) := by exact_mod_cast h1
      have hc2 : ((min (a2 + e2) b2 : Int) : Rat) + ((max a2 (b2 - e2) : Int) : Rat) =
          (a2 : Rat) + (b2 : Rat) := by exact_mod_cast h2
      simp only [p5LatMapSup, p5LatInfComap, p5LatVal]
      grind
  eq_of_val_le := by
    intro ι A B h1 h2
    cases ι
    · have hBA : (B : Int) ≤ (A : Int) := by
        have h' : (B : Int) ≤ (A : Int) + 0 := h1
        rw [Int.add_zero] at h'; exact h'
      have hrat : ((A : Int) : Rat) ≤ ((B : Int) : Rat) := by
        change -((B : Int) : Rat) ≤ -((A : Int) : Rat) at h2; grind
      have hAB : (A : Int) ≤ (B : Int) := by exact_mod_cast hrat
      exact Int.le_antisymm hAB hBA
    · cases A with | mk a1 a2 =>
      cases B with | mk b1 b2 =>
      change b1 ≤ a1 + 0 ∧ b2 ≤ a2 + 0 at h1
      have hsum_rat : (a1 : Rat) + (a2 : Rat) ≤ (b1 : Rat) + (b2 : Rat) := by
        change -(b1 : Rat) - (b2 : Rat) ≤ -(a1 : Rat) - (a2 : Rat) at h2; grind
      have hsum_cast : ((a1 + a2 : Int) : Rat) ≤ ((b1 + b2 : Int) : Rat) := by
        push_cast; exact hsum_rat
      have hsum : a1 + a2 ≤ b1 + b2 := by exact_mod_cast hsum_cast
      exact Prod.ext (by omega) (by omega)
  Arity1 := false
  arity1_card := rfl
  basePow := p5LatBasePow
  twist := p5LatTwist
  twist_zero := by
    intro ι S
    cases ι
    · exact Int.add_zero S
    · cases S with | mk a1 a2 => exact Prod.ext (Int.add_zero a1) (Int.add_zero a2)
  twist_add := by
    intro ι s t S
    cases ι
    · let a : Int := S
      change a + (s + t) = a + t + s; omega
    · cases S with | mk a1 a2 =>
      dsimp [p5LatTwist]; exact Prod.ext (by omega) (by omega)
  twist_hom := by
    intro ι κ s A B t h
    cases ι <;> cases κ
    · let a : Int := A; let b : Int := B; let e : Int := t
      have h' : b ≤ a + e := h
      change b + s ≤ a + s + e; omega
    · exact Empty.elim t
    · exact Empty.elim t
    · cases A; cases B; cases t
      dsimp [p5LatHom, p5LatTwist] at h ⊢; omega
  val_basePow := by
    intro ι
    cases ι
    · show -((0 : Int) : Rat) = 0; grind
    · show -((0 : Int) : Rat) - ((0 : Int) : Rat) = 0; grind
  val_twist := by
    intro ι s S
    cases ι
    · show -(((S : Int) + s : Int) : Rat) = -((S : Int) : Rat) - (s : Rat) * ((1 : Nat) : Rat)
      push_cast; grind
    · cases S with | mk a1 a2 =>
      show -((a1 + s : Int) : Rat) - ((a2 + s : Int) : Rat) =
        (-(a1 : Rat) - (a2 : Rat)) - (s : Rat) * ((2 : Nat) : Rat)
      push_cast; grind
  twist_basePow_le := by
    intro ι
    cases ι
    · exact (by omega : (0 : Int) ≤ (0 : Int) + 1 + 0)
    · dsimp [p5LatHom, p5LatTwist, p5LatBasePow, p5IdMat]; omega

def p5IntegralPred : {ι κ : Bool} → P5Mat κ ι → Prop
  | false, false, e => 0 ≤ e
  | true, true, e => 0 ≤ e.1 ∧ 0 ≤ e.2
  | false, true, t => Empty.elim t
  | true, false, t => Empty.elim t

def p5LatRay : {ι : Bool} → P5RankObj ι → Nat → P5LatObj ι
  | false, s, n => if s then 0 else (n : Int)
  | true, s, n => (if s.1 then 0 else (n : Int), if s.2 then 0 else (n : Int))

private theorem int_ray_bool (s : Bool) (k n l : Nat) :
    min (max (0 : Int) ((if s then (0 : Int) else ((k + n + l : Nat) : Int)) + -(k : Int) - 0) + 0)
        ((0 : Int) + (n : Int)) =
      if s then 0 else (n : Int) := by
  cases s <;> simp <;> omega

def p5Rank2IntegralStructure :
    BareIntegralStructure p5Rank2Action p5Rank2PlaceModule p5Rank2RankModule where
  integral := p5IntegralPred
  lat := p5LatRay
  isRay := by
    intro ι S k n l
    cases ι
    · dsimp only [BarePremodule.sup, BarePremodule.inf, BarePlaceModule.ball,
        p5Rank2PlaceModule, p5Rank2Action, p5LatMapSup, p5LatInfComap,
        p5LatBasePow, p5LatTwist, p5IdMat, p5LatRay]
      exact int_ray_bool S k n l
    · cases S with | mk s1 s2 =>
      dsimp only [BarePremodule.sup, BarePremodule.inf, BarePlaceModule.ball,
        p5Rank2PlaceModule, p5Rank2Action, p5LatMapSup, p5LatInfComap,
        p5LatBasePow, p5LatTwist, p5IdMat, p5LatRay]
      exact Prod.ext (int_ray_bool s1 k n l) (int_ray_bool s2 k n l)
  val_lat := by
    intro ι S n
    cases ι
    · cases S <;> simp [p5LatRay, p5Rank2PlaceModule, p5Rank2RankModule, p5Rank2Action,
        p5LatVal, p5RankVal] <;> push_cast <;> grind
    · cases S with | mk s1 s2 =>
      cases s1 <;> cases s2 <;> simp [p5LatRay, p5Rank2PlaceModule, p5Rank2RankModule,
        p5Rank2Action, p5LatVal, p5RankVal] <;> push_cast <;> grind
  isLax := by
    intro ι κ S T t hInt hT n
    cases ι <;> cases κ
    · change (S : Bool) = false ∨ (T : Bool) = true at hT
      change (0 : Int) ≤ (t : Int) at hInt
      cases S <;> cases T
      · exact (by omega : (n : Int) ≤ (n : Int) + (t : Int))
      · exact (by omega : (0 : Int) ≤ (n : Int) + (t : Int))
      · exfalso; rcases hT with h | h <;> cases h
      · exact (by omega : (0 : Int) ≤ (0 : Int) + (t : Int))
    · exact Empty.elim t
    · exact Empty.elim t
    · cases S with | mk s1 s2 =>
      cases T with | mk t1 t2 =>
      cases t with | mk e1 e2 =>
      change (s1 = false ∨ t1 = true) ∧ (s2 = false ∨ t2 = true) at hT
      change (0 : Int) ≤ e1 ∧ (0 : Int) ≤ e2 at hInt
      cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
        simp_all [p5Rank2PlaceModule, p5LatHom, p5LatRay] <;> omega

/-! ## 2. Modeling `5 I₂` and `[[3, -4], [4, 3]]` from `ResidualExamples.p5_gram_index_null` -/

/-- `5 I₂` has Smith exponents `(1, 1)` over `ℤ₅`. -/
def mat5I : P5Mat true true := (1, 1)

/-- `[[3, -4], [4, 3]]` has determinant `25` and `gcd(3, -4, 4, 3) = 1`, so its Smith
exponents over `ℤ₅` are `(0, 2)`. -/
def matRot34 : P5Mat true true := (0, 2)

theorem mat5I_integral : p5Rank2IntegralStructure.integral (ι := true) (κ := true) mat5I := by
  dsimp [p5Rank2IntegralStructure, p5IntegralPred, mat5I]; omega

theorem matRot34_integral : p5Rank2IntegralStructure.integral (ι := true) (κ := true) matRot34 := by
  dsimp [p5Rank2IntegralStructure, p5IntegralPred, matRot34]; omega

/-- Closed form for the rank-2 `5`-adic local index on `W²`: `min(e₁, n) + min(e₂, n)`. -/
theorem p5Rank2_truncatedIndex_formula (e : P5Mat true true) (n : Nat) :
    p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) e (true, true) n =
      ((min e.1 (n : Int) : Int) : Rat) + ((min e.2 (n : Int) : Int) : Rat) := by
  cases e with | mk e1 e2 =>
  simp only [BareIntegralStructure.truncatedIndex, p5Rank2IntegralStructure,
    p5Rank2PlaceModule, p5Rank2RankModule, p5Rank2Action, BareRankModule.map,
    BarePlaceModule.ball, p5LatRay, p5LatVal, p5LatMapSup, p5LatBasePow, p5LatTwist,
    p5RankMapSup]
  have h1 : (0 : Int) + e1 = e1 := by omega
  have h2 : (0 : Int) + e2 = e2 := by omega
  have h3 : (0 : Int) + (n : Int) = (n : Int) := by omega
  simp [h1, h2, h3]
  grind

/-- **Depth-1 separation matching `ResidualExamples.p5_gram_index_null`**: both matrices share
Gram `25 I₂` and determinant `25` (`v_5(det) = 1 + 1 = 0 + 2 = 2`), yet their depth-1 local
indices are `2` (`5² = 25` mod-5 kernel elements) vs `1` (`5¹ = 5` mod-5 kernel elements). -/
theorem p5_rank2_depth1_separation :
    p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) mat5I (true, true) 1 = 2 ∧
      p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) matRot34 (true, true) 1 = 1 ∧
      mat5I.1 + mat5I.2 = matRot34.1 + matRot34.2 ∧
      ((5 : Int) * 5 - 0 * 0 = 25 ∧ (3 : Int) * 3 - (-4 : Int) * 4 = 25) := by
  have hdet := ResidualEqualizer.p5_gram_index_null.2.2.1
  refine ⟨?_, ?_, ?_, hdet⟩
  · rw [p5Rank2_truncatedIndex_formula]; simp [mat5I]; grind
  · rw [p5Rank2_truncatedIndex_formula]
    have h0 : min (0 : Int) 1 = 0 := by decide
    have h1 : min (2 : Int) 1 = 1 := by decide
    simp [matRot34, h0, h1]; grind
  · decide

/-- **Depth-2 convergence and saturation**: at depth `2`, both indices reach `v_5(det) = 2`.
`5 I₂` is already saturated at depth `1` (increment `0`, certified by Core
`truncatedIndex_eq_iff_saturation`), while `[[3, -4], [4, 3]]` gains `+1` from depth `1` to `2`
inside the Core increment bound `I_2 - I_1 ≤ (2 - 1) · dim(W²) = 2`. -/
theorem p5_rank2_depth2_merge_and_saturation :
    p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) mat5I (true, true) 2 = 2 ∧
      p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) matRot34 (true, true) 2 = 2 ∧
      p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) mat5I (true, true) 2 -
        p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) mat5I (true, true) 1 = 0 ∧
      p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) matRot34 (true, true) 2 -
        p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) matRot34 (true, true) 1 = 1 ∧
      p5Rank2PlaceModule.inf
        (p5Rank2PlaceModule.mapSup (ι := true) (κ := true)
          (p5Rank2IntegralStructure.lat (ι := true) (true, true) 2)
          mat5I (p5Rank2PlaceModule.ball true 2))
        (p5Rank2PlaceModule.ball true 1) =
        p5Rank2PlaceModule.inf
          (p5Rank2IntegralStructure.lat (ι := true)
            (p5Rank2RankModule.map (ι := true) (κ := true) mat5I (true, true)) 2)
          (p5Rank2PlaceModule.ball true 1) := by
  have h5_1 : p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) mat5I (true, true) 1 = 2 :=
    p5_rank2_depth1_separation.1
  have hr_1 : p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) matRot34 (true, true) 1 = 1 :=
    p5_rank2_depth1_separation.2.1
  have h5_2 : p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) mat5I (true, true) 2 = 2 := by
    rw [p5Rank2_truncatedIndex_formula]
    have h1 : min (1 : Int) 2 = 1 := by decide
    simp [mat5I, h1]; grind
  have hr_2 : p5Rank2IntegralStructure.truncatedIndex (ι := true) (κ := true) matRot34 (true, true) 2 = 2 := by
    rw [p5Rank2_truncatedIndex_formula]
    have h0 : min (0 : Int) 2 = 0 := by decide
    simp [matRot34, h0]; grind
  have hsat := (p5Rank2IntegralStructure.truncatedIndex_eq_iff_saturation
    (ι := true) (κ := true) mat5I (true, true) mat5I_integral (n := 1) (m := 2) (by omega)).mp
    (by rw [h5_2, h5_1])
  refine ⟨h5_2, hr_2, ?_, ?_, hsat⟩
  · rw [h5_2, h5_1]; grind
  · rw [hr_2, hr_1]; grind

/-! ## 3. Bridging `S6Parent.AdelicAlignment` Negative Local Defect to Core `presentation_gap` -/

/-- The `AdelicAlignment` counterexample (`idxP = 1, idxQ = 1, idxZ = 0, idxV = 0`, defect `-2`)
realized inside Core `BareAdelicHeight`: `presentation_gap` equals `-2 < 0`, strictly refuting
the equal-denominator Bost slope inequality. -/
theorem adelicAlignment_negative_gap_in_core :
    let P : ToyPres := ⟨0, 0, 0, 1, 1, 1, by grind⟩
    let Q : ToyPres := ⟨0, 0, 0, 1, 1, 1, by grind⟩
    let Z : ToyPres := ⟨0, 0, 0, 1, 0, 0, by grind⟩
    let V : ToyPres := ⟨0, 0, 0, 1, 0, 0, by grind⟩
    toyAdelicHeight.adelicPresentationDeg Z 0 + toyAdelicHeight.adelicPresentationDeg V 0 -
        (toyAdelicHeight.adelicPresentationDeg P 0 + toyAdelicHeight.adelicPresentationDeg Q 0) = -2 ∧
      ¬ (toyAdelicHeight.adelicPresentationDeg P 0 + toyAdelicHeight.adelicPresentationDeg Q 0 ≤
        toyAdelicHeight.adelicPresentationDeg Z 0 + toyAdelicHeight.adelicPresentationDeg V 0) := by
  intro P Q Z V
  have hgap := toyAdelicHeight.presentation_gap
    (P := P) (Q := Q) (Z := Z) (V := V) (pP := 0) (pQ := 0) (pZ := 0) (pV := 0)
    (by simp [toyAdelicHeight, P, Q, V]; grind)
    (by simp [toyAdelicHeight, P, Q, Z]; grind)
    (by simp [toyAdelicHeight, V, Z])
    (by simp [toyAdelicHeight, P, Z])
    (by simp [toyAdelicHeight, Q, V])
    (by simp [toyAdelicHeight, P, Q, V, Z])
  have hval :
      (0 + toyAdelicHeight.index Z) + (0 + toyAdelicHeight.index V) -
        ((0 + toyAdelicHeight.index P) + (0 + toyAdelicHeight.index Q)) = -2 := by
    simp [toyAdelicHeight, P, Q, Z, V]; grind
  have hden : toyAdelicHeight.logDenom Q - toyAdelicHeight.logDenom P = 0 := by
    simp [toyAdelicHeight, P, Q]; grind
  rw [hval, hden] at hgap
  refine ⟨?_, ?_⟩ <;> grind

end BareDefinition.CoreBridge
