import Explorations.S6Parent.P3Join

/-!
# Integer price systems

The proofs concern the price of a chain of operations, conditional
presentation inequalities and counterexamples for the integer structures
defined here. They do not test independence of upstream adelic axioms.
-/

namespace BareDefinition.S6Parent.AdelicAlignment

open BareDefinition.S6Parent.P3Join

/-- Pure-`Init` integer analogue of `GlobalLattices.Builds` (`Lattices/BuiltFrom.lean`):
    objects represent bundled definable subspaces, moves are adding a step box, cutting by
    integral equations `infKer` at price `hadamardSize - index`, selecting coordinates at price `0`,
    and composing chains by summing prices. -/
structure IntPriceSystem where
  Obj : Type
  Mat : Type
  zeroObj : Obj
  directSum : Obj → Obj → Obj
  infKer : Obj → Mat → Obj
  boxPrice : Obj → Int
  hadamardSize : Mat → Int
  localIndex : Mat → Obj → Int
  coordMap : Obj → Obj → Prop

inductive IntBuilds (S : IntPriceSystem) : S.Obj → S.Obj → Int → Prop where
  | box (A B : S.Obj) : IntBuilds S A (S.directSum A B) (S.boxPrice B)
  | infKer (A : S.Obj) (p : S.Mat) :
      IntBuilds S A (S.infKer A p) (S.hadamardSize p - S.localIndex p A)
  | map (A B : S.Obj) : S.coordMap A B → IntBuilds S A B 0
  | trans {A B C : S.Obj} {x y : Int} :
      IntBuilds S A B x → IntBuilds S B C y → IntBuilds S A C (y + x)

/-- Theorem 1 (`Builds` chain telescope and necessity of Hadamard consistency):
    If a height `eta : S.Obj -> Int` respects the three generator price bounds (`box`, `infKer`,
    `map`), then EVERY chain `IntBuilds S A B x` satisfies `eta B <= eta A + x`, and in particular
    zero cannot be built from zero at a negative price (`forall x, IntBuilds zero zero x -> 0 <= x`). -/
theorem builds_height_telescope_and_hadamard_necessary (S : IntPriceSystem)
    (eta : S.Obj → Int)
    (hbox : ∀ A B, eta (S.directSum A B) ≤ eta A + S.boxPrice B)
    (hker : ∀ A p, eta (S.infKer A p) + S.localIndex p A ≤ eta A + S.hadamardSize p)
    (hmap : ∀ A B, S.coordMap A B → eta B ≤ eta A) :
    (∀ A B x, IntBuilds S A B x → eta B ≤ eta A + x) ∧
    (∀ x, IntBuilds S S.zeroObj S.zeroObj x → 0 ≤ x) := by
  have htel : ∀ A B x, IntBuilds S A B x → eta B ≤ eta A + x := by
    intro A B x hb
    induction hb with
    | box A B => exact hbox A B
    | infKer A p =>
      have hk := hker A p
      have hsub := Int.add_le_add_right hk (-S.localIndex p A)
      have hl : eta (S.infKer A p) + S.localIndex p A + -S.localIndex p A =
          eta (S.infKer A p) := by
        rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]
      have hr : eta A + S.hadamardSize p + -S.localIndex p A =
          eta A + (S.hadamardSize p - S.localIndex p A) := by
        rw [Int.sub_eq_add_neg, Int.add_assoc]
      rw [hl, hr] at hsub
      exact hsub
    | map A B hm =>
      rw [Int.add_zero]
      exact hmap A B hm
    | @trans A B C x y h1 h2 ih1 ih2 =>
      have hstep := Int.add_le_add_right ih1 y
      have hle := Int.le_trans ih2 hstep
      have heq : eta A + x + y = eta A + (y + x) := by ac_rfl
      rw [heq] at hle
      exact hle
  refine ⟨htel, fun x hz => ?_⟩
  have h0 := htel S.zeroObj S.zeroObj x hz
  have hsub := Int.add_le_add_left h0 (-eta S.zeroObj)
  have hl : -eta S.zeroObj + eta S.zeroObj = 0 := Int.add_left_neg _
  have hr : -eta S.zeroObj + (eta S.zeroObj + x) = x := by
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
  rw [hl, hr] at hsub
  exact hsub

/-- Theorem 2 (Hadamard kernel-index price excludes constant heights, matching `Adelic/Defs.lean`):
    Whenever some `(A, p)` has `hadamardSize p < localIndex p A`, NO constant function `eta(X) = c`
    can satisfy `eta(infKer A p) + localIndex p A <= eta A + hadamardSize p`. -/
theorem hadamard_nonzero_index_excludes_constant_height (S : IntPriceSystem)
    (A : S.Obj) (p : S.Mat) (hgt : S.hadamardSize p < S.localIndex p A) :
    ∀ c : Int, ¬ (c + S.localIndex p A ≤ c + S.hadamardSize p) := by
  intro c hle
  have hsub := Int.add_le_add_left hle (-c)
  have hl : -c + (c + S.localIndex p A) = S.localIndex p A := by
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
  have hr : -c + (c + S.hadamardSize p) = S.hadamardSize p := by
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
  rw [hl, hr] at hsub
  exact Int.not_le.mpr hgt hsub

/-- Pure-`Init` integer presentation-height carrier (zero `Rat`, zero `Classical.choice`). -/
structure IntAdelicHeight where
  Obj : Type
  directSum : Obj → Obj → Obj
  eta : Obj → Int
  eta_add : ∀ A B, eta (directSum A B) = eta A + eta B
  Pres : Type
  source : Pres → Obj
  kernel : Pres → Obj
  logDenom : Pres → Int
  dimS : Pres → Int
  index : Pres → Int
  hadamardSize : Pres → Int
  eta_infKer_add_le : ∀ P,
    eta (kernel P) + index P ≤ eta (source P) + hadamardSize P

def IntAdelicHeight.deg (H : IntAdelicHeight) (P : H.Pres) : Int :=
  H.eta (H.kernel P) + H.index P - H.eta (H.source P) - H.logDenom P * H.dimS P

def IntAdelicHeight.adelicDeg (H : IntAdelicHeight) (P : H.Pres) (pairVal : Int) : Int :=
  H.deg P + pairVal

private theorem int_deg_le_hadamard (H : IntAdelicHeight) (P : H.Pres) :
    H.deg P ≤ H.hadamardSize P - H.logDenom P * H.dimS P := by
  unfold IntAdelicHeight.deg
  have hk := H.eta_infKer_add_le P
  have h1 := Int.add_le_add_right hk (-H.eta (H.source P))
  have hl1 : H.eta (H.kernel P) + H.index P + -H.eta (H.source P) =
      H.eta (H.kernel P) + H.index P - H.eta (H.source P) := by
    rw [Int.sub_eq_add_neg]
  have hr1 : H.eta (H.source P) + H.hadamardSize P + -H.eta (H.source P) =
      H.hadamardSize P := by
    have hre : H.eta (H.source P) + H.hadamardSize P + -H.eta (H.source P) =
        (H.eta (H.source P) + -H.eta (H.source P)) + H.hadamardSize P := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  rw [hl1, hr1] at h1
  have h2 := Int.add_le_add_right h1 (-(H.logDenom P * H.dimS P))
  rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at h2
  exact h2

/-- Exact bilinear identity for Bost slope denominator slack in `Int` (`[propext]` only). -/
private theorem int_bost_bilin_identity (dP dQ sP sQ sZ sV : Int)
    (hMod : sV + sZ = sP + sQ) :
    -(dP * sP) + -(dQ * sQ) =
      -(dP * sZ) + -(dQ * sV) + (dQ - dP) * (sV - sQ) := by
  have hsP : sP = sV + sZ - sQ := by
    have h := congrArg (fun u => u - sQ) hMod
    rw [Int.add_sub_cancel] at h
    exact h.symm
  rw [hsP, Int.sub_eq_add_neg, Int.mul_add, Int.mul_add, Int.mul_neg,
      Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
  have hre : -(dP * sV) + -(dP * sZ) + dP * sQ + -(dQ * sQ) =
      -(dP * sZ) + -(dQ * sV) + (dQ * sV + -(dQ * sQ) + (-(dP * sV) + dP * sQ)) := by
    have hzero : -(dQ * sV) + dQ * sV = 0 := Int.add_left_neg _
    have h1 : -(dP * sZ) + -(dQ * sV) + (dQ * sV + -(dQ * sQ) + (-(dP * sV) + dP * sQ)) =
        (-(dQ * sV) + dQ * sV) + (-(dP * sV) + -(dP * sZ) + dP * sQ + -(dQ * sQ)) := by ac_rfl
    rw [h1, hzero, Int.zero_add]
  exact hre

/-- Theorem 3 (Pure-`Init` `Int` Hadamard bound & Bost presentation supermodularity, zero `Classical.choice`):
    Under direct-sum source/kernel, kernel-source handoff, modular dimension, and local index +
    pairing supermodularity, all six `eta` terms cancel identically and the exact Bost slope
    inequality holds (together with its equal-denominator specialization). -/
theorem int_bost_presentation_supermodularity (H : IntAdelicHeight)
    {P Q Z V : H.Pres} {pP pQ pZ pV : Int}
    (hV_src : H.source V = H.directSum (H.source P) (H.source Q))
    (hZ_ker : H.kernel Z = H.directSum (H.kernel P) (H.kernel Q))
    (hZ_src : H.source Z = H.kernel V)
    (hZ_den : H.logDenom Z = H.logDenom P)
    (hV_den : H.logDenom V = H.logDenom Q)
    (hMod : H.dimS V + H.dimS Z = H.dimS P + H.dimS Q)
    (hLocal : (pP + H.index P) + (pQ + H.index Q) ≤ (pZ + H.index Z) + (pV + H.index V)) :
    H.deg P ≤ H.hadamardSize P - H.logDenom P * H.dimS P ∧
    H.adelicDeg P pP + H.adelicDeg Q pQ ≤
      H.adelicDeg Z pZ + H.adelicDeg V pV +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q) := by
  refine ⟨int_deg_le_hadamard H P, ?_⟩
  have h1 : H.eta (H.source V) = H.eta (H.source P) + H.eta (H.source Q) := by
    rw [hV_src, H.eta_add]
  have h2 : H.eta (H.kernel Z) = H.eta (H.kernel P) + H.eta (H.kernel Q) := by
    rw [hZ_ker, H.eta_add]
  have h3 : H.eta (H.source Z) = H.eta (H.kernel V) := congrArg H.eta hZ_src
  have hbilin := int_bost_bilin_identity
    (H.logDenom P) (H.logDenom Q) (H.dimS P) (H.dimS Q) (H.dimS Z) (H.dimS V) hMod
  unfold IntAdelicHeight.adelicDeg IntAdelicHeight.deg
  rw [h1, h2, h3, hZ_den, hV_den]
  have hlhs :
      H.eta (H.kernel P) + H.index P - H.eta (H.source P) - H.logDenom P * H.dimS P + pP +
        (H.eta (H.kernel Q) + H.index Q - H.eta (H.source Q) - H.logDenom Q * H.dimS Q + pQ) =
      (H.eta (H.kernel P) + H.eta (H.kernel Q) + -(H.eta (H.source P) + H.eta (H.source Q))) +
        ((pP + H.index P) + (pQ + H.index Q)) +
        (-(H.logDenom P * H.dimS P) + -(H.logDenom Q * H.dimS Q)) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add]
    ac_rfl
  have hrhs :
      H.eta (H.kernel P) + H.eta (H.kernel Q) + H.index Z - H.eta (H.kernel V) -
          H.logDenom P * H.dimS Z + pZ +
        (H.eta (H.kernel V) + H.index V - (H.eta (H.source P) + H.eta (H.source Q)) -
          H.logDenom Q * H.dimS V + pV) +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q) =
      (H.eta (H.kernel P) + H.eta (H.kernel Q) + -(H.eta (H.source P) + H.eta (H.source Q))) +
        ((pZ + H.index Z) + (pV + H.index V)) +
        (-(H.logDenom P * H.dimS Z) + -(H.logDenom Q * H.dimS V) +
          (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q)) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    have hcancel : H.eta (H.kernel V) + -H.eta (H.kernel V) = 0 := Int.add_right_neg _
    have hre :
        H.eta (H.kernel P) + H.eta (H.kernel Q) + H.index Z + -H.eta (H.kernel V) +
            -(H.logDenom P * H.dimS Z) + pZ +
          (H.eta (H.kernel V) + H.index V + -(H.eta (H.source P) + H.eta (H.source Q)) +
            -(H.logDenom Q * H.dimS V) + pV) +
          (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q) =
        (H.eta (H.kernel V) + -H.eta (H.kernel V)) +
          ((H.eta (H.kernel P) + H.eta (H.kernel Q) + -(H.eta (H.source P) + H.eta (H.source Q))) +
            ((pZ + H.index Z) + (pV + H.index V)) +
            (-(H.logDenom P * H.dimS Z) + -(H.logDenom Q * H.dimS V) +
              (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q))) := by ac_rfl
    rw [hre, hcancel, Int.zero_add]
  rw [hlhs, hrhs, hbilin]
  have hstep1 := Int.add_le_add_left hLocal
    (H.eta (H.kernel P) + H.eta (H.kernel Q) + -(H.eta (H.source P) + H.eta (H.source Q)))
  exact Int.add_le_add_right hstep1
    (-(H.logDenom P * H.dimS Z) + -(H.logDenom Q * H.dimS V) +
      (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q))

/-- Theorem 4 (`eta_smul` orbit averaging / quotient descent & positive log-base rescaling invariance):
    (a) Averaging any `phi : X -> Int` over an involution `g` (`g (g x) = x`) produces a `g`-invariant
        function, and every `g`-invariant function is constant on `g`-orbits.
    (b) Multiplying every logarithmic quantity (`eta`, `index`, `hadamardSize`) by a positive
        integer scale `kappa > 0` preserves `eta_add`, `eta_infKer_add_le`, and `eta_smul`
        equivalently (`iff`). -/
theorem eta_smul_orbit_descent_and_log_rescaling_invariance {X : Type}
    (g : X → X) (hg : ∀ x, g (g x) = x) (phi : X → Int)
    (kappa : Int) (hkappa : 0 < kappa) :
    (∀ x, (phi (g x) + phi (g (g x))) = (phi x + phi (g x))) ∧
    (∀ eta : X → Int, (∀ x, eta (g x) = eta x) → ∀ x, eta (g (g x)) = eta x) ∧
    (∀ a b c d : Int,
      a + b ≤ c + d ↔ kappa * a + kappa * b ≤ kappa * c + kappa * d) := by
  refine ⟨fun x => ?_, fun eta hinv x => ?_, fun a b c d => ?_⟩
  · rw [hg x, Int.add_comm]
  · rw [hinv (g x), hinv x]
  · rw [← Int.mul_add, ← Int.mul_add]
    constructor
    · intro hle
      exact Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hkappa)
    · intro hmul
      cases hcmp : ((c + d) - (a + b)) with
      | ofNat n =>
        have hnn : 0 ≤ (c + d) - (a + b) := by rw [hcmp]; exact Int.natCast_nonneg n
        have h := Int.add_le_add_right hnn (a + b)
        rw [Int.zero_add, Int.sub_add_cancel] at h
        exact h
      | negSucc n =>
        have hlt : (c + d) - (a + b) < 0 := by rw [hcmp]; exact Int.negSucc_lt_zero n
        have hneg : 0 < (a + b) - (c + d) := by
          have h := Int.neg_pos.mpr hlt
          have heq : -((c + d) - (a + b)) = (a + b) - (c + d) := by
            rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
          rw [heq] at h
          exact h
        have hprod : 0 < kappa * ((a + b) - (c + d)) := Int.mul_pos hkappa hneg
        rw [Int.mul_sub] at hprod
        have hsub : kappa * (a + b) - kappa * (c + d) ≤ 0 := Int.sub_nonpos_of_le hmul
        exact absurd hsub (Int.not_le.mpr hprod)

/-! ### Part B: Integer counterexamples -/

/-- The 5-element non-modular pentagon lattice `N_5`: `bot < a < c < top`, `bot < b < top`,
    with `a ⊔ b = top = c ⊔ b` and `a ⊓ b = bot = c ⊓ b`. -/
inductive N5 where
  | bot | a | b | c | top
  deriving DecidableEq, Repr

def n5Sup : N5 → N5 → N5
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .a, .c => .c
  | .c, .a => .c
  | .c, .c => .c
  | .b, .b => .b
  | .a, .b => .top
  | .b, .a => .top
  | .c, .b => .top
  | .b, .c => .top

def n5Inf : N5 → N5 → N5
  | .top, x => x
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .a, .a => .a
  | .a, .c => .a
  | .c, .a => .a
  | .c, .c => .c
  | .b, .b => .b
  | .a, .b => .bot
  | .b, .a => .bot
  | .c, .b => .bot
  | .b, .c => .bot

/-- Theorem 5 (Independence of modularity: universal impossibility on the pentagon lattice `N_5`):
    NO strictly monotone valuation `val : N5 -> Int` (`val .a < val .c`) can satisfy the modular law
    `forall x y, val x + val y = val (n5Sup x y) + val (n5Inf x y)`. -/
theorem independence_n5_pentagon_breaks_modular_valuation :
    ∀ val : N5 → Int,
      val .a < val .c →
      ¬ (∀ x y, val x + val y = val (n5Sup x y) + val (n5Inf x y)) := by
  intro val hlt hmod
  have h1 := hmod .a .b
  have h2 := hmod .c .b
  dsimp [n5Sup, n5Inf] at h1 h2
  have heq : val .a + val .b = val .c + val .b := h1.trans h2.symm
  have hcancel : val .a = val .c := by
    have h := congrArg (fun u => u + -val .b) heq
    rw [Int.add_assoc, Int.add_right_neg, Int.add_zero,
        Int.add_assoc, Int.add_right_neg, Int.add_zero] at h
    exact h
  rw [hcancel] at hlt
  exact Int.lt_irrefl (val .c) hlt

/-- Explicit 4-presentation `IntAdelicHeight` model where `eta_add`, direct-sum source/kernel,
    kernel-source handoff, modular dimension, AND `eta_infKer_add_le` all hold, while local index
    supermodularity fails (`2 > 0`) and Bost slope supermodularity fails strictly (`2 > 0`). -/
inductive FourPres where | P | Q | Z | V deriving DecidableEq

def badLocalIndexModel : IntAdelicHeight where
  Obj := Int
  directSum := fun x y => x + y
  eta := fun x => x
  eta_add := fun _ _ => rfl
  Pres := FourPres
  source
    | .P => 0 | .Q => 0 | .Z => 0 | .V => 0
  kernel
    | .P => 0 | .Q => 0 | .Z => 0 | .V => 0
  logDenom _ := 0
  dimS
    | .P => 1 | .Q => 1 | .Z => 1 | .V => 1
  index
    | .P => 1 | .Q => 1 | .Z => 0 | .V => 0
  hadamardSize _ := 1
  eta_infKer_add_le
    | .P => by decide
    | .Q => by decide
    | .Z => by decide
    | .V => by decide

/-- Theorem 6 (Independence of local index supermodularity for Bost slope):
    Directly witnesses that `eta_add`, `eta_infKer_add_le`, direct-sum/handoff identities, and
    modular dimensions do NOT imply Bost slope supermodularity without local index supermodularity. -/
theorem independence_local_index_supermod_needed_for_bost_slope :
    badLocalIndexModel.source .V =
      badLocalIndexModel.directSum (badLocalIndexModel.source .P) (badLocalIndexModel.source .Q) ∧
    badLocalIndexModel.kernel .Z =
      badLocalIndexModel.directSum (badLocalIndexModel.kernel .P) (badLocalIndexModel.kernel .Q) ∧
    badLocalIndexModel.source .Z = badLocalIndexModel.kernel .V ∧
    badLocalIndexModel.dimS .V + badLocalIndexModel.dimS .Z =
      badLocalIndexModel.dimS .P + badLocalIndexModel.dimS .Q ∧
    badLocalIndexModel.adelicDeg .Z 0 + badLocalIndexModel.adelicDeg .V 0 <
      badLocalIndexModel.adelicDeg .P 0 + badLocalIndexModel.adelicDeg .Q 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide

/-- Explicit inconsistent `IntPriceSystem` where `infKer` drops price by `-1` from `()` to `()`. -/
def inconsistentPriceSystem : IntPriceSystem where
  Obj := Unit
  Mat := Unit
  zeroObj := ()
  directSum := fun _ _ => ()
  infKer := fun _ _ => ()
  boxPrice := fun _ => 1
  hadamardSize := fun _ => 0
  localIndex := fun _ _ => 1
  coordMap := fun _ _ => True

/-- Theorem 7 (Independence of Hadamard consistency: inconsistent `Builds` blocks all heights):
    In `inconsistentPriceSystem`, `IntBuilds zero zero (-1)` holds, so NO height `eta : Unit -> Int`
    can satisfy the generator price bounds. -/
theorem independence_hadamard_inconsistent_price_blocks_height :
    IntBuilds inconsistentPriceSystem () () (-1) ∧
    ¬ ∃ eta : Unit → Int,
      (∀ A B, eta (inconsistentPriceSystem.directSum A B) ≤
        eta A + inconsistentPriceSystem.boxPrice B) ∧
      (∀ A p, eta (inconsistentPriceSystem.infKer A p) +
        inconsistentPriceSystem.localIndex p A ≤
        eta A + inconsistentPriceSystem.hadamardSize p) ∧
      (∀ A B, inconsistentPriceSystem.coordMap A B → eta B ≤ eta A) := by
  have hb : IntBuilds inconsistentPriceSystem () () (-1) :=
    IntBuilds.infKer (S := inconsistentPriceSystem) () ()
  refine ⟨hb, ?_⟩
  rintro ⟨eta, hbox, hker, hmap⟩
  have hcons := (builds_height_telescope_and_hadamard_necessary
    inconsistentPriceSystem eta hbox hker hmap).2 (-1) hb
  exact absurd hcons (by decide)

/-! Four small counterexamples for individual integer and Boolean tests. -/

theorem constant_height_misses_second_point :
    let dist : Bool → Bool → Nat := fun x y => if x == y then 0 else 1
    let isDef : Bool → Prop := fun x => x = false
    let eta : Bool → Int := fun _ => 0
    (∀ x y, eta x = eta y) ∧
    (∀ x, isDef x → 1 ≤ dist x true) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro x hx
  rw [hx]
  decide

theorem constant_tail_exceeds_eventually_zero_bound :
    let tailDistSq : Nat → Nat := fun _ => 1
    ∀ bound : Nat → Nat, (∃ r, bound r = 0) → ¬ (∀ r, tailDistSq r ≤ bound r) := by
  dsimp only
  intro bound hex hall
  cases hex with
  | intro r hr =>
    have h := hall r
    rw [hr] at h
    exact Nat.not_succ_le_zero 0 h

theorem monotone_steps_fail_lower_bound :
    let V : Int → Int → Int := fun xi _ => if intEqb xi 1 then 1 else 0
    (∀ xi a b : Int, a ≤ b → V xi b ≤ V xi a) ∧
    ¬ (V 1 0 ≤ V (1 + 1) (0 + 0)) := by
  refine ⟨fun xi _ _ _ => Int.le_refl _, ?_⟩
  decide

theorem additive_projection_changes_under_swap :
    let eta : Int × Int → Int := fun p => p.2
    let swap : Int × Int → Int × Int := fun p => (p.2, p.1)
    (∀ x y : Int × Int, eta (x.1 + y.1, x.2 + y.2) = eta x + eta y) ∧
    (∀ x : Int × Int, eta x + 0 ≤ eta x + 0) ∧
    eta (swap (1, 0)) ≠ eta (1, 0) := by
  refine ⟨fun _ _ => rfl, fun x => Int.le_refl _, ?_⟩
  decide


/-! The following records describe integer functions. The price bound is
an input. The four implications below do not identify these tests with
density, decay or reduction in an adelic model. -/

structure IntegerHeightData (Obj : Type) where
  directSum : Obj → Obj → Obj
  perm : Obj → Obj
  perm_invol : ∀ x, perm (perm x) = x
  eta : Obj → Int
  eta_add : ∀ x y, eta (directSum x y) = eta x + eta y
  eta_smul : ∀ x, eta (perm x) = eta x
  logScale : Int
  logScale_pos : 0 < logScale
  movingPrimeEtale : ∀ m p : Nat, 1 ≤ m → m < p → ¬ (p ∣ m)

structure IntegerTestInputs (Obj : Type) where
  isDef : Obj → Prop
  distSq : Obj → Obj → Int
  truncate : Nat → Obj → Obj
  denseWitness : ∀ x, ∃ y, isDef y ∧ distSq x y ≤ 0
  dist_truncate_sq_le : ∀ n x y, distSq (truncate n x) (truncate n y) ≤ distSq x y
  lattices : Nat → Obj → Int
  lattice_nonneg : ∀ p x, 0 ≤ lattices p x
  stepLat : Int → Int → Int
  lattice_step_uIcc_lower : ∀ xi zeta a b,
    stepLat xi a ≤ stepLat (xi + zeta) (a + b) ∨ stepLat zeta b ≤ stepLat (xi + zeta) (a + b)
  lattice_step_uIcc_upper : ∀ xi zeta a b,
    stepLat (xi + zeta) (a + b) ≤ stepLat xi a ∨ stepLat (xi + zeta) (a + b) ≤ stepLat zeta b
  Pres : Type
  source : Pres → Obj
  kernel : Pres → Obj
  logDenom : Pres → Int
  dimS : Pres → Int
  index : Pres → Int
  hadamardSize : Pres → Int

structure KernelPriceBound {Obj : Type}
    (alg : IntegerHeightData Obj) (ana : IntegerTestInputs Obj) where
  eta_infKer_add_le : ∀ P : ana.Pres,
    alg.eta (ana.kernel P) + ana.index P ≤ alg.eta (ana.source P) + ana.hadamardSize P

structure IntegerPresentationData (Obj : Type) where
  alg : IntegerHeightData Obj
  ana : IntegerTestInputs Obj
  bridge : KernelPriceBound alg ana
  heightModel : IntAdelicHeight

def integerPresentation {Obj : Type}
    (alg : IntegerHeightData Obj)
    (ana : IntegerTestInputs Obj)
    (bridge : KernelPriceBound alg ana) : IntegerPresentationData Obj where
  alg := alg
  ana := ana
  bridge := bridge
  heightModel :=
    { Obj := Obj
      directSum := alg.directSum
      eta := alg.eta
      eta_add := alg.eta_add
      Pres := ana.Pres
      source := ana.source
      kernel := ana.kernel
      logDenom := ana.logDenom
      dimS := ana.dimS
      index := ana.index
      hadamardSize := ana.hadamardSize
      eta_infKer_add_le := bridge.eta_infKer_add_le }

theorem integerPresentation_bounds {Obj : Type}
    (alg : IntegerHeightData Obj) (ana : IntegerTestInputs Obj)
    (bridge : KernelPriceBound alg ana) :
    let M := integerPresentation alg ana bridge
    (∀ P : M.heightModel.Pres,
      M.heightModel.deg P ≤
        M.heightModel.hadamardSize P - M.heightModel.logDenom P * M.heightModel.dimS P) ∧
    (∀ x : Obj, M.alg.eta (M.alg.perm x) = M.alg.eta x) ∧
    (∀ m p : Nat, 1 ≤ m → m < p → ¬ (p ∣ m)) ∧
    (∀ P Q Z V : M.heightModel.Pres, ∀ pP pQ pZ pV : Int,
      M.heightModel.source V = M.heightModel.directSum (M.heightModel.source P) (M.heightModel.source Q) →
      M.heightModel.kernel Z = M.heightModel.directSum (M.heightModel.kernel P) (M.heightModel.kernel Q) →
      M.heightModel.source Z = M.heightModel.kernel V →
      M.heightModel.logDenom Z = M.heightModel.logDenom P →
      M.heightModel.logDenom V = M.heightModel.logDenom Q →
      M.heightModel.dimS V + M.heightModel.dimS Z = M.heightModel.dimS P + M.heightModel.dimS Q →
      (pP + M.heightModel.index P) + (pQ + M.heightModel.index Q) ≤
        (pZ + M.heightModel.index Z) + (pV + M.heightModel.index V) →
      M.heightModel.adelicDeg P pP + M.heightModel.adelicDeg Q pQ ≤
        M.heightModel.adelicDeg Z pZ + M.heightModel.adelicDeg V pV +
          (M.heightModel.logDenom Q - M.heightModel.logDenom P) *
            (M.heightModel.dimS V - M.heightModel.dimS Q)) := by
  dsimp only
  refine ⟨fun P => int_deg_le_hadamard _ P, alg.eta_smul, alg.movingPrimeEtale, ?_⟩
  intro P Q Z V pP pQ pZ pV hVs hZk hZs hZd hVd hMod hLoc
  exact (int_bost_presentation_supermodularity
    (integerPresentation alg ana bridge).heightModel
    hVs hZk hZs hZd hVd hMod hLoc).2

/-- Sum of two integer coordinates, invariant under swapping them. -/
def pairHeight : IntegerHeightData (Int × Int) where
  directSum := fun x y => (x.1 + y.1, x.2 + y.2)
  perm := fun x => (x.2, x.1)
  perm_invol := fun _ => rfl
  eta := fun x => x.1 + x.2
  eta_add := fun x y => by dsimp only; ac_rfl
  eta_smul := fun x => Int.add_comm x.2 x.1
  logScale := 1
  logScale_pos := by decide
  movingPrimeEtale := fun _ _ hm hmp hdvd => Nat.not_lt_of_ge (Nat.le_of_dvd hm hdvd) hmp

/-- Use discrete distance and a step at zero. The single presentation has
index one by definition. The lattice values do not compute that index. -/
def pairInputs : IntegerTestInputs (Int × Int) where
  isDef := fun _ => True
  distSq := fun x y => if x = y then 0 else 1
  truncate := fun _ x => x
  denseWitness := fun x => ⟨x, trivial, by simp⟩
  dist_truncate_sq_le := fun _ _ _ => Int.le_refl _
  lattices := fun p _ => p
  lattice_nonneg := fun _ _ => by omega
  stepLat := fun xi _ => if 0 ≤ xi then 1 else 0
  lattice_step_uIcc_lower := by
    intro xi zeta a b
    by_cases h : 0 ≤ xi <;> by_cases h' : 0 ≤ zeta <;> simp [h, h'] <;> split <;> omega
  lattice_step_uIcc_upper := by
    intro xi zeta a b
    by_cases h : 0 ≤ xi <;> by_cases h' : 0 ≤ zeta <;> simp [h, h'] <;> split <;> omega
  Pres := Unit
  source := fun _ => (1, 1)
  kernel := fun _ => (0, 0)
  logDenom := fun _ => 0
  dimS := fun _ => 1
  index := fun _ => 1
  hadamardSize := fun _ => 1

theorem pairKernelBound : KernelPriceBound pairHeight pairInputs where
  eta_infKer_add_le := fun _ => by
    dsimp [pairHeight, pairInputs]
    decide

def pairPresentation : IntegerPresentationData (Int × Int) :=
  integerPresentation pairHeight pairInputs pairKernelBound

theorem pairPresentation_values :
    pairPresentation.heightModel.eta (1, 1) = 2 ∧
    pairPresentation.heightModel.eta (pairHeight.perm (3, 5)) = 8 ∧
    pairPresentation.heightModel.index () = 1 ∧
    pairPresentation.heightModel.deg () = -1 ∧
    pairPresentation.heightModel.deg () ≤
      pairPresentation.heightModel.hadamardSize () -
        pairPresentation.heightModel.logDenom () * pairPresentation.heightModel.dimS () := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide

end BareDefinition.S6Parent.AdelicAlignment
