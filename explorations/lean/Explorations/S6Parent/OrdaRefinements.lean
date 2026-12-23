import Explorations.S6Parent.TriadIndependence

/-!
# Technical Refinements: True 7-of-8 AdelicModel Independence, Thresholded Ledgers,
# Dynamical `Z[P, Q]` Ring Sign, `delta`-Integrality, StableLevel Harmonic Cap, and 4th-Pillar Rate

Pure-`Init` (zero-Mathlib, zero-`Classical.choice`, zero-`Quot.sound`) formalization tightening
four structural seams across the parent carrier:

1. **True 7-of-8 Model-Theoretic Independence for `AdelicModel`:**
   Constructs a unified 8-law carrier `AdelicCarrierBase` with a genuine non-identity clamping
   truncation (`clampInt`) and exact cleared-denominator exponential self-truncation
   `distSq x (truncate r x) * 2^r <= 2^(normSq x + 1)`. Proves a baseline model `mFull` satisfies
   all 8 laws simultaneously, and for EVERY single law (`Law1` through `Law8`) exhibits an explicit
   counterexample model obeying ALL OTHER SEVEN laws while violating ONLY the targeted law.
2. **Thresholded `affineSlopeOneLedger` Domain Guard & Self-Truncation Distinction:**
   Proves that applying the affine slope-1 inequality unconditionally across all `l : Nat` at
   fixed `(h, rad)` forces `h <= rad`. Introduces `ThresholdedAmplificationLedger` gated by
   `threshold m <= height m` (mirroring `FormBounds.threshold`), proving the squeeze on active
   levels and exhibiting a concrete positive-residual (`h > rad`) realization. Explicitly separates
   non-expansive maps from exponential self-truncation via a translation counterexample.
3. **Dynamical Ring-Element Sign `R = Z[P, Q]` (`GL_2` Adams) & `delta`-Integrality Third Filter:**
   Proves the full universal composition identity `lucasV (lucasV P Q n) (Q ^ n) m = lucasV P Q (m * n)`
   and commutativity `psiGL2 m (psiGL2 n (P, Q)) = psiGL2 n (psiGL2 m (P, Q))` for ALL `P, Q : Int`
   and ALL `m, n : Nat`, preservation of `Q^2 = 1`, unitality on `(2, 1)`, dynamical fibre shift
   `Q = -1 -> +1` under `psi^2` versus frozen `Q = -1` failure (`18 != 36`), exact universal ring-level
   Borger `delta_p(P, Q)` identities for `p = 2, 3, 5, 7`, and the `delta`-integrality third filter
   eliminating `Z[C_4]` `FLIP_TWISTED_ADAMS`.
4. **Zero-Mathlib `StableLevel` Superadditivity, Dyadic Harmonic Cap, `r`-Price Coupling, & 4th Pillar:**
   Proves Witt-multiplication superadditivity `p^j * lvl i + p^i * lvl j <= lvl (i + j)` forces
   index superadditivity `kappa i + kappa j <= kappa (i + j)` and linear floor `j * kappa 1 <= kappa j`,
   with minimal level `j * p^j` and explicit `lvl 1 = 0` step-function escape witness; proves the
   cleared-denominator dyadic harmonic cap `sum_{j=1}^{2^L - 1} c_j <= L * M`; proves `48*(t + 2) < r`
   from the certificate slope inequality (forcing linear-in-`t` prime growth for `p > r`); and proves
   model-theoretically that `I_nondeg + III` does NOT determine the 4th rate datum `IV_rate`.
-/

namespace BareDefinition.S6Parent.OrdaRefinements

open BareDefinition.S6Parent.Amplification
open BareDefinition.S6Parent.P3Join
open BareDefinition.S6Parent.TowerObstruction
open BareDefinition.S6Parent.AdamsSurvival
open BareDefinition.S6Parent.TriadIndependence

/-! ### 1. True 7-of-8 Model-Theoretic Independence for `AdelicModel` -/

/-- Genuine non-identity integer clamping to `[-r, r]`. -/
def clampInt (r : Nat) : Int → Int
  | Int.ofNat n => Int.ofNat (if n ≤ r then n else r)
  | Int.negSucc n => if n + 1 ≤ r then Int.negSucc n else -((r : Nat) : Int)

private theorem nat_sq_le_pow2_succ (k : Nat) : k * k ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ j ih =>
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have hpow : 2 ^ (m + 4 + 1 + 1) = 2 ^ (m + 4 + 1) + 2 ^ (m + 4 + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow]
      have hstep : (m + 5) * (m + 5) ≤ (m + 4) * (m + 4) + (m + 4) * (m + 4) := by
        have h1 : (m + 5) * (m + 5) = (m + 4) * (m + 4) + (2 * (m + 4) + 1) := by
          have heq : m + 5 = (m + 4) + 1 := rfl
          rw [heq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.two_mul]
          ac_rfl
        rw [h1]
        apply Nat.add_le_add_left
        have h3 : 3 ≤ m + 4 := Nat.le_trans (by decide : 3 ≤ 4) (Nat.le_add_left 4 m)
        have h1le : 1 ≤ m + 4 := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_add_left 4 m)
        have hm := Nat.mul_le_mul_right (m + 4) h3
        have h3eq : 3 * (m + 4) = 2 * (m + 4) + (m + 4) := by
          rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
        rw [h3eq] at hm
        exact Nat.le_trans (Nat.add_le_add_left h1le (2 * (m + 4))) hm
      exact Nat.le_trans hstep (Nat.add_le_add ih ih)

private theorem int_two_pow_eq (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) :=
  (Int.natCast_pow 2 n).symm

private theorem clampInt_tail_bound (r : Nat) (x : Int) :
    (x - clampInt r x) * (x - clampInt r x) * (2 : Int) ^ r ≤ (2 : Int) ^ (x.natAbs + 1) := by
  cases x with
  | ofNat n =>
    dsimp [clampInt, Int.natAbs]
    cases hle : decide (n ≤ r) with
    | true =>
      have hnr : n ≤ r := of_decide_eq_true hle
      rw [ite_eq_left hnr, Int.sub_self, Int.mul_zero, Int.zero_mul, int_two_pow_eq]
      exact Int.natCast_nonneg _
    | false =>
      have hgt : r < n := Nat.lt_of_not_le (of_decide_eq_false hle)
      rw [ite_eq_right (of_decide_eq_false hle)]
      have hsub : ((n : Int) - (r : Int)) = ((n - r : Nat) : Int) :=
        (Int.ofNat_sub (Nat.le_of_lt hgt)).symm
      rw [hsub, int_two_pow_eq r, int_two_pow_eq (n + 1)]
      have hcast : ((n - r : Nat) : Int) * ((n - r : Nat) : Int) * ((2 ^ r : Nat) : Int) =
          (((n - r) * (n - r) * 2 ^ r : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]
      rw [hcast]
      apply Int.ofNat_le.mpr
      have hsq := nat_sq_le_pow2_succ (n - r)
      have hm := Nat.mul_le_mul_right (2 ^ r) hsq
      have hexp : 2 ^ (n - r + 1) * 2 ^ r = 2 ^ (n + 1) := by
        rw [← Nat.pow_add]
        congr 1
        have hadd : (n - r) + r = n := Nat.sub_add_cancel (Nat.le_of_lt hgt)
        have hre : n - r + 1 + r = (n - r + r) + 1 := by ac_rfl
        rw [hre, hadd]
      rw [hexp] at hm
      exact hm
  | negSucc n =>
    dsimp [clampInt, Int.natAbs]
    cases hle : decide (n + 1 ≤ r) with
    | true =>
      have hnr : n + 1 ≤ r := of_decide_eq_true hle
      rw [ite_eq_left hnr, Int.sub_self, Int.mul_zero, Int.zero_mul, int_two_pow_eq]
      exact Int.natCast_nonneg _
    | false =>
      have hgt : r < n + 1 := Nat.lt_of_not_le (of_decide_eq_false hle)
      rw [ite_eq_right (of_decide_eq_false hle)]
      have hsub : Int.negSucc n - -((r : Nat) : Int) = -(((n + 1 - r : Nat) : Int)) := by
        have hns : Int.negSucc n = -(((n + 1 : Nat) : Int)) := rfl
        rw [hns, Int.sub_eq_add_neg, Int.neg_neg]
        have h1 : (((n + 1 : Nat) : Int) - (r : Int)) = ((n + 1 - r : Nat) : Int) :=
          (Int.ofNat_sub (Nat.le_of_lt hgt)).symm
        rw [← h1, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm]
      rw [hsub, Int.neg_mul_neg, int_two_pow_eq r, int_two_pow_eq (n + 1 + 1)]
      have hcast : ((n + 1 - r : Nat) : Int) * ((n + 1 - r : Nat) : Int) * ((2 ^ r : Nat) : Int) =
          (((n + 1 - r) * (n + 1 - r) * 2 ^ r : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]
      rw [hcast]
      apply Int.ofNat_le.mpr
      have hsq := nat_sq_le_pow2_succ (n + 1 - r)
      have hm := Nat.mul_le_mul_right (2 ^ r) hsq
      have hexp : 2 ^ (n + 1 - r + 1) * 2 ^ r = 2 ^ (n + 1 + 1) := by
        rw [← Nat.pow_add]
        congr 1
        have hadd : (n + 1 - r) + r = n + 1 := Nat.sub_add_cancel (Nat.le_of_lt hgt)
        have hre : n + 1 - r + 1 + r = (n + 1 - r + r) + 1 := by ac_rfl
        rw [hre, hadd]
      rw [hexp] at hm
      exact hm

/-- Raw 8-field adelic carrier skeleton (no laws assumed yet), enabling true 7-of-8
    model-theoretic independence proofs across all 8 fields of upstream `AdelicModel`. -/
structure AdelicCarrierBase where
  Obj : Type
  directSum : Obj → Obj → Obj
  perm : Obj → Obj
  isDef : Obj → Prop
  distSq : Obj → Obj → Int
  normSq : Obj → Nat
  truncate : Nat → Obj → Obj
  lattices : Nat → Obj → Int
  stepLat : Int → Int → Int
  eta : Obj → Int
  Pres : Type
  source : Pres → Obj
  kernel : Pres → Obj
  index : Pres → Int
  hadamardSize : Pres → Int

/-- The 8 explicit propositional laws matching the 8 fields of upstream `AdelicModel`. -/
def Law1_Dense (M : AdelicCarrierBase) : Prop :=
  ∀ x : M.Obj, ∃ y : M.Obj, M.isDef y ∧ M.distSq x y = 0

def Law2_ThinTails (M : AdelicCarrierBase) : Prop :=
  ∀ (x : M.Obj) (r : Nat),
    M.distSq x (M.truncate r x) * (2 : Int) ^ r ≤ (2 : Int) ^ (M.normSq x + 1)

def Law3_Lattices (M : AdelicCarrierBase) : Prop :=
  ∀ (p : Nat) (x : M.Obj), 0 ≤ M.lattices p x

def Law4_StepUIcc (M : AdelicCarrierBase) : Prop :=
  ∀ xi zeta a b : Int,
    (M.stepLat xi a ≤ M.stepLat (xi + zeta) (a + b) ∨
      M.stepLat zeta b ≤ M.stepLat (xi + zeta) (a + b)) ∧
    (M.stepLat (xi + zeta) (a + b) ≤ M.stepLat xi a ∨
      M.stepLat (xi + zeta) (a + b) ≤ M.stepLat zeta b)

def Law5_EtaNonconst (M : AdelicCarrierBase) : Prop :=
  ∃ x y : M.Obj, M.eta x ≠ M.eta y

def Law6_EtaAdd (M : AdelicCarrierBase) : Prop :=
  ∀ x y : M.Obj, M.eta (M.directSum x y) = M.eta x + M.eta y

def Law7_EtaInfKer (M : AdelicCarrierBase) : Prop :=
  ∀ P : M.Pres, M.eta (M.kernel P) + M.index P ≤ M.eta (M.source P) + M.hadamardSize P

def Law8_EtaSmul (M : AdelicCarrierBase) : Prop :=
  ∀ x : M.Obj, M.eta (M.perm x) = M.eta x

/-- Full baseline model on `Int × Int` with genuine non-identity clamping truncation `clampInt`. -/
def mFull : AdelicCarrierBase where
  Obj := Int × Int
  directSum := fun x y => (x.1 + y.1, x.2 + y.2)
  perm := fun x => (x.2, x.1)
  isDef := fun _ => True
  distSq := fun x y => (x.1 - y.1) * (x.1 - y.1) + (x.2 - y.2) * (x.2 - y.2)
  normSq := fun x => x.1.natAbs + x.2.natAbs + 1
  truncate := fun r x => (clampInt r x.1, clampInt r x.2)
  lattices := fun _ _ => 0
  stepLat := fun _ _ => 0
  eta := fun x => x.1 + x.2
  Pres := Unit
  source := fun _ => (1, 1)
  kernel := fun _ => (0, 0)
  index := fun _ => 1
  hadamardSize := fun _ => 1

private theorem mFull_law1 : Law1_Dense mFull := fun x =>
  ⟨x, trivial, by dsimp [mFull]; rw [Int.sub_self, Int.sub_self]; rfl⟩

private theorem mFull_law2 : Law2_ThinTails mFull := by
  intro x r
  cases x with
  | mk a b =>
    dsimp [mFull]
    rw [Int.add_mul]
    have h1 := clampInt_tail_bound r a
    have h2 := clampInt_tail_bound r b
    have hp1 : (2 : Int) ^ (a.natAbs + 1) ≤ (2 : Int) ^ (a.natAbs + b.natAbs + 1) := by
      rw [int_two_pow_eq, int_two_pow_eq]
      apply Int.ofNat_le.mpr
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have hre : a.natAbs + b.natAbs + 1 = (a.natAbs + 1) + b.natAbs := by ac_rfl
      rw [hre]
      exact Nat.le_add_right _ _
    have hp2 : (2 : Int) ^ (b.natAbs + 1) ≤ (2 : Int) ^ (a.natAbs + b.natAbs + 1) := by
      rw [int_two_pow_eq, int_two_pow_eq]
      apply Int.ofNat_le.mpr
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have hre : a.natAbs + b.natAbs + 1 = (b.natAbs + 1) + a.natAbs := by ac_rfl
      rw [hre]
      exact Nat.le_add_right _ _
    have hsum := Int.add_le_add (Int.le_trans h1 hp1) (Int.le_trans h2 hp2)
    have hpow2 : (2 : Int) ^ (a.natAbs + b.natAbs + 1) + (2 : Int) ^ (a.natAbs + b.natAbs + 1) =
        (2 : Int) ^ (a.natAbs + b.natAbs + 1 + 1) := by
      rw [int_two_pow_eq, int_two_pow_eq, ← Int.natCast_add]
      apply congrArg Int.ofNat
      rw [← Nat.mul_two, ← Nat.pow_succ]
    rw [hpow2] at hsum
    exact hsum

private theorem mFull_law3 : Law3_Lattices mFull := fun _ _ => Int.le_refl 0
private theorem mFull_law4 : Law4_StepUIcc mFull :=
  fun _ _ _ _ => ⟨Or.inl (Int.le_refl 0), Or.inl (Int.le_refl 0)⟩
private theorem mFull_law5 : Law5_EtaNonconst mFull := ⟨(0, 0), (1, 0), by decide⟩
private theorem mFull_law6 : Law6_EtaAdd mFull := fun _ _ => by dsimp [mFull]; ac_rfl
private theorem mFull_law7 : Law7_EtaInfKer mFull := fun _ => by dsimp [mFull]; decide
private theorem mFull_law8 : Law8_EtaSmul mFull := fun x => Int.add_comm x.2 x.1

/-- Theorem 1 (Baseline 8-of-8 model with genuine non-identity clamping truncation):
    `mFull` satisfies ALL 8 upstream `AdelicModel` laws simultaneously while `truncate 0 (3, 0) != (3, 0)`. -/
theorem mFull_satisfies_all_eight_adelic_laws :
    Law1_Dense mFull ∧ Law2_ThinTails mFull ∧ Law3_Lattices mFull ∧ Law4_StepUIcc mFull ∧
    Law5_EtaNonconst mFull ∧ Law6_EtaAdd mFull ∧ Law7_EtaInfKer mFull ∧ Law8_EtaSmul mFull ∧
    mFull.truncate 0 (3, 0) ≠ (3, 0) :=
  ⟨mFull_law1, mFull_law2, mFull_law3, mFull_law4,
   mFull_law5, mFull_law6, mFull_law7, mFull_law8, fun h => by cases h⟩

/-- Single-field mutated models for true 7-of-8 independence of EVERY field. -/
def mNoDense : AdelicCarrierBase := { mFull with isDef := fun x => x = (0, 0) }
def mNoThinTails : AdelicCarrierBase :=
  { mFull with normSq := fun _ => 0, truncate := fun _ _ => (0, 0) }
def mNoLattices : AdelicCarrierBase := { mFull with lattices := fun _ _ => -1 }
def mNoStepUIcc : AdelicCarrierBase :=
  { mFull with stepLat := fun xi _ => if intEqb xi 1 then 1 else 0 }
def mNoEtaNonconst : AdelicCarrierBase :=
  { mFull with eta := fun _ => 0, index := fun _ => 0 }
def mNoEtaAdd : AdelicCarrierBase := { mFull with eta := fun x => x.1 + x.2 + 1 }
def mNoEtaInfKer : AdelicCarrierBase := { mFull with index := fun _ => 4 }
def mNoEtaSmul : AdelicCarrierBase := { mFull with eta := fun x => x.2 }

/-- Theorem 2 (True 7-of-8 independence for `Law1_Dense` and `Law2_ThinTails`):
    `mNoDense` obeys fields 2..8 while violating `Law1_Dense`; `mNoThinTails` obeys fields 1, 3..8 while violating `Law2_ThinTails`. -/
theorem true_7of8_independence_dense_and_thin_tails :
    (¬ Law1_Dense mNoDense ∧ Law2_ThinTails mNoDense ∧ Law3_Lattices mNoDense ∧
      Law4_StepUIcc mNoDense ∧ Law5_EtaNonconst mNoDense ∧ Law6_EtaAdd mNoDense ∧
      Law7_EtaInfKer mNoDense ∧ Law8_EtaSmul mNoDense) ∧
    (Law1_Dense mNoThinTails ∧ ¬ Law2_ThinTails mNoThinTails ∧ Law3_Lattices mNoThinTails ∧
      Law4_StepUIcc mNoThinTails ∧ Law5_EtaNonconst mNoThinTails ∧ Law6_EtaAdd mNoThinTails ∧
      Law7_EtaInfKer mNoThinTails ∧ Law8_EtaSmul mNoThinTails) := by
  refine ⟨⟨?_, mFull_law2, mFull_law3, mFull_law4, mFull_law5, mFull_law6, mFull_law7, mFull_law8⟩,
          ⟨mFull_law1, ?_, mFull_law3, mFull_law4, mFull_law5, mFull_law6, mFull_law7, mFull_law8⟩⟩
  · intro hd
    cases hd (1, 0) with
    | intro y hy =>
      rcases hy with ⟨hy0, hdist⟩
      rw [hy0] at hdist
      exact absurd hdist (by decide)
  · intro ht
    have hbad := ht (3, 0) 1
    exact absurd hbad (by decide)

/-- Theorem 3 (True 7-of-8 independence for `Law3_Lattices` and `Law4_StepUIcc`):
    `mNoLattices` obeys fields 1, 2, 4..8 while violating `Law3_Lattices`; `mNoStepUIcc` obeys fields 1..3, 5..8 while violating `Law4_StepUIcc`. -/
theorem true_7of8_independence_lattices_and_uIcc :
    (Law1_Dense mNoLattices ∧ Law2_ThinTails mNoLattices ∧ ¬ Law3_Lattices mNoLattices ∧
      Law4_StepUIcc mNoLattices ∧ Law5_EtaNonconst mNoLattices ∧ Law6_EtaAdd mNoLattices ∧
      Law7_EtaInfKer mNoLattices ∧ Law8_EtaSmul mNoLattices) ∧
    (Law1_Dense mNoStepUIcc ∧ Law2_ThinTails mNoStepUIcc ∧ Law3_Lattices mNoStepUIcc ∧
      ¬ Law4_StepUIcc mNoStepUIcc ∧ Law5_EtaNonconst mNoStepUIcc ∧ Law6_EtaAdd mNoStepUIcc ∧
      Law7_EtaInfKer mNoStepUIcc ∧ Law8_EtaSmul mNoStepUIcc) := by
  refine ⟨⟨mFull_law1, mFull_law2, ?_, mFull_law4, mFull_law5, mFull_law6, mFull_law7, mFull_law8⟩,
          ⟨mFull_law1, mFull_law2, mFull_law3, ?_, mFull_law5, mFull_law6, mFull_law7, mFull_law8⟩⟩
  · intro hl
    exact absurd (hl 0 (0, 0)) (by decide)
  · intro hu
    have hbad := (hu 1 1 0 0).1
    cases hbad with
    | inl h => exact absurd h (by decide)
    | inr h => exact absurd h (by decide)

/-- Theorem 4 (True 7-of-8 independence for `Law5_EtaNonconst` and `Law6_EtaAdd`):
    `mNoEtaNonconst` obeys fields 1..4, 6..8 while violating `Law5_EtaNonconst`; `mNoEtaAdd` obeys fields 1..5, 7, 8 while violating `Law6_EtaAdd`. -/
theorem true_7of8_independence_eta_nonconst_and_eta_add :
    (Law1_Dense mNoEtaNonconst ∧ Law2_ThinTails mNoEtaNonconst ∧ Law3_Lattices mNoEtaNonconst ∧
      Law4_StepUIcc mNoEtaNonconst ∧ ¬ Law5_EtaNonconst mNoEtaNonconst ∧ Law6_EtaAdd mNoEtaNonconst ∧
      Law7_EtaInfKer mNoEtaNonconst ∧ Law8_EtaSmul mNoEtaNonconst) ∧
    (Law1_Dense mNoEtaAdd ∧ Law2_ThinTails mNoEtaAdd ∧ Law3_Lattices mNoEtaAdd ∧
      Law4_StepUIcc mNoEtaAdd ∧ Law5_EtaNonconst mNoEtaAdd ∧ ¬ Law6_EtaAdd mNoEtaAdd ∧
      Law7_EtaInfKer mNoEtaAdd ∧ Law8_EtaSmul mNoEtaAdd) := by
  refine ⟨⟨mFull_law1, mFull_law2, mFull_law3, mFull_law4, ?_, fun _ _ => rfl,
           fun _ => by dsimp [mNoEtaNonconst, mFull]; decide, fun _ => rfl⟩,
          ⟨mFull_law1, mFull_law2, mFull_law3, mFull_law4, ⟨(0, 0), (1, 0), by decide⟩, ?_,
           fun _ => by dsimp [mNoEtaAdd, mFull]; decide,
           fun x => by dsimp [mNoEtaAdd, mFull]; rw [Int.add_comm x.2 x.1]⟩⟩
  · rintro ⟨x, y, hne⟩
    exact hne rfl
  · intro hadd
    have hbad := hadd (0, 0) (0, 0)
    exact absurd hbad (by decide)

/-- Theorem 5 (True 7-of-8 independence for `Law7_EtaInfKer` and `Law8_EtaSmul`):
    `mNoEtaInfKer` obeys fields 1..6, 8 while violating `Law7_EtaInfKer`; `mNoEtaSmul` obeys fields 1..7 while violating `Law8_EtaSmul`. -/
theorem true_7of8_independence_eta_infKer_and_eta_smul :
    (Law1_Dense mNoEtaInfKer ∧ Law2_ThinTails mNoEtaInfKer ∧ Law3_Lattices mNoEtaInfKer ∧
      Law4_StepUIcc mNoEtaInfKer ∧ Law5_EtaNonconst mNoEtaInfKer ∧ Law6_EtaAdd mNoEtaInfKer ∧
      ¬ Law7_EtaInfKer mNoEtaInfKer ∧ Law8_EtaSmul mNoEtaInfKer) ∧
    (Law1_Dense mNoEtaSmul ∧ Law2_ThinTails mNoEtaSmul ∧ Law3_Lattices mNoEtaSmul ∧
      Law4_StepUIcc mNoEtaSmul ∧ Law5_EtaNonconst mNoEtaSmul ∧ Law6_EtaAdd mNoEtaSmul ∧
      Law7_EtaInfKer mNoEtaSmul ∧ ¬ Law8_EtaSmul mNoEtaSmul) := by
  refine ⟨⟨mFull_law1, mFull_law2, mFull_law3, mFull_law4, mFull_law5, mFull_law6, ?_, mFull_law8⟩,
          ⟨mFull_law1, mFull_law2, mFull_law3, mFull_law4, ⟨(0, 0), (0, 1), by decide⟩,
           fun _ _ => rfl, fun _ => by dsimp [mNoEtaSmul, mFull]; decide, ?_⟩⟩
  · intro hk
    exact absurd (hk ()) (by decide)
  · intro hs
    exact absurd (hs (1, 0)) (by decide)

/-! ### 2. Thresholded `affineSlopeOneLedger` Domain Guard & Self-Truncation Distinction -/

/-- Theorem 6 (Unthresholded affine `SlopeOne` hypothesis forces `h <= rad`):
    Confirms directly that requiring `512*(l + 3)*(h - rad) <= 2996*h` for EVERY `l : Nat`
    simultaneously at fixed `0 <= h` forces `h <= rad` (evaluating at `l = 6 * h.natAbs`). -/
theorem unthresholded_affine_ledger_forces_h_le_rad (h rad : Int) (hh : 0 ≤ h)
    (hall : ∀ l : Nat, (512 * ((l + 3 : Nat) : Int)) * (h - rad) ≤ 2996 * h) :
    h ≤ rad := by
  cases hdiff : (h - rad) with
  | negSucc n =>
    have hle : h - rad ≤ 0 := by rw [hdiff]; exact Int.le_of_lt (Int.negSucc_lt_zero n)
    exact Int.le_of_sub_nonpos hle
  | ofNat d =>
    cases d with
    | zero =>
      have hle : h - rad ≤ 0 := by rw [hdiff]; exact Int.le_refl 0
      exact Int.le_of_sub_nonpos hle
    | succ d' =>
      have hge1 : (1 : Int) ≤ h - rad := by
        rw [hdiff]
        exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le d'))
      let l0 : Nat := 6 * h.natAbs
      have hinst := hall l0
      have hsc_pos : (0 : Int) ≤ 512 * ((l0 + 3 : Nat) : Int) :=
        Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
      have h1 := Int.mul_le_mul_of_nonneg_left hge1 hsc_pos
      rw [Int.mul_one] at h1
      have hle2 := Int.le_trans h1 hinst
      have hh_eq : (h.natAbs : Int) = h := Int.natAbs_of_nonneg hh
      have hsc_eq : 512 * ((l0 + 3 : Nat) : Int) = 3072 * h + 1536 := by
        dsimp [l0]
        rw [hh_eq, Int.mul_add]
        have hm : (512 : Int) * (6 * h) = 3072 * h := by
          have hx : (512 : Int) * (6 * h) = (512 * 6) * h := by ac_rfl
          exact hx
        rw [hm]
        rfl
      rw [hsc_eq] at hle2
      have hgt : 2996 * h < 3072 * h + 1536 := by
        have h76 : (0 : Int) ≤ 76 * h := Int.mul_nonneg (by decide) hh
        have hpos : (0 : Int) < 76 * h + 1536 :=
          Int.lt_of_lt_of_le (by decide : (0 : Int) < 1536) (Int.le_add_of_nonneg_left h76)
        have hsplit : 3072 * h + 1536 = 2996 * h + (76 * h + 1536) := by
          have h3072 : (3072 : Int) * h = 2996 * h + 76 * h := by
            rw [show (3072 : Int) = 2996 + 76 from rfl, Int.add_mul]
          rw [h3072, Int.add_assoc]
        rw [hsplit]
        have hadd := Int.add_lt_add_left hpos (2996 * h)
        rw [Int.add_zero] at hadd
        exact hadd
      exact absurd hle2 (Int.not_le.mpr hgt)

/-- Threshold-gated amplification ledger: ledger inequalities apply ONLY at levels `m` where
    `threshold m <= height m` (matching `FormBounds.threshold` / hypothesis `large`). -/
structure ThresholdedAmplificationLedger where
  scale : Nat → Int
  threshold : Nat → Int
  errBound : Int
  height : Nat → Int
  archCost : Nat → Int
  finiteGain : Nat → Int
  forcedMain : Int
  residualGain : Nat → Int
  ledger_lower : ∀ m : Nat, threshold m ≤ height m → finiteGain m ≤ height m
  ledger_upper : ∀ m : Nat, threshold m ≤ height m → height m ≤ archCost m + errBound
  arch_decomp : ∀ m : Nat, archCost m = forcedMain * scale m
  finite_decomp : ∀ m : Nat, threshold m ≤ height m →
    forcedMain * scale m + scale m * residualGain m - errBound ≤ finiteGain m

/-- Concrete positive-residual (`h = 2000 > 1990 = rad`, `h - rad = 10 > 0`) thresholded affine
    ledger with `threshold l = 1000 * 2^l`: active at `l = 0, 1`, inactive for `l >= 2`. -/
def positiveResidualAffineLedger : ThresholdedAmplificationLedger where
  scale := fun l => 512 * ((l + 3 : Nat) : Int)
  threshold := fun l => 1000 * (2 : Int) ^ l
  errBound := 1498 * 2000
  height := fun _ => 2000
  archCost := fun _ => 0
  finiteGain := fun l => 512 * ((l + 3 : Nat) : Int) * 10 - 1498 * 2000
  forcedMain := 0
  residualGain := fun _ => 10
  ledger_lower := fun l hdom => by
    match l with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have h4 : (4 : Int) ≤ (2 : Int) ^ (k + 2) := by
        rw [int_two_pow_eq]
        exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 2 k))
      have h4000 : (4000 : Int) ≤ 1000 * (2 : Int) ^ (k + 2) := Int.mul_le_mul_of_nonneg_left h4 (by decide)
      exact absurd (Int.le_trans h4000 hdom) (by decide)
  ledger_upper := fun _ _ => by decide
  arch_decomp := fun _ => by rw [Int.zero_mul]
  finite_decomp := fun l _ => by rw [Int.zero_mul, Int.zero_add]; exact Int.le_refl _

/-- Theorem 7 (`ThresholdedAmplificationLedger` universal domain-guarded squeeze + non-empty
    positive-residual realization):
    (1) On every active level `threshold m <= height m`, `scale m * residualGain m <= 2 * errBound`.
    (2) `positiveResidualAffineLedger` has strictly positive residual `10 > 0` (`h = 2000 > 1990`),
        is active at `l = 0, 1` (`threshold 0 = 1000 <= 2000`, `threshold 1 = 2000 <= 2000`), and
        inactive at `l = 2` (`threshold 2 = 4000 > 2000`), so `h <= rad` is NOT forced. -/
theorem thresholded_affine_ledger_squeeze_and_positive_residual :
    (∀ (L : ThresholdedAmplificationLedger) (m : Nat),
      L.threshold m ≤ L.height m → L.scale m * L.residualGain m ≤ 2 * L.errBound) ∧
    (0 < positiveResidualAffineLedger.residualGain 0 ∧
     positiveResidualAffineLedger.threshold 0 ≤ positiveResidualAffineLedger.height 0 ∧
     positiveResidualAffineLedger.threshold 1 ≤ positiveResidualAffineLedger.height 1 ∧
     positiveResidualAffineLedger.height 2 < positiveResidualAffineLedger.threshold 2) := by
  refine ⟨?_, by decide⟩
  intro L m hdom
  have h1 := L.finite_decomp m hdom
  have h2 := L.ledger_lower m hdom
  have h3 := L.ledger_upper m hdom
  rw [L.arch_decomp m] at h3
  have hchain := Int.le_trans h1 (Int.le_trans h2 h3)
  have hadd := Int.add_le_add_right hchain L.errBound
  rw [Int.sub_add_cancel] at hadd
  have h2e : L.forcedMain * L.scale m + L.errBound + L.errBound =
      L.forcedMain * L.scale m + 2 * L.errBound := by
    rw [Int.add_assoc]
    congr 1
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
  rw [h2e] at hadd
  have hsub := Int.add_le_add_left hadd (-(L.forcedMain * L.scale m))
  have hl : -(L.forcedMain * L.scale m) +
      (L.forcedMain * L.scale m + L.scale m * L.residualGain m) =
      L.scale m * L.residualGain m := by
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
  have hr : -(L.forcedMain * L.scale m) +
      (L.forcedMain * L.scale m + 2 * L.errBound) = 2 * L.errBound := by
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
  rw [hl, hr] at hsub
  exact hsub

/-- Theorem 8 (Distinction between non-expansive maps and exponential self-truncation):
    (1) `clampInt` is strictly non-identity (`clampInt 0 3 = 0 != 3`) and obeys universal
        exponential self-truncation `Law2_ThinTails mFull`.
    (2) Translation `trShift _ (a, b) = (a + 1, b)` satisfies the non-expansive pairwise bound
        `distSq (tr x) (tr y) <= distSq x y` for ALL `x, y`, yet VIOLATES exponential self-truncation
        at `(0, 0), r = 3` (`distSq (0, 0) (1, 0) * 2^3 = 8 > 4 = 2^(1 + 1)`). -/
theorem clamping_self_truncation_vs_nonexpansive_distinction :
    let trShift : Nat → Int × Int → Int × Int := fun _ x => (x.1 + 1, x.2)
    (clampInt 0 3 ≠ 3 ∧ Law2_ThinTails mFull) ∧
    (∀ (r : Nat) (x y : Int × Int),
      mFull.distSq (trShift r x) (trShift r y) ≤ mFull.distSq x y) ∧
    ¬ (mFull.distSq (0, 0) (trShift 3 (0, 0)) * (2 : Int) ^ 3 ≤ (2 : Int) ^ (mFull.normSq (0, 0) + 1)) := by
  dsimp only
  refine ⟨⟨by decide, mFull_law2⟩, ?_, by decide⟩
  intro r x y
  dsimp [mFull]
  have h1 : x.1 + 1 - (y.1 + 1) = x.1 - y.1 := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    have hre : x.1 + 1 + (-y.1 + -1) = (1 + -1) + (x.1 + -y.1) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  rw [h1]
  exact Int.le_refl _

/-! ### 3. Dynamical Ring-Element Sign `R = Z[P, Q]` (`GL_2` Adams) & `delta`-Integrality Filter -/

/-- Dynamical `GL_2` representation-ring Adams map on `R = Z[P, Q]`:
    `psi^n(P) = V_n(P, Q)`, `psi^n(Q) = Q^n`. -/
def psiGL2 (n : Nat) (pq : Int × Int) : Int × Int := (lucasV pq.1 pq.2 n, pq.2 ^ n)

private theorem int_pow_succ_l (q : Int) (n : Nat) : q ^ (n + 1) = q * q ^ n := by
  rw [Int.pow_succ, Int.mul_comm]

/-- Simultaneous double-step identity `(V_{2n}, V_{2n+1})` for arbitrary `P, Q : Int`. -/
private theorem lucasV_two_mul_and_succ (P Q : Int) (n : Nat) :
    lucasV P Q (2 * n) = lucasV P Q n * lucasV P Q n - 2 * Q ^ n ∧
    lucasV P Q (2 * n + 1) = lucasV P Q n * lucasV P Q (n + 1) - Q ^ n * P := by
  have hdoub : ∀ m : Nat, lucasV P Q (2 * m) = lucasV P Q m * lucasV P Q m - 2 * Q ^ m :=
    (lucas_doubling_and_residual_growth_universal P Q).1
  refine ⟨hdoub n, ?_⟩
  induction n with
  | zero =>
    dsimp [lucasV, lucasPairV]
    rw [Int.pow_zero, Int.one_mul, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul,
        Int.add_sub_cancel]
  | succ k ih =>
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by
      rw [Nat.mul_succ]
    have hidx2 : 2 * (k + 1) = (2 * k + 1) + 1 := Nat.mul_succ 2 k
    have hrec : lucasV P Q ((2 * k + 1) + 2) =
        P * lucasV P Q ((2 * k + 1) + 1) - Q * lucasV P Q (2 * k + 1) := rfl
    have hrec_k : lucasV P Q (k + 2) = P * lucasV P Q (k + 1) - Q * lucasV P Q k := rfl
    rw [hidx, hrec, ← hidx2, hdoub (k + 1), ih, hrec_k, int_pow_succ_l Q k]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have e1 : P * (lucasV P Q (k + 1) * lucasV P Q (k + 1)) =
        lucasV P Q (k + 1) * (P * lucasV P Q (k + 1)) := by ac_rfl
    have e2 : Q * (lucasV P Q k * lucasV P Q (k + 1)) =
        lucasV P Q (k + 1) * (Q * lucasV P Q k) := by ac_rfl
    have e3 : P * (2 * (Q * Q ^ k)) = Q * (Q ^ k * P) + Q * (Q ^ k * P) := by
      have hx : P * (2 * (Q * Q ^ k)) = 2 * (Q * (Q ^ k * P)) := by ac_rfl
      rw [hx, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    have e4 : Q * Q ^ k * P = Q * (Q ^ k * P) := by ac_rfl
    rw [e1, e2, e3, e4, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
    have hre :
        lucasV P Q (k + 1) * (P * lucasV P Q (k + 1)) + (-(Q * (Q ^ k * P)) + -(Q * (Q ^ k * P))) +
          (-(lucasV P Q (k + 1) * (Q * lucasV P Q k)) + Q * (Q ^ k * P)) =
        (Q * (Q ^ k * P) + -(Q * (Q ^ k * P))) +
          (lucasV P Q (k + 1) * (P * lucasV P Q (k + 1)) +
            -(lucasV P Q (k + 1) * (Q * lucasV P Q k)) + -(Q * (Q ^ k * P))) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]

/-- Universal shift-recurrence `V_{k + 2n} = V_n * V_{k + n} - Q^n * V_k` for ALL `k, n : Nat`. -/
private theorem lucasV_add_two_mul (P Q : Int) (n : Nat) :
    ∀ k : Nat,
      lucasV P Q (k + 2 * n) = lucasV P Q n * lucasV P Q (k + n) - Q ^ n * lucasV P Q k ∧
      lucasV P Q (k + 1 + 2 * n) = lucasV P Q n * lucasV P Q (k + 1 + n) - Q ^ n * lucasV P Q (k + 1) := by
  intro k
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
    have h1 := lucasV_two_mul_and_succ P Q n
    have h1idx : 1 + 2 * n = 2 * n + 1 := Nat.add_comm 1 (2 * n)
    have h1idx2 : 1 + n = n + 1 := Nat.add_comm 1 n
    rw [h1idx, h1idx2, show lucasV P Q 0 = 2 from rfl, show lucasV P Q 1 = P from rfl,
        Int.mul_comm (Q ^ n) 2]
    exact h1
  | succ j ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    have h11 : j + 1 + 1 = j + 2 := Nat.add_assoc j 1 1
    have ha : j + 1 + 1 + 2 * n = (j + 2 * n) + 2 := by rw [h11]; ac_rfl
    have hb : j + 1 + 1 + n = (j + n) + 2 := by rw [h11]; ac_rfl
    have hc : j + 1 + 2 * n = (j + 2 * n) + 1 := by ac_rfl
    have hd : j + 1 + n = (j + n) + 1 := by ac_rfl
    have hrecA : lucasV P Q ((j + 2 * n) + 2) =
        P * lucasV P Q ((j + 2 * n) + 1) - Q * lucasV P Q (j + 2 * n) := rfl
    have hrecB : lucasV P Q ((j + n) + 2) =
        P * lucasV P Q ((j + n) + 1) - Q * lucasV P Q (j + n) := rfl
    have hrecC : lucasV P Q (j + 2) = P * lucasV P Q (j + 1) - Q * lucasV P Q j := rfl
    rw [ha, hb, hrecA, hrecB, hrecC, ← hc, ← hd, h1, h0]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have e1 : P * (lucasV P Q n * lucasV P Q (j + 1 + n)) =
        lucasV P Q n * (P * lucasV P Q (j + 1 + n)) := by ac_rfl
    have e2 : P * (Q ^ n * lucasV P Q (j + 1)) = Q ^ n * (P * lucasV P Q (j + 1)) := by ac_rfl
    have e3 : Q * (lucasV P Q n * lucasV P Q (j + n)) =
        lucasV P Q n * (Q * lucasV P Q (j + n)) := by ac_rfl
    have e4 : Q * (Q ^ n * lucasV P Q j) = Q ^ n * (Q * lucasV P Q j) := by ac_rfl
    rw [e1, e2, e3, e4, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add, Int.neg_add, Int.neg_neg]
    ac_rfl

private theorem lucasPairV_comp (P Q : Int) (m n : Nat) :
    lucasPairV (lucasV P Q n) (Q ^ n) m = (lucasV P Q (m * n), lucasV P Q ((m + 1) * n)) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    rfl
  | succ k ih =>
    dsimp [lucasPairV]
    rw [ih]
    congr 1
    have hstep := (lucasV_add_two_mul P Q n (k * n)).1
    have h1 : k * n + 2 * n = (k + 1 + 1) * n := by
      rw [← Nat.add_mul]
    have h2 : k * n + n = (k + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1, h2] at hstep
    exact hstep.symm

private theorem int_pow_mul_aux (q : Int) (m n : Nat) : (q ^ n) ^ m = q ^ (m * n) := by
  induction m with
  | zero => rw [Nat.zero_mul, Int.pow_zero, Int.pow_zero]
  | succ k ih => rw [Int.pow_succ, ih, Nat.succ_mul, Int.pow_add]

/-- Theorem 9 (Full universal `GL_2` Adams composition and commutativity on `R = Z[P, Q]`):
    For EVERY `P, Q : Int` and EVERY `m, n : Nat`:
    `lucasV (lucasV P Q n) (Q ^ n) m = lucasV P Q (m * n)` and
    `psiGL2 m (psiGL2 n (P, Q)) = psiGL2 (m * n) (P, Q) = psiGL2 n (psiGL2 m (P, Q))`. -/
theorem gl2_adams_composition_and_commutativity_universal (P Q : Int) (m n : Nat) :
    lucasV (lucasV P Q n) (Q ^ n) m = lucasV P Q (m * n) ∧
    psiGL2 m (psiGL2 n (P, Q)) = psiGL2 (m * n) (P, Q) ∧
    psiGL2 m (psiGL2 n (P, Q)) = psiGL2 n (psiGL2 m (P, Q)) := by
  have hcomp : lucasV (lucasV P Q n) (Q ^ n) m = lucasV P Q (m * n) := by
    have h := congrArg Prod.fst (lucasPairV_comp P Q m n)
    exact h
  have hpsi : ∀ a b : Nat, psiGL2 a (psiGL2 b (P, Q)) = psiGL2 (a * b) (P, Q) := fun a b => by
    unfold psiGL2
    dsimp only
    have hv : lucasV (lucasV P Q b) (Q ^ b) a = lucasV P Q (a * b) := by
      have h := congrArg Prod.fst (lucasPairV_comp P Q a b)
      exact h
    rw [hv, int_pow_mul_aux Q a b]
  refine ⟨hcomp, hpsi m n, ?_⟩
  rw [hpsi m n, hpsi n m, Nat.mul_comm]

private theorem lucasPairV_two_one (n : Nat) : lucasPairV 2 1 n = (2, 2) := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [lucasPairV]; rw [ih]; rfl

private theorem int_pow_sq_one {Q : Int} (hQ : Q * Q = 1) (n : Nat) : Q ^ n * Q ^ n = 1 := by
  induction n with
  | zero => rw [Int.pow_zero]; rfl
  | succ k ih =>
    rw [int_pow_succ_l]
    have hre : Q * Q ^ k * (Q * Q ^ k) = (Q * Q) * (Q ^ k * Q ^ k) := by ac_rfl
    rw [hre, hQ, ih]
    rfl

/-- Theorem 10 (Dynamical ring-element sign on `R / (Q^2 - 1)` vs frozen `Q = -1` failure):
    (1) Unitality on `(2, 1)`: `psiGL2 n (2, 1) = (2, 1)` for EVERY `n : Nat`.
    (2) Torsion-free sign preservation: `Q * Q = 1 -> (Q^n) * (Q^n) = 1`.
    (3) Dynamical fibre shift: `psiGL2 2 (P, -1) = (P^2 + 2, 1)` carries `Q = -1` to `Q = +1`,
        restoring universal commutativity `V_2(V_3(P, -1), -1) = V_3(V_2(P, -1), 1) = V_6(P, -1)`.
    (4) Freezing `Q = -1` breaks commutativity at `P = 1`: `18 != 36`. -/
theorem dynamical_ring_sign_q_sq_eq_one_and_frozen_failure :
    (∀ n : Nat, psiGL2 n (2, 1) = (2, 1)) ∧
    (∀ (Q : Int) (n : Nat), Q * Q = 1 → Q ^ n * Q ^ n = 1) ∧
    (∀ P : Int,
      psiGL2 2 (P, -1) = (P * P + 2, 1) ∧
      lucasV (lucasV P (-1) 3) (-1) 2 = lucasV (lucasV P (-1) 2) 1 3 ∧
      lucasV (lucasV P (-1) 2) 1 3 = lucasV P (-1) 6) ∧
    (lucasV (lucasV 1 (-1) 3) (-1) 2 = 18 ∧ lucasV (lucasV 1 (-1) 2) (-1) 3 = 36) := by
  refine ⟨fun n => ?_, fun Q n hQ => int_pow_sq_one hQ n, fun P => ?_, by decide⟩
  · unfold psiGL2 lucasV
    rw [lucasPairV_two_one n]
    have h1 : (1 : Int) ^ n = 1 := by
      induction n with
      | zero => rfl
      | succ k ih => rw [int_pow_succ_l, ih, Int.one_mul]
    rw [h1]
  · refine ⟨?_, ?_, ?_⟩
    · unfold psiGL2
      have hv2 : lucasV P (-1) 2 = P * P + 2 := by
        show P * P - -1 * 2 = P * P + 2
        rw [Int.sub_eq_add_neg, Int.neg_mul, Int.neg_neg, Int.one_mul]
      rw [hv2]
      rfl
    · have hA := (gl2_adams_composition_and_commutativity_universal P (-1) 2 3).1
      have hB := (gl2_adams_composition_and_commutativity_universal P (-1) 3 2).1
      have hq3 : (-1 : Int) ^ 3 = -1 := rfl
      have hq2 : (-1 : Int) ^ 2 = 1 := rfl
      rw [hq3] at hA
      rw [hq2] at hB
      rw [hA, hB]
    · have hB := (gl2_adams_composition_and_commutativity_universal P (-1) 3 2).1
      have hq2 : (-1 : Int) ^ 2 = 1 := rfl
      rw [hq2] at hB
      exact hB

/-- Explicit universal Borger `delta_p` quotient polynomials on `R = Z[P, Q]` for `p = 2, 3, 5, 7`. -/
def gl2Delta2 (_P Q : Int) : Int := -Q
def gl2Delta3 (P Q : Int) : Int := -(P * Q)
def gl2Delta5 (P Q : Int) : Int := -(P * P * P * Q) + P * (Q * Q)
def gl2Delta7 (P Q : Int) : Int :=
  -(P * P * P * P * P * Q) + 2 * (P * P * P * (Q * Q)) - P * (Q * Q * Q)

private theorem lucasV_3_closed (P Q : Int) : lucasV P Q 3 = P * P * P - 3 * (P * Q) := by
  dsimp [lucasV, lucasPairV]
  rw [Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  have e1 : P * (P * P) = P * P * P := by ac_rfl
  have e2 : P * (Q * 2) = 2 * (P * Q) := by ac_rfl
  have e3 : Q * P = P * Q := by ac_rfl
  have e4 : 3 * (P * Q) = 2 * (P * Q) + P * Q := by
    rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]
  rw [e1, e2, e3, e4, Int.neg_add, Int.add_assoc]

private theorem lucasV_4_closed (P Q : Int) :
    lucasV P Q 4 = P * P * P * P - 4 * (P * P * Q) + 2 * (Q * Q) := by
  have h4 : lucasV P Q 4 = P * lucasV P Q 3 - Q * lucasV P Q 2 := rfl
  have h2 : lucasV P Q 2 = P * P - 2 * Q := by
    dsimp [lucasV, lucasPairV]; rw [Int.mul_comm Q 2]
  rw [h4, lucasV_3_closed, h2, Int.mul_sub, Int.mul_sub]
  have e1 : P * (P * P * P) = P * P * P * P := by ac_rfl
  have e2 : P * (3 * (P * Q)) = 3 * (P * P * Q) := by ac_rfl
  have e3 : Q * (P * P) = P * P * Q := by ac_rfl
  have e4 : Q * (2 * Q) = 2 * (Q * Q) := by ac_rfl
  have e5 : 4 * (P * P * Q) = 3 * (P * P * Q) + P * P * Q := by
    rw [show (4 : Int) = 3 + 1 from rfl, Int.add_mul, Int.one_mul]
  rw [e1, e2, e3, e4, e5, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
  ac_rfl

private theorem lucasV_5_closed (P Q : Int) :
    lucasV P Q 5 = P ^ 5 + 5 * gl2Delta5 P Q := by
  have h5 : lucasV P Q 5 = P * lucasV P Q 4 - Q * lucasV P Q 3 := rfl
  rw [h5, lucasV_4_closed, lucasV_3_closed]
  dsimp [gl2Delta5]
  rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_neg]
  have hp5 : P ^ 5 = P * (P * P * P * P) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    ac_rfl
  have e1 : P * (4 * (P * P * Q)) = 4 * (P * P * P * Q) := by ac_rfl
  have e2 : P * (2 * (Q * Q)) = 2 * (P * (Q * Q)) := by ac_rfl
  have e3 : Q * (P * P * P) = P * P * P * Q := by ac_rfl
  have e4 : Q * (3 * (P * Q)) = 3 * (P * (Q * Q)) := by ac_rfl
  have e5 : 5 * (P * P * P * Q) = 4 * (P * P * P * Q) + P * P * P * Q := by
    rw [show (5 : Int) = 4 + 1 from rfl, Int.add_mul, Int.one_mul]
  have e6 : 5 * (P * (Q * Q)) = 2 * (P * (Q * Q)) + 3 * (P * (Q * Q)) := by
    rw [show (5 : Int) = 2 + 3 from rfl, Int.add_mul]
  rw [hp5, e1, e2, e3, e4, e5, e6, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_add, Int.neg_neg]
  ac_rfl

private theorem lucasV_6_closed (P Q : Int) :
    lucasV P Q 6 = P ^ 6 - 6 * (P * P * P * P * Q) + 9 * (P * P * (Q * Q)) - 2 * (Q * Q * Q) := by
  have h6 : lucasV P Q 6 = P * lucasV P Q 5 - Q * lucasV P Q 4 := rfl
  rw [h6, lucasV_5_closed, lucasV_4_closed]
  dsimp [gl2Delta5]
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_sub, Int.mul_neg]
  have hp6 : P ^ 6 = P * P ^ 5 := by rw [Int.pow_succ, Int.mul_comm]
  have e1 : P * (5 * (P * P * P * Q)) = 5 * (P * P * P * P * Q) := by ac_rfl
  have e2 : P * (5 * (P * (Q * Q))) = 5 * (P * P * (Q * Q)) := by ac_rfl
  have e3 : Q * (P * P * P * P) = P * P * P * P * Q := by ac_rfl
  have e4 : Q * (4 * (P * P * Q)) = 4 * (P * P * (Q * Q)) := by ac_rfl
  have e5 : Q * (2 * (Q * Q)) = 2 * (Q * Q * Q) := by ac_rfl
  have e6 : 6 * (P * P * P * P * Q) = 5 * (P * P * P * P * Q) + P * P * P * P * Q := by
    rw [show (6 : Int) = 5 + 1 from rfl, Int.add_mul, Int.one_mul]
  have e7 : 9 * (P * P * (Q * Q)) = 5 * (P * P * (Q * Q)) + 4 * (P * P * (Q * Q)) := by
    rw [show (9 : Int) = 5 + 4 from rfl, Int.add_mul]
  rw [hp6, e1, e2, e3, e4, e5, e6, e7,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
  ac_rfl

private theorem lucasV_7_closed (P Q : Int) :
    lucasV P Q 7 = P ^ 7 + 7 * gl2Delta7 P Q := by
  have h7 : lucasV P Q 7 = P * lucasV P Q 6 - Q * lucasV P Q 5 := rfl
  rw [h7, lucasV_6_closed, lucasV_5_closed]
  dsimp [gl2Delta5, gl2Delta7]
  rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_neg,
      Int.mul_sub, Int.mul_add, Int.mul_neg, Int.mul_add, Int.mul_neg]
  have hp7 : P ^ 7 = P * P ^ 6 := by rw [Int.pow_succ, Int.mul_comm]
  have hp5q : Q * P ^ 5 = P * P * P * P * P * Q := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    ac_rfl
  have e1 : P * (6 * (P * P * P * P * Q)) = 6 * (P * P * P * P * P * Q) := by ac_rfl
  have e2 : P * (9 * (P * P * (Q * Q))) = 9 * (P * P * P * (Q * Q)) := by ac_rfl
  have e3 : P * (2 * (Q * Q * Q)) = 2 * (P * (Q * Q * Q)) := by ac_rfl
  have e4 : Q * (5 * (P * P * P * Q)) = 5 * (P * P * P * (Q * Q)) := by ac_rfl
  have e5 : Q * (5 * (P * (Q * Q))) = 5 * (P * (Q * Q * Q)) := by ac_rfl
  have e6 : 7 * (P * P * P * P * P * Q) = 6 * (P * P * P * P * P * Q) + P * P * P * P * P * Q := by
    rw [show (7 : Int) = 6 + 1 from rfl, Int.add_mul, Int.one_mul]
  have e7 : 7 * (2 * (P * P * P * (Q * Q))) =
      9 * (P * P * P * (Q * Q)) + 5 * (P * P * P * (Q * Q)) := by
    have h14 : 7 * (2 * (P * P * P * (Q * Q))) = 14 * (P * P * P * (Q * Q)) := by
      have hx : 7 * (2 * (P * P * P * (Q * Q))) = (7 * 2) * (P * P * P * (Q * Q)) := by ac_rfl
      exact hx
    rw [h14, show (14 : Int) = 9 + 5 from rfl, Int.add_mul]
  have e8 : 7 * (P * (Q * Q * Q)) = 2 * (P * (Q * Q * Q)) + 5 * (P * (Q * Q * Q)) := by
    rw [show (7 : Int) = 2 + 5 from rfl, Int.add_mul]
  rw [hp7, hp5q, e1, e2, e3, e4, e5, e6, e7, e8,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
  ac_rfl

/-- Theorem 11 (Universal ring-level Borger `delta_p` integrality on `R = Z[P, Q]` for `p = 2, 3, 5, 7`):
    Proves exact closed-form integer quotients `V_p(P, Q) - P^p = p * gl2Delta_p(P, Q)` for ALL
    `P, Q : Int` (including `delta_2(P, -1) = 1` on the dynamical `Q = -1` fibre!). -/
theorem borger_delta_integrality_gl2_p2_p3_p5_p7_universal (P Q : Int) :
    lucasV P Q 2 - P ^ 2 = 2 * gl2Delta2 P Q ∧
    lucasV P Q 3 - P ^ 3 = 3 * gl2Delta3 P Q ∧
    lucasV P Q 5 - P ^ 5 = 5 * gl2Delta5 P Q ∧
    lucasV P Q 7 - P ^ 7 = 7 * gl2Delta7 P Q ∧
    gl2Delta2 P (-1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · dsimp [lucasV, lucasPairV, gl2Delta2]
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_neg,
        Int.mul_comm Q 2, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    have hre : P * P + -(2 * Q) + -(P * P) = (P * P + -(P * P)) + -(2 * Q) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  · rw [lucasV_3_closed]
    dsimp [gl2Delta3]
    have hp3 : P ^ 3 = P * P * P := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hp3, Int.mul_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    have hre : P * P * P + -(3 * (P * Q)) + -(P * P * P) =
        (P * P * P + -(P * P * P)) + -(3 * (P * Q)) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  · rw [lucasV_5_closed, Int.add_comm, Int.add_sub_cancel]
  · rw [lucasV_7_closed, Int.add_comm, Int.add_sub_cancel]

/-- Theorem 12 (`delta`-integrality third filter: Witt carries require `delta`, killing `FLIP_TWISTED_ADAMS`):
    (1) Exact integer Witt-carry non-additivity formulas at `p = 2` and `p = 3`:
        `(x + y)^2 - x^2 - y^2 = 2*(x*y)` and `(x + y)^3 - x^3 - y^3 = 3*(x^2*y + x*y^2)`.
    (2) Dynamical `GL_2` Adams passes `delta`-integrality at `p = 2, 3, 5, 7` for ALL `P, Q : Int`.
    (3) `Z[C_4]` `FLIP_TWISTED_ADAMS` fails `delta_3`-integrality (`!(3 | monoidDiffCoeff 4 1 3 1)`),
        eliminating the sole non-Adams survivor of the two-arm filter. -/
theorem delta_integrality_third_filter_kills_flip_twist :
    (∀ x y : Int, (x + y) * (x + y) - x * x - y * y = 2 * (x * y)) ∧
    (∀ x y : Int,
      (x + y) * (x + y) * (x + y) - x * x * x - y * y * y = 3 * (x * x * y + x * y * y)) ∧
    (∀ P Q : Int, (2 : Int) ∣ (lucasV P Q 2 - P ^ 2) ∧ (3 : Int) ∣ (lucasV P Q 3 - P ^ 3)) ∧
    ¬ ((3 : Int) ∣ monoidDiffCoeff 4 1 3 1) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun P Q => ?_, z_c4_flip_twisted_adams_breaks_borger_mod3.2.2⟩
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, show (2 : Int) = 1 + 1 from rfl, Int.add_mul,
        Int.one_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    have hre : x * x + x * y + (y * x + y * y) + -(x * x) + -(y * y) =
        (x * x + -(x * x)) + (y * y + -(y * y)) + (x * y + y * x) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add, Int.mul_comm y x]
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul,
        Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add,
        show (3 : Int) = 1 + 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.one_mul,
        Int.add_mul, Int.add_mul, Int.one_mul,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    have e1 : x * y * x = x * x * y := by ac_rfl
    have e2 : y * x * x = x * x * y := by ac_rfl
    have e3 : y * x * y = x * y * y := by ac_rfl
    have e4 : y * y * x = x * y * y := by ac_rfl
    rw [e1, e2, e3, e4]
    have hre :
        x * x * x + x * x * y + (x * x * y + x * y * y) +
          (x * x * y + x * y * y + (x * y * y + y * y * y)) +
          -(x * x * x) + -(y * y * y) =
        (x * x * x + -(x * x * x)) + (y * y * y + -(y * y * y)) +
          (x * x * y + x * x * y + x * x * y + (x * y * y + x * y * y + x * y * y)) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
  · have h := borger_delta_integrality_gl2_p2_p3_p5_p7_universal P Q
    exact ⟨⟨gl2Delta2 P Q, h.1⟩, ⟨gl2Delta3 P Q, h.2.1⟩⟩

/-! ### 4. Zero-Mathlib `StableLevel`, Dyadic Harmonic Cap, `r`-Price Coupling, & 4th Pillar -/

/-- Upper-half step level `kappaStep m j := if m / 2 < j then 1 else 0` (`lvl 1 = 0` escape witness). -/
def kappaStep (m j : Nat) : Nat := if m / 2 < j then 1 else 0

/-- Theorem 13 (Zero-Mathlib `StableLevel` superadditivity, linear floor, minimal `j * p^j`, and
    `lvl 1 = 0` step-function escape witness):
    (1) Witt-product superadditivity `p^j * (kappa i * p^i) + p^i * (kappa j * p^j) <= kappa (i + j) * p^(i + j)`
        for `p >= 1` is equivalent to index superadditivity `kappa i + kappa j <= kappa (i + j)`.
    (2) Every superadditive `kappa` satisfies `j * kappa 1 <= kappa j` universally for ALL `j : Nat`.
    (3) Every Witt-stable `lvl` (`p^j * lvl i + p^i * lvl j <= lvl (i + j)`) with `p <= lvl 1`
        satisfies `j * p^j <= lvl j` for ALL `j >= 1`, attained with equality by `lvl j = j * p^j`.
    (4) Escape witness at `lvl 1 = 0`: for every `m >= 2`, `kappaStep m` satisfies `kappaStep m 1 = 0`
        AND superadditivity `kappaStep m i + kappaStep m j <= kappaStep m (i + j)` for all `i + j <= m`. -/
theorem stable_level_superadditive_linear_floor_and_lvl1_zero_escape :
    (∀ (p : Nat) (kappa : Nat → Nat) (i j : Nat), 1 ≤ p →
      (p ^ j * (kappa i * p ^ i) + p ^ i * (kappa j * p ^ j) ≤ kappa (i + j) * p ^ (i + j) ↔
        kappa i + kappa j ≤ kappa (i + j))) ∧
    (∀ (kappa : Nat → Nat), (∀ i j, kappa i + kappa j ≤ kappa (i + j)) →
      ∀ j : Nat, j * kappa 1 ≤ kappa j) ∧
    (∀ (p : Nat) (lvl : Nat → Nat),
      (∀ i j, p ^ j * lvl i + p ^ i * lvl j ≤ lvl (i + j)) →
      p ≤ lvl 1 →
      ∀ j : Nat, 1 ≤ j → j * p ^ j ≤ lvl j) ∧
    (∀ (p i j : Nat), p ^ j * (i * p ^ i) + p ^ i * (j * p ^ j) = (i + j) * p ^ (i + j)) ∧
    (∀ m : Nat, 2 ≤ m →
      kappaStep m 1 = 0 ∧
      ∀ i j : Nat, i + j ≤ m → kappaStep m i + kappaStep m j ≤ kappaStep m (i + j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p kappa i j hp
    have hpow_pos : 0 < p ^ (i + j) := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) hp)
    have hlhs : p ^ j * (kappa i * p ^ i) + p ^ i * (kappa j * p ^ j) =
        (kappa i + kappa j) * p ^ (i + j) := by
      have ha : p ^ j * (kappa i * p ^ i) = kappa i * (p ^ i * p ^ j) := by ac_rfl
      have hb : p ^ i * (kappa j * p ^ j) = kappa j * (p ^ i * p ^ j) := by ac_rfl
      rw [ha, hb, ← Nat.add_mul, ← Nat.pow_add]
    rw [hlhs]
    constructor
    · intro hle
      cases Nat.lt_or_ge (kappa (i + j)) (kappa i + kappa j) with
      | inr hok => exact hok
      | inl hlt =>
        have hbad := Nat.mul_lt_mul_of_pos_right hlt hpow_pos
        exact absurd hle (Nat.not_le_of_gt hbad)
    · intro hle
      exact Nat.mul_le_mul_right (p ^ (i + j)) hle
  · intro kappa hsup j
    induction j with
    | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ k ih =>
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_right ih (kappa 1)) (hsup k 1)
  · intro p lvl hst hp1 j hj
    have hsub : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
    rw [hsub]
    induction (j - 1) with
    | zero =>
      rw [Nat.zero_add, Nat.one_mul, Nat.pow_one]
      exact hp1
    | succ k ih =>
      have h1 := hst (k + 1) 1
      have hm1 := Nat.mul_le_mul_left (p ^ 1) ih
      have hm2 := Nat.mul_le_mul_left (p ^ (k + 1)) hp1
      have hcomb := Nat.le_trans (Nat.add_le_add hm1 hm2) h1
      have heq : p ^ 1 * ((k + 1) * p ^ (k + 1)) + p ^ (k + 1) * p =
          (k + 1 + 1) * p ^ (k + 1 + 1) := by
        have hpow : p ^ (k + 1 + 1) = p ^ (k + 1) * p := Nat.pow_succ p (k + 1)
        rw [Nat.pow_one, hpow]
        have ha : p * ((k + 1) * p ^ (k + 1)) = (k + 1) * (p ^ (k + 1) * p) := by ac_rfl
        rw [ha, ← Nat.succ_mul]
      rw [heq] at hcomb
      exact hcomb
  · intro p i j
    have ha : p ^ j * (i * p ^ i) = i * (p ^ i * p ^ j) := by ac_rfl
    have hb : p ^ i * (j * p ^ j) = j * (p ^ i * p ^ j) := by ac_rfl
    rw [ha, hb, ← Nat.add_mul, ← Nat.pow_add]
  · intro m hm
    constructor
    · unfold kappaStep
      have hge1 : 1 ≤ m / 2 := by
        have h1 : 2 * 1 ≤ m := by rw [Nat.mul_one]; exact hm
        cases Nat.lt_or_ge (m / 2) 1 with
        | inr hok => exact hok
        | inl hlt =>
          have hz : m / 2 = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hlt)
          have hdm : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
          rw [hz, Nat.mul_zero, Nat.zero_add] at hdm
          have hmod := Nat.mod_lt m (by decide : 0 < 2)
          rw [hdm] at hmod
          exact absurd (Nat.le_trans hm (Nat.le_of_lt_succ hmod)) (by decide)
      exact ite_eq_right (Nat.not_lt_of_ge hge1)
    · intro i j hij
      unfold kappaStep
      cases hi : decide (m / 2 < i) with
      | false =>
        rw [ite_eq_right (of_decide_eq_false hi), Nat.zero_add]
        cases hj : decide (m / 2 < j) with
        | false => rw [ite_eq_right (of_decide_eq_false hj)]; exact Nat.zero_le _
        | true =>
          have hltj : m / 2 < j := of_decide_eq_true hj
          rw [ite_eq_left hltj]
          have hltij : m / 2 < i + j := Nat.lt_of_lt_of_le hltj (Nat.le_add_left j i)
          rw [ite_eq_left hltij]
          exact Nat.le_refl 1
      | true =>
        have hlti : m / 2 < i := of_decide_eq_true hi
        rw [ite_eq_left hlti]
        cases hj : decide (m / 2 < j) with
        | false =>
          rw [ite_eq_right (of_decide_eq_false hj), Nat.add_zero]
          have hltij : m / 2 < i + j := Nat.lt_of_lt_of_le hlti (Nat.le_add_right i j)
          rw [ite_eq_left hltij]
          exact Nat.le_refl 1
        | true =>
          -- Impossible: i > m/2 and j > m/2 => i + j >= 2*(m/2) + 2 > m!
          have hltj : m / 2 < j := of_decide_eq_true hj
          have hsum : (m / 2 + 1) + (m / 2 + 1) ≤ i + j := Nat.add_le_add hlti hltj
          have hdm : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
          have hmod : m % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt m (by decide : 0 < 2))
          have hmle : m < (m / 2 + 1) + (m / 2 + 1) := by
            have hlt : 2 * (m / 2) + m % 2 < 2 * (m / 2) + 2 :=
              Nat.add_lt_add_left (Nat.lt_of_le_of_lt hmod (by decide : 1 < 2)) (2 * (m / 2))
            rw [hdm] at hlt
            have hre : (m / 2 + 1) + (m / 2 + 1) = 2 * (m / 2) + 2 := by
              rw [Nat.two_mul]
              have h1 : (m / 2 + 1) + (m / 2 + 1) = (m / 2 + m / 2) + (1 + 1) := by ac_rfl
              exact h1
            rw [hre]
            exact hlt
          exact absurd (Nat.le_trans hsum hij) (Nat.not_le_of_gt hmle)

/-- Sum of `f (start + t)` for `t = 0 .. len - 1`. -/
def sumRange (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f start n + f (start + n)

private theorem sumRange_mul_le (f : Nat → Nat) (start len A B : Nat)
    (h : ∀ t : Nat, t < len → A * f (start + t) ≤ B) :
    A * sumRange f start len ≤ len * B := by
  induction len with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    dsimp [sumRange]
    rw [Nat.mul_add, Nat.succ_mul]
    have hprev := ih (fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self n)))
    have hlast := h n (Nat.lt_succ_self n)
    exact Nat.add_le_add hprev hlast

private theorem sumRange_append (f : Nat → Nat) (start a b : Nat) :
    sumRange f start (a + b) = sumRange f start a + sumRange f (start + a) b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    have hidx : a + (k + 1) = (a + k) + 1 := (Nat.add_assoc a k 1).symm
    rw [hidx]
    dsimp [sumRange]
    rw [ih, Nat.add_assoc (sumRange f start a), Nat.add_assoc start a k]

/-- Theorem 14 (Zero-Mathlib dyadic harmonic-cap exact mirror):
    Given any nonnegative sequence `c : Nat -> Nat` capped reciprocally by `j * c j <= M` for all
    `j >= 1` (mirroring `1 / (beta * j)` under `StableLevel`), EVERY dyadic block `[2^k, 2^(k+1))`
    sums to at most `M`, and summing across `L` dyadic blocks `[1, 2^L)` gives
    `sumRange c 1 (2^L - 1) <= L * M` (cleared-denominator `H_{2^L - 1} <= L`). -/
theorem dyadic_harmonic_cap_exact_mirror_universal (c : Nat → Nat) (M : Nat)
    (hcap : ∀ j : Nat, 1 ≤ j → j * c j ≤ M) :
    (∀ k : Nat, sumRange c (2 ^ k) (2 ^ k) ≤ M) ∧
    (∀ L : Nat, sumRange c 1 (2 ^ L - 1) ≤ L * M) := by
  have hblock : ∀ k : Nat, sumRange c (2 ^ k) (2 ^ k) ≤ M := by
    intro k
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have hmul : 2 ^ k * sumRange c (2 ^ k) (2 ^ k) ≤ 2 ^ k * M := by
      apply sumRange_mul_le
      intro t _
      have hj : 2 ^ k ≤ 2 ^ k + t := Nat.le_add_right (2 ^ k) t
      have hj1 : 1 ≤ 2 ^ k + t := Nat.le_trans (Nat.one_le_pow k 2 (by decide)) hj
      exact Nat.le_trans (Nat.mul_le_mul_right (c (2 ^ k + t)) hj) (hcap (2 ^ k + t) hj1)
    cases Nat.lt_or_ge M (sumRange c (2 ^ k) (2 ^ k)) with
    | inr hle => exact hle
    | inl hlt =>
      have hbad := Nat.mul_lt_mul_of_pos_left hlt hpow_pos
      exact absurd hmul (Nat.not_le_of_gt hbad)
  refine ⟨hblock, fun L => ?_⟩
  induction L with
  | zero => dsimp [sumRange]; exact Nat.zero_le _
  | succ k ih =>
    have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hlen : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_comm (2 ^ k - 1) (2 ^ k)]
      exact Nat.add_sub_assoc hge1 (2 ^ k)
    have hstart : 1 + (2 ^ k - 1) = 2 ^ k := Nat.add_sub_of_le hge1
    rw [hlen, sumRange_append, hstart, Nat.succ_mul]
    exact Nat.add_le_add ih (hblock k)

/-- Theorem 15 (`r`-price coupling & linear prime growth `48*(t + 2) < r < p`):
    (1) From the certificate slope inequality `(r * j + 48 * (D + j) + 2) * (t + 2) <= r * D`
        with `1 <= D`, proves UNIVERSALLY `48 * (t + 2) < r`.
    (2) Consequently, every usable prime `p > r` obeys `48 * (t + 2) < p` (growing linearly in `t`)
        and avoids every nonzero chart exponent `1 <= k <= r` (`!(p | k)`).
    (3) Exact `r`-tradeoff: doubling `r -> 2*r` doubles the threshold exponent factor `160 * r * e`. -/
theorem r_price_coupling_and_linear_prime_growth_universal (t D j r : Nat)
    (_hD : 1 ≤ D)
    (hslope : (r * j + 48 * (D + j) + 2) * (t + 2) ≤ r * D) :
    48 * (t + 2) < r ∧
    (∀ p k : Nat, r < p → 1 ≤ k → k ≤ r → 48 * (t + 2) < p ∧ ¬ (p ∣ k)) ∧
    (∀ e : Nat, 160 * (2 * r) * e = 2 * (160 * r * e)) := by
  have hltD : (48 * (t + 2)) * D < r * D := by
    have hpos : 0 < 2 * (t + 2) := Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos _)
    have h1 : 48 * D * (t + 2) < (r * j + 48 * (D + j) + 2) * (t + 2) := by
      have ha : 48 * D ≤ r * j + 48 * (D + j) :=
        Nat.le_trans (Nat.mul_le_mul_left 48 (Nat.le_add_right D j)) (Nat.le_add_left _ _)
      have hb := Nat.mul_le_mul_right (t + 2) ha
      rw [Nat.add_mul]
      exact Nat.lt_of_le_of_lt hb (Nat.lt_add_of_pos_right hpos)
    have h2 := Nat.lt_of_lt_of_le h1 hslope
    have hre : 48 * D * (t + 2) = 48 * (t + 2) * D := by ac_rfl
    rw [hre] at h2
    exact h2
  have hr_gt : 48 * (t + 2) < r := by
    cases Nat.lt_or_ge (48 * (t + 2)) r with
    | inl hlt => exact hlt
    | inr hge =>
      exact absurd (Nat.mul_le_mul_right D hge) (Nat.not_le_of_gt hltD)
  refine ⟨hr_gt, ?_, fun e => by ac_rfl⟩
  intro p k hp hk hkr
  refine ⟨Nat.lt_trans hr_gt hp, fun hdvd => ?_⟩
  have hle := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 1) hk) hdvd
  exact absurd (Nat.le_trans hle hkr) (Nat.not_le_of_gt hp)

/-- Bundled 4-pillar parent model: Pillars `I_nondeg` (automatically giving `II`), `III`, AND
    the explicit 4th rate datum `IV_rate = (kappa, threshold)`. -/
structure ParentFourPillarModel where
  t : Int
  q : Int
  q_ne : q ≠ 0
  disc_ne : t * t - 4 * q ≠ 0
  weil_cone : ∀ m : Nat, lucasV t q m * lucasV t q m ≤ 4 * q ^ m
  kappa : Nat → Nat
  kappa_superadd : ∀ i j : Nat, kappa i + kappa j ≤ kappa (i + j)
  threshold : Nat → Int

private theorem core12_weil (m : Nat) : lucasV 1 2 m * lucasV 1 2 m ≤ 4 * (2 : Int) ^ m :=
  (adams2_core_weil_and_semigroup_certified.1 m).1

def modelLogRate : ParentFourPillarModel where
  t := 1
  q := 2
  q_ne := by decide
  disc_ne := by decide
  weil_cone := core12_weil
  kappa := fun j => j
  kappa_superadd := fun _ _ => Nat.le_refl _
  threshold := fun l => (2 : Int) ^ l

def modelFlatRate : ParentFourPillarModel where
  t := 1
  q := 2
  q_ne := by decide
  disc_ne := by decide
  weil_cone := core12_weil
  kappa := fun _ => 0
  kappa_superadd := fun _ _ => Nat.le_refl 0
  threshold := fun _ => 1

/-- Theorem 16 (4th-pillar rate independence: `I_nondeg + III` does NOT determine `IV_rate`):
    `modelLogRate` and `modelFlatRate` share the IDENTICAL nondegenerate Weil Adams core `(1, 2)`
    (satisfying `I_nondeg`, `II` on `1..12`, and universal `III`), yet carry strictly distinct
    rate data (`kappa 1 = 1 != 0`, `threshold 3 = 8 != 1`), proving the irreducible nondegenerate
    parent carries a 4th rate datum `IV_rate`. -/
theorem fourth_pillar_rate_independence_from_I_nondeg_and_III :
    modelLogRate.t = modelFlatRate.t ∧
    modelLogRate.q = modelFlatRate.q ∧
    pillarI adamsTw = true ∧
    pillarII modelLogRate.t modelLogRate.q 12 = true ∧
    (∀ m : Nat, lucasV modelLogRate.t modelLogRate.q m * lucasV modelLogRate.t modelLogRate.q m ≤
      4 * modelLogRate.q ^ m) ∧
    modelLogRate.kappa 1 ≠ modelFlatRate.kappa 1 ∧
    modelLogRate.threshold 3 ≠ modelFlatRate.threshold 3 :=
  ⟨rfl, rfl, by decide, by decide, core12_weil, by decide, by decide⟩

end BareDefinition.S6Parent.OrdaRefinements
