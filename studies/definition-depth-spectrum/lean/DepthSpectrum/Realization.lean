import DepthSpectrum.Concavity

/-!
# Every normalized concave profile is realized

Fix a profile `Δ`: nonnegative, nonincreasing, with `Δ 0 ≤ 1`. We build one integral
structure and one matrix whose depth steps are exactly `Δ`.

Think of a unit mass spread over the indices `0, 1, 2, …` and a point at infinity. Set
`T 0 = 1` and `T (n + 1) = Δ n`. Index `j` carries mass `T j - T (j + 1)` and `T K` is the
mass at or beyond `K`. A lattice is an integer exponent at every index, constant from some
cutoff on. Its log volume is minus the average exponent. The generator raises the exponent
at index `j` by `j`. At infinity a positive power raises it past every bound.

Exponents at massless indices are invisible to the volume, so lattices are taken modulo
agreement on the indices that carry mass. The tail value counts exactly when `T` never
reaches zero. This covers profiles with finite support, with steps tending to zero, and with
a positive limit, in one construction.
-/

namespace DepthSpectrum

open BareDefinition

/-! ## Profiles and partial sums -/

/-- A normalized concave depth profile. -/
structure ConcaveProfile where
  Δ : Nat → Rat
  nonneg : ∀ n, 0 ≤ Δ n
  antitone : ∀ n, Δ (n + 1) ≤ Δ n
  le_one : Δ 0 ≤ 1

/-- `partialSum Δ n = Δ 0 + ⋯ + Δ (n - 1)`. -/
def partialSum (Δ : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => partialSum Δ n + Δ n

namespace ConcaveProfile

variable (prof : ConcaveProfile)

/-- The mass at indices `≥ K`, including infinity. -/
def tail : Nat → Rat
  | 0 => 1
  | n + 1 => prof.Δ n

/-- The mass of the single index `j`. -/
def mass (j : Nat) : Rat := prof.tail j - prof.tail (j + 1)

/-- The tail never vanishes, so the value at infinity is visible to the volume. -/
def TailActive : Prop := ∀ K, 0 < prof.tail K

theorem tail_nonneg : ∀ K, 0 ≤ prof.tail K
  | 0 => by simp only [tail]; decide
  | n + 1 => prof.nonneg n

theorem mass_nonneg : ∀ j, 0 ≤ prof.mass j
  | 0 => by have := prof.le_one; simp only [mass, tail]; grind
  | n + 1 => by have := prof.antitone n; simp only [mass, tail]; grind

theorem tail_antitone (K k : Nat) : prof.tail (K + k) ≤ prof.tail K := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    have h := prof.mass_nonneg (K + k)
    unfold mass at h
    rw [← Nat.add_assoc]
    grind

/-- Beyond any index there is a cutoff at which the tail vanishes, unless it never does. -/
theorem exists_cutoff (K₀ : Nat) :
    ∃ K, K₀ ≤ K ∧ (prof.tail K = 0 ∨ prof.TailActive) := by
  cases Classical.em prof.TailActive with
  | inl h => exact ⟨K₀, Nat.le_refl _, Or.inr h⟩
  | inr h =>
    obtain ⟨N, hN⟩ := Classical.not_forall.mp h
    refine ⟨N + K₀, Nat.le_add_left _ _, Or.inl ?_⟩
    have h1 := prof.tail_antitone N K₀
    have h2 := prof.tail_nonneg (N + K₀)
    have h3 := Rat.not_lt.mp hN
    grind

/-! ## Averages of eventually constant exponents -/

/-- `∑_{j < K} mass j * f j`. -/
def headSum (f : Nat → Int) : Nat → Rat
  | 0 => 0
  | K + 1 => headSum f K + prof.mass K * (f K : Rat)

/-- The average of `f` computed at cutoff `K`, with value `c` beyond it. -/
def mean (f : Nat → Int) (c : Int) (K : Nat) : Rat :=
  prof.headSum f K + prof.tail K * (c : Rat)

/-- The average does not depend on the cutoff. -/
theorem mean_cutoff {f : Nat → Int} {c : Int} {K : Nat} (h : ∀ j, K ≤ j → f j = c) (k : Nat) :
    prof.mean f c (K + k) = prof.mean f c K := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← Nat.add_assoc]
    simp only [mean, headSum, mass, h (K + k) (Nat.le_add_right _ _)]
    grind

theorem mean_cutoff_le {f : Nat → Int} {c : Int} {K K' : Nat} (h : ∀ j, K ≤ j → f j = c)
    (hK : K ≤ K') : prof.mean f c K' = prof.mean f c K := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hK
  exact prof.mean_cutoff h k

theorem mean_add {f g a b : Nat → Int} {cf cg ca cb : Int} (h : ∀ j, f j + g j = a j + b j)
    (hc : cf + cg = ca + cb) (K : Nat) :
    prof.mean f cf K + prof.mean g cg K = prof.mean a ca K + prof.mean b cb K := by
  have hh : prof.headSum f K + prof.headSum g K = prof.headSum a K + prof.headSum b K := by
    induction K with
    | zero => rfl
    | succ K ih =>
      have hj : (f K : Rat) + (g K : Rat) = (a K : Rat) + (b K : Rat) := by
        exact_mod_cast h K
      have hm := congrArg (prof.mass K * ·) hj
      simp only [headSum]
      grind
  have hj : (cf : Rat) + (cg : Rat) = (ca : Rat) + (cb : Rat) := by exact_mod_cast hc
  have hm := congrArg (prof.tail K * ·) hj
  simp only [mean]
  grind

theorem mean_shift (f : Nat → Int) (c s : Int) (K : Nat) :
    prof.mean (fun j => f j + s) (c + s) K = prof.mean f c K + (s : Rat) := by
  have hh : prof.headSum (fun j => f j + s) K =
      prof.headSum f K + (1 - prof.tail K) * (s : Rat) := by
    induction K with
    | zero => simp only [headSum, tail]; grind
    | succ K ih =>
      simp only [headSum, mass] at ih ⊢
      rw [ih]
      push_cast
      grind
  simp only [mean]
  rw [hh]
  push_cast
  grind

theorem headSum_le {f g : Nat → Int} (h : ∀ j, 0 < prof.mass j → g j ≤ f j) :
    ∀ K, prof.headSum g K ≤ prof.headSum f K
  | 0 => Rat.le_refl
  | K + 1 => by
    have ih := headSum_le h K
    have hm : prof.mass K * (g K : Rat) ≤ prof.mass K * (f K : Rat) := by
      cases Classical.em (0 < prof.mass K) with
      | inl hp =>
        exact Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (h K hp)) (Rat.le_of_lt hp)
      | inr hp =>
        have h0 : prof.mass K = 0 := by
          have := prof.mass_nonneg K
          have := Rat.not_lt.mp hp
          grind
        rw [h0]
        grind
    simp only [headSum]
    grind

/-- One index accounts for at most the whole difference of two ordered averages. -/
theorem mass_mul_le_headSum_sub {f g : Nat → Int} (h : ∀ j, 0 < prof.mass j → g j ≤ f j)
    (j k : Nat) :
    prof.mass j * ((f j : Rat) - (g j : Rat)) ≤
      prof.headSum f (j + 1 + k) - prof.headSum g (j + 1 + k) := by
  induction k with
  | zero =>
    have := prof.headSum_le h j
    simp only [headSum]
    grind
  | succ k ih =>
    have hstep : prof.headSum f (j + 1 + k) - prof.headSum g (j + 1 + k) ≤
        prof.headSum f (j + 1 + (k + 1)) - prof.headSum g (j + 1 + (k + 1)) := by
      have hm : prof.mass (j + 1 + k) * (g (j + 1 + k) : Rat) ≤
          prof.mass (j + 1 + k) * (f (j + 1 + k) : Rat) := by
        cases Classical.em (0 < prof.mass (j + 1 + k)) with
        | inl hp =>
          exact Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (h _ hp))
            (Rat.le_of_lt hp)
        | inr hp =>
          have h0 : prof.mass (j + 1 + k) = 0 := by
            have := prof.mass_nonneg (j + 1 + k)
            have := Rat.not_lt.mp hp
            grind
          rw [h0]
          grind
      show _ ≤ (prof.headSum f (j + 1 + k) + _) - (prof.headSum g (j + 1 + k) + _)
      grind
    exact Rat.le_trans ih hstep

end ConcaveProfile

/-! ## Exponent functions -/

/-- An exponent at every index, equal to `lim` from `cutoff` on. -/
structure Exponents where
  expAt : Nat → Int
  lim : Int
  cutoff : Nat
  eventually : ∀ j, cutoff ≤ j → expAt j = lim

/-- The shift of the `m`-th power of the generator at index `j`. -/
def shift (m j : Nat) : Int := ((m * j : Nat) : Int)

theorem shift_zero (j : Nat) : shift 0 j = 0 := by simp [shift]

theorem shift_add (m n j : Nat) : shift (m + n) j = shift m j + shift n j := by
  simp only [shift, Nat.add_mul]
  omega

theorem shift_nonneg (m j : Nat) : 0 ≤ shift m j := Int.natCast_nonneg _

theorem le_shift {m : Nat} (hm : m ≠ 0) (j : Nat) : (j : Int) ≤ shift m j := by
  have h := Nat.mul_le_mul_right j (Nat.pos_of_ne_zero hm)
  simp only [shift]
  omega

namespace Exponents

/-- The constant exponent function. -/
def const (c : Int) : Exponents := ⟨fun _ => c, c, 0, fun _ _ => rfl⟩

/-- `π ^ s` adds `s` to every exponent. -/
def twist (s : Int) (A : Exponents) : Exponents :=
  ⟨fun j => A.expAt j + s, A.lim + s, A.cutoff, fun j h => by rw [A.eventually j h]⟩

/-- A cutoff that works for both the relative image and the relative preimage. -/
def common (A B : Exponents) : Nat := max A.cutoff B.cutoff + (B.lim - A.lim).toNat

/-- `t^m A + B`: the smaller exponent at each index. At infinity a positive power leaves `B`. -/
def mapSup (A : Exponents) (m : Nat) (B : Exponents) : Exponents where
  expAt j := min (A.expAt j + shift m j) (B.expAt j)
  lim := if m = 0 then min A.lim B.lim else B.lim
  cutoff := common A B
  eventually j h := by
    unfold common at h
    rw [A.eventually j (by omega), B.eventually j (by omega)]
    split
    · next hm => subst hm; rw [shift_zero]; omega
    · next hm => have := le_shift hm j; omega

/-- `A ∩ t^{-m} B`: the larger exponent at each index. At infinity a positive power leaves `A`. -/
def infComap (A : Exponents) (m : Nat) (B : Exponents) : Exponents where
  expAt j := max (A.expAt j) (B.expAt j - shift m j)
  lim := if m = 0 then max A.lim B.lim else A.lim
  cutoff := common A B
  eventually j h := by
    unfold common at h
    rw [A.eventually j (by omega), B.eventually j (by omega)]
    split
    · next hm => subst hm; rw [shift_zero]; omega
    · next hm => have := le_shift hm j; omega

end Exponents

namespace ConcaveProfile

variable (prof : ConcaveProfile)

/-- `t^m A ≤ B` on the indices that carry mass. -/
def Maps (A B : Exponents) (m : Nat) : Prop :=
  (∀ j, 0 < prof.mass j → B.expAt j ≤ A.expAt j + shift m j) ∧
    (m = 0 → prof.TailActive → B.lim ≤ A.lim)

/-- Agreement on the indices that carry mass. -/
def Agree (A B : Exponents) : Prop :=
  (∀ j, 0 < prof.mass j → A.expAt j = B.expAt j) ∧ (prof.TailActive → A.lim = B.lim)

/-- Minus the average exponent. -/
def logVol (A : Exponents) : Rat := -prof.mean A.expAt A.lim A.cutoff

theorem logVol_eq (A : Exponents) {K : Nat} (h : A.cutoff ≤ K) :
    prof.logVol A = -prof.mean A.expAt A.lim K := by
  rw [logVol, prof.mean_cutoff_le A.eventually h]

theorem Agree.symm {A B : Exponents} (h : prof.Agree A B) : prof.Agree B A :=
  ⟨fun j hj => (h.1 j hj).symm, fun ht => (h.2 ht).symm⟩

theorem Agree.maps {A B : Exponents} (h : prof.Agree A B) : prof.Maps A B 0 :=
  ⟨fun j hj => by rw [h.1 j hj, shift_zero]; omega, fun _ ht => by rw [h.2 ht]; omega⟩

theorem lim_mul_le {A B : Exponents} (h : prof.Maps A B 0) {K : Nat}
    (hK : prof.tail K = 0 ∨ prof.TailActive) :
    prof.tail K * (B.lim : Rat) ≤ prof.tail K * (A.lim : Rat) := by
  cases hK with
  | inl h0 => rw [h0]; grind
  | inr ha =>
    exact Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (h.2 rfl ha))
      (prof.tail_nonneg K)

theorem maps_zero_le {A B : Exponents} (h : prof.Maps A B 0) (j : Nat) (hj : 0 < prof.mass j) :
    B.expAt j ≤ A.expAt j := by
  have := h.1 j hj
  rwa [shift_zero, Int.add_zero] at this

theorem logVol_mono {A B : Exponents} (h : prof.Maps A B 0) : prof.logVol A ≤ prof.logVol B := by
  obtain ⟨K, hK, hT⟩ := prof.exists_cutoff (max A.cutoff B.cutoff)
  have h1 := prof.headSum_le (prof.maps_zero_le h) K
  have h2 := prof.lim_mul_le h hT
  rw [prof.logVol_eq A (K := K) (by omega), prof.logVol_eq B (K := K) (by omega)]
  simp only [mean]
  grind

theorem logVol_congr {A B : Exponents} (h : prof.Agree A B) : prof.logVol A = prof.logVol B :=
  Rat.le_antisymm (prof.logVol_mono h.maps) (prof.logVol_mono h.symm.maps)

/-- A mass-weighted inequality in the wrong direction forces equality. -/
theorem int_le_of_mul_sub_nonpos {w : Rat} (hw : 0 < w) {a b : Int}
    (h : w * ((a : Rat) - (b : Rat)) ≤ 0) : a ≤ b := by
  apply Int.not_lt.mp
  intro hlt
  have h1 : (b : Rat) < (a : Rat) := Rat.intCast_lt_intCast.mpr hlt
  have h2 : 0 < w * ((a : Rat) - (b : Rat)) := Rat.mul_pos hw (by grind)
  grind

/-- Nested lattices of equal volume agree on every index that carries mass. -/
theorem agree_of_logVol_le {A B : Exponents} (h : prof.Maps A B 0)
    (hv : prof.logVol B ≤ prof.logVol A) : prof.Agree A B := by
  have hle := prof.maps_zero_le h
  constructor
  · intro j hj
    obtain ⟨K, hK, hT⟩ := prof.exists_cutoff (max (j + 1) (max A.cutoff B.cutoff))
    obtain ⟨k, rfl⟩ := Nat.le.dest (show j + 1 ≤ K by omega)
    have h1 := prof.mass_mul_le_headSum_sub hle j k
    have h2 := prof.lim_mul_le h hT
    rw [prof.logVol_eq A (K := j + 1 + k) (by omega),
      prof.logVol_eq B (K := j + 1 + k) (by omega)] at hv
    simp only [mean] at hv
    exact Int.le_antisymm (int_le_of_mul_sub_nonpos hj (by grind)) (hle j hj)
  · intro ht
    let K := max A.cutoff B.cutoff
    have h1 := prof.headSum_le hle K
    rw [prof.logVol_eq A (K := K) (by omega), prof.logVol_eq B (K := K) (by omega)] at hv
    simp only [mean] at hv
    exact Int.le_antisymm (int_le_of_mul_sub_nonpos (ht K) (by grind)) (h.2 rfl ht)

theorem logVol_modular (A : Exponents) (m : Nat) (B : Exponents) :
    prof.logVol (A.mapSup m B) + prof.logVol (A.infComap m B) =
      prof.logVol A + prof.logVol B := by
  have hc : A.cutoff ≤ Exponents.common A B ∧ B.cutoff ≤ Exponents.common A B := by
    unfold Exponents.common; omega
  have h := prof.mean_add (f := (A.mapSup m B).expAt) (g := (A.infComap m B).expAt)
    (a := A.expAt) (b := B.expAt) (cf := (A.mapSup m B).lim) (cg := (A.infComap m B).lim)
    (ca := A.lim) (cb := B.lim)
    (fun j => by simp only [Exponents.mapSup, Exponents.infComap]; omega)
    (by simp only [Exponents.mapSup, Exponents.infComap]; split <;> omega)
    (Exponents.common A B)
  rw [prof.logVol_eq A hc.1, prof.logVol_eq B hc.2]
  show -prof.mean _ _ (Exponents.common A B) + -prof.mean _ _ (Exponents.common A B) = _
  grind

theorem logVol_twist (s : Int) (A : Exponents) :
    prof.logVol (A.twist s) = prof.logVol A - (s : Rat) := by
  have h := prof.mean_shift A.expAt A.lim s A.cutoff
  show -prof.mean (fun j => A.expAt j + s) (A.lim + s) A.cutoff = -prof.mean _ _ _ - _
  grind

theorem logVol_const (c : Int) : prof.logVol (Exponents.const c) = -(c : Rat) := by
  simp only [logVol, mean, Exponents.const, headSum, tail]
  grind

/-! ## The quotient -/

/-- Exponent functions up to agreement on mass. -/
def setoid : Setoid Exponents where
  r := prof.Agree
  iseqv :=
    { refl := fun _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
      symm := fun h => h.symm
      trans := fun h g => ⟨fun j hj => (h.1 j hj).trans (g.1 j hj),
        fun ht => (h.2 ht).trans (g.2 ht)⟩ }

/-- Lattices of the realizing place module. -/
def Lattice : Type := Quotient prof.setoid

/-- The class of an exponent function. -/
def toLattice (A : Exponents) : prof.Lattice := Quotient.mk prof.setoid A

theorem toLattice_eq {A B : Exponents} (h : prof.Agree A B) : prof.toLattice A = prof.toLattice B :=
  Quotient.sound h

theorem maps_congr {A B A' B' : Exponents} (hA : prof.Agree A A') (hB : prof.Agree B B')
    (m : Nat) : prof.Maps A B m = prof.Maps A' B' m := by
  apply propext
  constructor
  · intro h
    exact ⟨fun j hj => by rw [← hA.1 j hj, ← hB.1 j hj]; exact h.1 j hj,
      fun hm ht => by rw [← hA.2 ht, ← hB.2 ht]; exact h.2 hm ht⟩
  · intro h
    exact ⟨fun j hj => by rw [hA.1 j hj, hB.1 j hj]; exact h.1 j hj,
      fun hm ht => by rw [hA.2 ht, hB.2 ht]; exact h.2 hm ht⟩

theorem mapSup_congr {A B A' B' : Exponents} (hA : prof.Agree A A') (hB : prof.Agree B B')
    (m : Nat) : prof.Agree (A.mapSup m B) (A'.mapSup m B') :=
  ⟨fun j hj => by simp only [Exponents.mapSup, hA.1 j hj, hB.1 j hj],
    fun ht => by simp only [Exponents.mapSup, hA.2 ht, hB.2 ht]⟩

theorem infComap_congr {A B A' B' : Exponents} (hA : prof.Agree A A') (hB : prof.Agree B B')
    (m : Nat) : prof.Agree (A.infComap m B) (A'.infComap m B') :=
  ⟨fun j hj => by simp only [Exponents.infComap, hA.1 j hj, hB.1 j hj],
    fun ht => by simp only [Exponents.infComap, hA.2 ht, hB.2 ht]⟩

theorem twist_congr {A A' : Exponents} (hA : prof.Agree A A') (s : Int) :
    prof.Agree (A.twist s) (A'.twist s) :=
  ⟨fun j hj => by simp only [Exponents.twist, hA.1 j hj],
    fun ht => by simp only [Exponents.twist, hA.2 ht]⟩

end ConcaveProfile

/-! ## The realizing modules -/

/-- One arity of cardinality one. The matrix `m` stands for the power `t ^ m`. -/
def powAction : MatrixAction where
  Arity := Unit
  card := fun _ => 1
  Mat := fun _ _ => Nat
  idMat := fun _ => (0 : Nat)
  compMat := fun r s => Nat.add r s
  id_comp := fun t => Nat.zero_add t
  comp_id := fun t => Nat.add_zero t
  comp_assoc := fun r s t => Nat.add_assoc r s t

/-- The generator `t`. -/
def tGen : powAction.Mat () () := (1 : Nat)

/-- The line and its zero subspace. Every power of `t` is invertible on the generic fibre. -/
def lineRankModule : BareRankModule powAction where
  Obj := fun _ => Bool
  hom := fun {_ _} (S T : Bool) _ => S = false ∨ T = true
  mapSup := fun (S : Bool) _ (T : Bool) => S || T
  infComap := fun (S : Bool) _ (T : Bool) => S && T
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

/-- The whole line, as a subspace. -/
def line : lineRankModule.Obj () := true

theorem lineRankModule_val_false : lineRankModule.val (ι := ()) false = 0 := rfl

theorem lineRankModule_val_true : lineRankModule.val (ι := ()) true = 1 := rfl

theorem map_tGen_line : lineRankModule.map tGen line = line := rfl

namespace ConcaveProfile

variable (prof : ConcaveProfile)

/-- The place module of the profile. -/
def placeModule : BarePlaceModule powAction where
  Obj := fun _ => prof.Lattice
  hom := fun {_ _} (A B : prof.Lattice) (m : Nat) =>
    Quotient.liftOn₂ A B (fun A B => prof.Maps A B m)
      (fun _ _ _ _ hA hB => prof.maps_congr hA hB m)
  mapSup := fun (A : prof.Lattice) (m : Nat) (B : prof.Lattice) =>
    Quotient.liftOn₂ A B (fun A B => prof.toLattice (A.mapSup m B))
      (fun _ _ _ _ hA hB => prof.toLattice_eq (prof.mapSup_congr hA hB m))
  infComap := fun (A : prof.Lattice) (m : Nat) (B : prof.Lattice) =>
    Quotient.liftOn₂ A B (fun A B => prof.toLattice (A.infComap m B))
      (fun _ _ _ _ hA hB => prof.toLattice_eq (prof.infComap_congr hA hB m))
  val := fun (A : prof.Lattice) =>
    Quotient.liftOn A prof.logVol (fun _ _ h => prof.logVol_congr h)
  one_mem := by
    intro _ A
    induction A using Quotient.inductionOn
    exact ⟨fun j _ => by rw [show shift (powAction.idMat _) j = 0 from shift_zero j]; omega,
      fun _ _ => Int.le_refl _⟩
  mul_mem := by
    intro _ _ _ A B C (s : Nat) (t : Nat) hBC hAB
    induction A using Quotient.inductionOn
    induction B using Quotient.inductionOn
    induction C using Quotient.inductionOn
    show prof.Maps _ _ (s + t)
    refine ⟨fun j hj => ?_, fun hm ht => ?_⟩
    · rw [shift_add]
      have h1 := hBC.1 j hj
      have h2 := hAB.1 j hj
      omega
    · have hst : s = 0 ∧ t = 0 := Nat.add_eq_zero_iff.mp hm
      exact Int.le_trans (hBC.2 hst.1 ht) (hAB.2 hst.2 ht)
  mem_mapSup := by
    intro _ _ _ A B Y (s : Nat) (t : Nat)
    induction A using Quotient.inductionOn with | _ A
    induction B using Quotient.inductionOn with | _ B
    induction Y using Quotient.inductionOn with | _ Y
    show prof.Maps (A.mapSup t B) Y s ↔
      prof.Maps A Y (s + t) ∧ prof.Maps B Y s
    simp only [Maps, Exponents.mapSup, shift_add, Nat.add_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun j hj => by have := h1 j hj; omega, fun hm ht => ?_⟩,
        fun j hj => by have := h1 j hj; omega, fun hm ht => ?_⟩
      · have := h2 hm.1 ht
        rw [ite_eq_left hm.2] at this
        omega
      · have := h2 hm ht
        split at this <;> omega
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun j hj => by have := h1 j hj; have := h3 j hj; omega, fun hm ht => ?_⟩
      have := h4 hm ht
      split
      · next h0 => have := h2 ⟨hm, h0⟩ ht; omega
      · assumption
  mem_infComap := by
    intro _ _ _ A B X (s : Nat) (t : Nat)
    induction A using Quotient.inductionOn with | _ A
    induction B using Quotient.inductionOn with | _ B
    induction X using Quotient.inductionOn with | _ X
    show prof.Maps X (A.infComap t B) s ↔
      prof.Maps X A s ∧ prof.Maps X B (t + s)
    simp only [Maps, Exponents.infComap, shift_add, Nat.add_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun j hj => by have := h1 j hj; omega, fun hm ht => ?_⟩,
        fun j hj => by have := h1 j hj; omega, fun hm ht => ?_⟩
      · have := h2 hm ht
        split at this <;> omega
      · have := h2 hm.2 ht
        rw [ite_eq_left hm.1] at this
        omega
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun j hj => by have := h1 j hj; have := h3 j hj; omega, fun hm ht => ?_⟩
      have := h2 hm ht
      split
      · next h0 => have := h4 ⟨h0, hm⟩ ht; omega
      · assumption
  val_mono := by
    intro _ A B h
    induction A using Quotient.inductionOn
    induction B using Quotient.inductionOn
    exact prof.logVol_mono h
  modular := by
    intro _ _ A t B
    induction A using Quotient.inductionOn
    induction B using Quotient.inductionOn
    exact prof.logVol_modular _ t _
  eq_of_val_le := by
    intro _ A B h1 h2
    induction A using Quotient.inductionOn
    induction B using Quotient.inductionOn
    exact prof.toLattice_eq (prof.agree_of_logVol_le h1 h2)
  Arity1 := ()
  arity1_card := rfl
  basePow := fun _ => prof.toLattice (Exponents.const 0)
  twist := fun _ s (A : prof.Lattice) =>
    Quotient.liftOn A (fun A => prof.toLattice (A.twist s))
      (fun _ _ h => prof.toLattice_eq (prof.twist_congr h s))
  twist_zero := by
    intro _ A
    induction A using Quotient.inductionOn
    exact prof.toLattice_eq ⟨fun j _ => Int.add_zero _, fun _ => Int.add_zero _⟩
  twist_add := by
    intro _ s t A
    induction A using Quotient.inductionOn
    exact prof.toLattice_eq ⟨fun j _ => by simp only [Exponents.twist]; omega,
      fun _ => by simp only [Exponents.twist]; omega⟩
  twist_hom := by
    intro _ _ s A B t h
    induction A using Quotient.inductionOn
    induction B using Quotient.inductionOn
    exact ⟨fun j hj => by have := h.1 j hj; simp only [Exponents.twist]; omega,
      fun hm ht => by have := h.2 hm ht; simp only [Exponents.twist]; omega⟩
  val_basePow := by
    intro _
    exact prof.logVol_const 0
  val_twist := by
    intro _ s A
    induction A using Quotient.inductionOn with | _ A
    show prof.logVol (A.twist s) = prof.logVol A - (s : Rat) * ((1 : Nat) : Rat)
    rw [prof.logVol_twist]
    grind
  twist_basePow_le := by
    intro _
    exact ⟨fun j _ => by
        rw [show shift (powAction.idMat _) j = 0 from shift_zero j]
        simp only [Exponents.twist, Exponents.const]; omega,
      fun _ _ => by simp only [Exponents.twist, Exponents.const]; omega⟩

/-- The exponent of the lattice of a subspace: the line keeps `o`, zero gives the ball. -/
def latExp (S : Bool) (n : Nat) : Int :=
  match S with
  | false => (n : Int)
  | true => 0

/-- The integral structure of the profile. Every power of `t` is integral. -/
def integralStructure :
    BareIntegralStructure powAction prof.placeModule lineRankModule where
  integral := fun _ => True
  lat := fun {_} (S : Bool) (n : Nat) => prof.toLattice (Exponents.const (latExp S n))
  isRay := by
    intro _ S k n l
    refine prof.toLattice_eq ⟨fun j _ => ?_, fun _ => ?_⟩
    · show min (max (0 : Int) (latExp S (k + n + l) + -(k : Int) - shift 0 j) + shift 0 j)
        (0 + (n : Int)) = latExp S n
      rw [shift_zero]
      cases S <;> simp only [latExp] <;> omega
    · show min (max (0 : Int) (latExp S (k + n + l) + -(k : Int))) (0 + (n : Int)) = latExp S n
      cases S <;> simp only [latExp] <;> omega
  val_lat := by
    intro _ S n
    show prof.logVol (Exponents.const (latExp S n)) = _
    rw [prof.logVol_const]
    cases S
    · show -(((n : Int) : Int) : Rat) = (n : Rat) * (0 - ((1 : Nat) : Rat))
      rw [Rat.intCast_natCast]
      grind
    · show -((0 : Int) : Rat) = (n : Rat) * (1 - ((1 : Nat) : Rat))
      grind
  isLax := by
    intro _ _ S T t _ hT n
    have h : latExp T n ≤ latExp S n := by
      cases S <;> cases T
      · exact Int.le_refl _
      · exact Int.natCast_nonneg n
      · exact absurd hT (by simp [lineRankModule])
      · exact Int.le_refl _
    exact ⟨fun j _ => by
        have := shift_nonneg t j
        show latExp T n ≤ latExp S n + shift t j
        omega, fun _ _ => h⟩

theorem tGen_integral : prof.integralStructure.integral tGen := trivial

/-! ## The index of the generator -/

theorem mean_min (n : Nat) : prof.mean (fun j => min (j : Int) n) n n = partialSum prof.Δ n := by
  have h : ∀ k, k ≤ n →
      prof.headSum (fun j => min (j : Int) n) k + prof.tail k * (k : Rat) =
        partialSum prof.Δ k := by
    intro k
    induction k with
    | zero => intro _; simp only [headSum, partialSum]; grind
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hm : min (k : Int) n = (k : Int) := by omega
      simp only [headSum, partialSum, hm, mass, Rat.intCast_natCast]
      rw [← ih]
      show _ + (prof.tail k - prof.Δ k) * _ + prof.Δ k * _ = _
      push_cast
      grind
  have := h n (Nat.le_refl n)
  simp only [mean, Rat.intCast_natCast]
  exact this

/-- **Realization**: the index of `t` on the line at depth `n` is `Δ 0 + ⋯ + Δ (n - 1)`. -/
theorem realize_truncatedIndex_eq (n : Nat) :
    prof.integralStructure.truncatedIndex tGen line n = partialSum prof.Δ n := by
  show prof.logVol (Exponents.const 0) -
    prof.logVol ((Exponents.const 0).mapSup 1 ((Exponents.const 0).twist n)) = _
  have e : prof.logVol ((Exponents.const 0).mapSup 1 ((Exponents.const 0).twist n)) =
      -prof.mean (fun j => min (j : Int) n) n n := by
    rw [prof.logVol_eq _ (K := n) (by
      simp only [Exponents.mapSup, Exponents.common, Exponents.const, Exponents.twist]; omega)]
    have hf : ((Exponents.const 0).mapSup 1 ((Exponents.const 0).twist n)).expAt =
        fun j : Nat => min (j : Int) n := by
      funext j
      simp only [Exponents.mapSup, Exponents.const, Exponents.twist, shift, Nat.one_mul,
        Int.zero_add]
    have hl : ((Exponents.const 0).mapSup 1 ((Exponents.const 0).twist n)).lim = (n : Int) := by
      simp [Exponents.mapSup, Exponents.const, Exponents.twist]
    rw [hf, hl]
  rw [e, prof.mean_min, prof.logVol_const]
  grind

/-- The depth steps of the realizing model are the given profile. -/
theorem realize_depthStep_eq (n : Nat) :
    depthStep prof.integralStructure tGen line n = prof.Δ n := by
  unfold depthStep
  rw [prof.realize_truncatedIndex_eq, prof.realize_truncatedIndex_eq]
  simp only [partialSum]
  grind

/-- The realizing model as a single place of weight one. -/
def places : List (WeightedPlace lineRankModule) :=
  [⟨prof.placeModule, prof.integralStructure, 1, by decide⟩]

theorem places_allIntegral : allIntegral prof.places tGen := by
  intro p hp
  cases hp with
  | head => exact prof.tGen_integral
  | tail _ h => cases h

theorem realize_totalTruncatedIndex_eq (n : Nat) :
    totalTruncatedIndex prof.places tGen line n = partialSum prof.Δ n := by
  simp only [places, totalTruncatedIndex]
  rw [prof.realize_truncatedIndex_eq]
  grind

end ConcaveProfile

/-! ## The realization theorems -/

/-- **Sharp converse.** Every normalized concave profile is the depth profile of an integral
matrix on a line, in one explicit model. -/
theorem realize_concave_profile (prof : ConcaveProfile) :
    ∃ (M : MatrixAction) (ι : M.Arity) (P : BarePlaceModule M) (R : BareRankModule M)
      (L : BareIntegralStructure M P R) (t : M.Mat ι ι) (S : R.Obj ι),
      M.card ι = 1 ∧ L.integral t ∧ R.map t S = S ∧ R.val S = 1 ∧
      (∀ n, L.truncatedIndex t S n = partialSum prof.Δ n) ∧
      (∀ n, depthStep L t S n = prof.Δ n) :=
  ⟨powAction, (), prof.placeModule, lineRankModule, prof.integralStructure, tGen, line,
    rfl, prof.tGen_integral, map_tGen_line, lineRankModule_val_true,
    prof.realize_truncatedIndex_eq, prof.realize_depthStep_eq⟩

/-- **Classification.** A rational sequence is the depth profile of an integral matrix whose
image has dimension at most one exactly when it is nonnegative, nonincreasing and at most one. -/
theorem depth_spectrum_classification (Δ : Nat → Rat) :
    (∃ (M : MatrixAction) (ι κ : M.Arity) (P : BarePlaceModule M) (R : BareRankModule M)
      (L : BareIntegralStructure M P R) (t : M.Mat κ ι) (S : R.Obj ι),
      L.integral t ∧ R.val (R.map t S) ≤ 1 ∧ ∀ n, depthStep L t S n = Δ n) ↔
    (∀ n, 0 ≤ Δ n) ∧ (∀ n, Δ (n + 1) ≤ Δ n) ∧ Δ 0 ≤ 1 := by
  constructor
  · rintro ⟨M, ι, κ, P, R, L, t, S, ht, hr, h⟩
    refine ⟨fun n => ?_, fun n => ?_, ?_⟩
    · rw [← h]; exact (depthStep_bounds L t S ht n).1
    · rw [← h, ← h]; exact depthStep_antitone L t S ht n
    · rw [← h]; exact Rat.le_trans (depthStep_bounds L t S ht 0).2 hr
  · rintro ⟨h0, h1, h2⟩
    let prof : ConcaveProfile := ⟨Δ, h0, h1, h2⟩
    exact ⟨powAction, (), (), prof.placeModule, lineRankModule, prof.integralStructure, tGen,
      line, prof.tGen_integral, Rat.le_refl, prof.realize_depthStep_eq⟩

/-- Heights on the rational line, with one presentation of height budget exactly `B`. -/
def budgetHeight (B : Rat) : BareAdelicHeight where
  DefObj := Rat
  directSum := fun A A' => A + A'
  η := fun A => A
  η_add := fun _ _ => rfl
  Presentation := Unit
  source := fun _ => B
  kernel := fun _ => 0
  logDenom := fun _ => 0
  dimS := fun _ => 1
  index := fun _ => B
  hadamardSize := fun _ => 0
  η_kernel_add_index_le := fun _ => by grind

/-- The presentation of `budgetHeight B`. -/
def budgetPresentation (B : Rat) : (budgetHeight B).Presentation := ()

/-- **Uniform height budget.** If `B` bounds every partial sum of the profile, the realizing
model carries a height and a presentation whose index bounds the loss at every depth and whose
height budget is exactly `B`. The last clause is the upstream height bound applied to it. -/
theorem realize_with_height_bound (prof : ConcaveProfile) (B : Rat)
    (hB : ∀ n, partialSum prof.Δ n ≤ B) :
    ∃ (H : BareAdelicHeight) (Q : H.Presentation),
      (∀ n, totalTruncatedIndex prof.places tGen line n ≤ H.index Q) ∧
      H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q) = B ∧
      ∀ n, totalTruncatedIndex prof.places tGen line n ≤
        H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q) := by
  have h : ∀ n, totalTruncatedIndex prof.places tGen line n ≤
      (budgetHeight B).index (budgetPresentation B) := by
    intro n
    rw [prof.realize_totalTruncatedIndex_eq]
    exact hB n
  refine ⟨budgetHeight B, budgetPresentation B, h, ?_,
    (budgetHeight B).totalTruncatedIndex_le_of_height_bound prof.places tGen line
      (budgetPresentation B) h⟩
  show B + 0 - 0 = B
  grind

end DepthSpectrum
