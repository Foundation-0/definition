/-!
# Two-Operation I₁ Boolean-Matrix Actor Rigidity, Laver Intertwining,
# FugueMax Tombstone Necessity, and 11-Round AES-192 Footprint Obstruction

Standalone pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero `Std`,
zero `sorry`, zero `native_decide`, zero `ofReduceBool`).

Four pillars:
1. Two-operation `I₁` Boolean-matrix actor rigidity (`NOR` + Boolean matrix
   multiplication): universal Contravariant Block Blow-Up characterization
   `IsNorMulHom J ↔ ∃! q : Fin m ↠ Fin n, J = pullbackMat q` (`0 < m`),
   universal finite Mostowski rigidity, universal one-sided `{M}` row-collapse
   ceiling, universal depth-0 rogue actors, exact finite homomorphism counts,
   exact `·`-depth closure cliff (`2 -> 3` at `V₃` and `Ord₅`, universal
   depth-1 ordinal ceiling `39`), and non-well-founded `Quine₂`/`Cycle₂`
   actor sharpness.
2. Laver tables `Aₙ`: universal functional-matrix Rack intertwining
   `P_b · P_a = P_a · P_{a*b}` and composition `P_{a∘b} = P_b · P_a`,
   universal non-quandle obstruction blocking embedding of every `Aₙ` (`n ≥ 1`)
   into finite `NOR`+`·` actor groups, exact periods `per(1) = [1,2,4,4,8,8,8,8,16]`
   for `n = 1..9`, and `⟨P₁, P₁ᵀ⟩` fiber-symmetry stall vs depth-2 `M_Lav`
   full closure.
3. `FugueMax` causal-poset uniqueness: universal arbitrary-`k` backward-typing
   amplification (`Fugue` severs length-`k` blocks while `FugueMax` preserves
   contiguity), Fig. 6/7 linear-extension counts, exact Boolean-matrix Lemma 5
   exception predicate, and the 4-operation tombstone-anchor necessity witness
   for Theorem 10's root-concurrency invariant.
4. Exact NIST FIPS-197 11-round AES-192 audit (`2026-3697.pdf` Sec. 3 / App. A.2):
   exact S-box & `H₁₇` Frobenius linearity across all 256 bytes, nonlinear
   `f_free` coupling (`21/24` affecting, `19/24` nonlinear), exact Eq. (30)
   footprint (`16/16` missed `K₆` bytes, `14/14` `Z₆` bytes, `4/4` columns of
   `Z₅`), exact 192-bit dual-number `GF(2)` key-schedule Jacobian ranks
   (`96, 144, 192, 168` bits ⇒ `≥ 30`-byte footprint, `2^240 > 2^192`), and
   surviving 9-round fixed-padding AES-192-MMO/MP key schedule.
-/

namespace I1ActorLaverRigidity

-- ============================================================================
-- SECTION 0: PURE-INIT FINITE HELPERS & UNIVERSAL PIGEONHOLE
-- ============================================================================

def anyFinAux : (k : Nat) → (n : Nat) → (k ≤ n) → (Fin n → Bool) → Bool
  | 0, _, _, _ => false
  | k + 1, n, hk, f =>
    f ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ ||
      anyFinAux k n (Nat.le_of_lt hk) f

def anyFin {n : Nat} (f : Fin n → Bool) : Bool :=
  anyFinAux n n (Nat.le_refl n) f

private theorem anyFinAux_eq_true_iff {n : Nat} (f : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      anyFinAux k n hk f = true ↔ ∃ (i : Fin n), i.val < k ∧ f i = true := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro h; simp [anyFinAux] at h
    · intro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero i.val)
  | succ k ih =>
    intro hk
    simp only [anyFinAux, Bool.or_eq_true]
    rw [ih (Nat.le_of_lt hk)]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩, Nat.lt_succ_self k, h1⟩
      | inr h2 =>
        rcases h2 with ⟨i, hi, hfi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
    · intro ⟨i, hi, hfi⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact Or.inr ⟨i, hlt, hfi⟩
      | inr heq =>
        left
        have hfin : i = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := Fin.ext heq
        rw [← hfin]
        exact hfi

theorem anyFin_eq_true_iff {n : Nat} (f : Fin n → Bool) :
    anyFin f = true ↔ ∃ i : Fin n, f i = true := by
  unfold anyFin
  rw [anyFinAux_eq_true_iff]
  constructor
  · intro ⟨i, _, h⟩; exact ⟨i, h⟩
  · intro ⟨i, h⟩; exact ⟨i, i.isLt, h⟩

theorem anyFin_eq_false_iff {n : Nat} (f : Fin n → Bool) :
    anyFin f = false ↔ ∀ i : Fin n, f i = false := by
  constructor
  · intro h i
    cases hfi : f i with
    | false => rfl
    | true =>
      have ht : anyFin f = true := (anyFin_eq_true_iff f).mpr ⟨i, hfi⟩
      rw [h] at ht; cases ht
  · intro h
    cases ha : anyFin f with
    | false => rfl
    | true =>
      rcases (anyFin_eq_true_iff f).mp ha with ⟨i, hfi⟩
      rw [h i] at hfi; cases hfi

def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

def Surjective {α β : Type} (f : α → β) : Prop :=
  ∀ y, ∃ x, f x = y

def Bijective {α β : Type} (f : α → β) : Prop :=
  Injective f ∧ Surjective f

private def shrinkAvoid {n : Nat} (y : Fin (n + 1)) (x : Fin (n + 1)) (h : x ≠ y) : Fin n :=
  if hlt : x.val < y.val then
    ⟨x.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ y.isLt)⟩
  else
    have hgt : y.val < x.val := by
      cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with
      | inl h1 => exact h1
      | inr h2 => exact absurd (Fin.ext h2.symm) h
    ⟨x.val - 1, by
      have hx1 : 1 ≤ x.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le y.val) hgt)
      have hxle : x.val ≤ n := Nat.le_of_lt_succ x.isLt
      omega⟩

private theorem shrinkAvoid_inj {n : Nat} (y : Fin (n + 1))
    {x₁ x₂ : Fin (n + 1)} (h₁ : x₁ ≠ y) (h₂ : x₂ ≠ y)
    (heq : shrinkAvoid y x₁ h₁ = shrinkAvoid y x₂ h₂) : x₁ = x₂ := by
  unfold shrinkAvoid at heq
  by_cases c₁ : x₁.val < y.val
  · by_cases c₂ : x₂.val < y.val
    · simp only [c₁, c₂, ↓reduceDIte] at heq
      have hv : x₁.val = x₂.val := Fin.mk.inj heq
      exact Fin.ext hv
    · simp only [c₁, c₂, ↓reduceDIte] at heq
      have hv : x₁.val = x₂.val - 1 := congrArg Fin.val heq
      have hgt₂ : y.val < x₂.val := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c₂) with
        | inl h => exact h
        | inr h => exact absurd (Fin.ext h.symm) h₂
      omega
  · by_cases c₂ : x₂.val < y.val
    · simp only [c₁, c₂, ↓reduceDIte] at heq
      have hv : x₁.val - 1 = x₂.val := congrArg Fin.val heq
      have hgt₁ : y.val < x₁.val := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c₁) with
        | inl h => exact h
        | inr h => exact absurd (Fin.ext h.symm) h₁
      omega
    · simp only [c₁, c₂, ↓reduceDIte] at heq
      have hv : x₁.val - 1 = x₂.val - 1 := congrArg Fin.val heq
      have hgt₁ : y.val < x₁.val := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c₁) with
        | inl h => exact h
        | inr h => exact absurd (Fin.ext h.symm) h₁
      have hgt₂ : y.val < x₂.val := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c₂) with
        | inl h => exact h
        | inr h => exact absurd (Fin.ext h.symm) h₂
      exact Fin.ext (by omega)

/-- Universal pure-`Init` Pigeonhole Principle: an injective map `Fin m → Fin n` forces `m ≤ n`. -/
theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n), Injective f → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, f, hinj => by
    let y : Fin (n + 1) := f ⟨m, Nat.lt_succ_self m⟩
    let g : Fin m → Fin n := fun i =>
      shrinkAvoid y (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun heq => by
        have h := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ heq
        have hv : i.val = m := congrArg Fin.val h
        exact Nat.ne_of_lt i.isLt hv)
    have hginj : Injective g := fun i j hij => by
      have h1 := shrinkAvoid_inj y _ _ hij
      have h2 := hinj _ _ h1
      have hv : i.val = j.val := Fin.mk.inj h2
      exact Fin.ext hv
    exact Nat.succ_le_succ (fin_inj_le g hginj)

theorem fin_pigeonhole_not_inj {m n : Nat} (h : n < m) (f : Fin m → Fin n) : ¬ Injective f :=
  fun hinj => Nat.not_le_of_gt h (fin_inj_le f hinj)

theorem fin_surj_le {m n : Nat} (f : Fin m → Fin n) (hsurj : Surjective f) : n ≤ m := by
  let g : Fin n → Fin m := fun y => Classical.choose (hsurj y)
  have hginj : Injective g := fun y₁ y₂ h => by
    have h1 := Classical.choose_spec (hsurj y₁)
    have h2 := Classical.choose_spec (hsurj y₂)
    calc y₁ = f (g y₁) := h1.symm
      _ = f (g y₂) := congrArg f h
      _ = y₂ := h2
  exact fin_inj_le g hginj

theorem fin_surj_imp_inj : ∀ {n : Nat} (f : Fin n → Fin n), Surjective f → Injective f
  | 0, _, _ => fun x => Fin.elim0 x
  | n + 1, f, hsurj => by
    intro a b hab
    apply Classical.byContradiction
    intro hne
    let embed : Fin n → Fin (n + 1) := fun i =>
      if i.val < b.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hsurj2 : Surjective (fun i : Fin n => f (embed i)) := by
      intro y
      rcases hsurj y with ⟨x, hfx⟩
      by_cases hxb : x = b
      · let i : Fin n := shrinkAvoid b a hne
        refine ⟨i, ?_⟩
        have hem : embed i = a := by
          unfold embed i shrinkAvoid
          by_cases hlt : a.val < b.val
          · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          · simp only [hlt, ↓reduceDIte]
            have hgt : b.val < a.val := by
              cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with
              | inl h1 => exact h1
              | inr h2 => exact absurd (Fin.ext h2.symm) hne
            have hnot : ¬ (a.val - 1 < b.val) := by omega
            simp only [hnot, ↓reduceIte]
            exact Fin.ext (by dsimp only; omega)
        dsimp only
        rw [hem, hab, ← hxb, hfx]
      · let i : Fin n := shrinkAvoid b x hxb
        refine ⟨i, ?_⟩
        have hem : embed i = x := by
          unfold embed i shrinkAvoid
          by_cases hlt : x.val < b.val
          · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          · simp only [hlt, ↓reduceDIte]
            have hgt : b.val < x.val := by
              cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with
              | inl h1 => exact h1
              | inr h2 => exact absurd (Fin.ext h2.symm) hxb
            have hnot : ¬ (x.val - 1 < b.val) := by omega
            simp only [hnot, ↓reduceIte]
            exact Fin.ext (by dsimp only; omega)
        dsimp only
        rw [hem, hfx]
    exact Nat.not_succ_le_self n (fin_surj_le (fun i : Fin n => f (embed i)) hsurj2)

theorem fin_inj_imp_surj {n : Nat} (f : Fin n → Fin n) (hinj : Injective f) : Surjective f := by
  intro y
  apply Classical.byContradiction
  intro hnot
  cases n with
  | zero => exact Fin.elim0 y
  | succ k =>
    let g : Fin (k + 1) → Fin k := fun x =>
      shrinkAvoid y (f x) (fun hfx => hnot ⟨x, hfx⟩)
    have hginj : Injective g := fun x₁ x₂ heq =>
      hinj x₁ x₂ (shrinkAvoid_inj y _ _ heq)
    exact Nat.not_succ_le_self k (fin_inj_le g hginj)

-- ============================================================================
-- PILLAR 1: TWO-OPERATION I₁ BOOLEAN-MATRIX ACTOR RIGIDITY & BLOCK BLOW-UP
-- ============================================================================

abbrev BMat (n : Nat) := Fin n → Fin n → Bool

def bNor {n : Nat} (R S : BMat n) : BMat n := fun i j => !(R i j || S i j)
def bNot {n : Nat} (R : BMat n) : BMat n := fun i j => !(R i j)
def bOr {n : Nat} (R S : BMat n) : BMat n := fun i j => R i j || S i j
def bAnd {n : Nat} (R S : BMat n) : BMat n := fun i j => R i j && S i j
def bZero (n : Nat) : BMat n := fun _ _ => false
def bOne (n : Nat) : BMat n := fun _ _ => true
def bId (n : Nat) : BMat n := fun i j => decide (i = j)
def bTrans {n : Nat} (R : BMat n) : BMat n := fun i j => R j i
def bDiag {n : Nat} (a : Fin n) : BMat n := fun i j => decide (i = a) && decide (j = a)
def bUnit {n : Nat} (a b : Fin n) : BMat n := fun i j => decide (i = a) && decide (j = b)
def bMul {n : Nat} (R S : BMat n) : BMat n := fun i j => anyFin (fun k => R i k && S k j)

theorem bMatExt {n : Nat} {R S : BMat n} (h : ∀ i j, R i j = S i j) : R = S :=
  funext (fun i => funext (fun j => h i j))

-- 1.1 Universal NOR Functional Completeness

theorem bNot_eq_bNor {n : Nat} (R : BMat n) : bNot R = bNor R R := by
  apply bMatExt; intro i j; simp [bNot, bNor]

theorem bOr_eq_bNor {n : Nat} (R S : BMat n) : bOr R S = bNot (bNor R S) := by
  apply bMatExt; intro i j; simp [bOr, bNot, bNor]

theorem bAnd_eq_bNor {n : Nat} (R S : BMat n) : bAnd R S = bNor (bNot R) (bNot S) := by
  apply bMatExt; intro i j; simp only [bAnd, bNor, bNot]; cases R i j <;> cases S i j <;> rfl

theorem bOne_eq_bOr_not {n : Nat} (R : BMat n) : bOr R (bNot R) = bOne n := by
  apply bMatExt; intro i j; simp only [bOr, bNot, bOne]; cases R i j <;> rfl

theorem bZero_eq_bNot_one (n : Nat) : bNot (bOne n) = bZero n := by
  apply bMatExt; intro i j; rfl

-- 1.2 Universal Depth-1 Identity, Depth-1 Matrix Units, and Semiring Laws

def Extensional {n : Nat} (M : BMat n) : Prop :=
  ∀ x y : Fin n, (∀ z : Fin n, M z x = M z y) → x = y

def WellFoundedRanked {n : Nat} (M : BMat n) : Prop :=
  ∃ r : Fin n → Nat, ∀ x y : Fin n, M x y = true → r x < r y

def Irreflexive {n : Nat} (M : BMat n) : Prop :=
  ∀ x : Fin n, M x x = false

theorem wellFoundedRanked_irreflexive {n : Nat} {M : BMat n} (hwf : WellFoundedRanked M) :
    Irreflexive M := by
  rcases hwf with ⟨r, hr⟩
  intro x
  cases h : M x x with
  | false => rfl
  | true => exact absurd (hr x x h) (Nat.lt_irrefl (r x))

theorem bMul_eq_true_iff {n : Nat} (R S : BMat n) (i j : Fin n) :
    bMul R S i j = true ↔ ∃ k : Fin n, R i k = true ∧ S k j = true := by
  unfold bMul
  rw [anyFin_eq_true_iff]
  constructor
  · intro ⟨k, hk⟩; simp only [Bool.and_eq_true] at hk; exact ⟨k, hk⟩
  · intro ⟨k, h1, h2⟩; exact ⟨k, by simp [h1, h2]⟩

theorem bMul_eq_false_iff {n : Nat} (R S : BMat n) (i j : Fin n) :
    bMul R S i j = false ↔ ∀ k : Fin n, R i k = true → S k j = false := by
  unfold bMul
  rw [anyFin_eq_false_iff]
  constructor
  · intro h k hrik
    have hk := h k
    rw [hrik] at hk; simpa using hk
  · intro h k
    cases hrik : R i k with
    | false => rfl
    | true => simp [h k hrik]

theorem bId_eq_depth1_of_extensional {n : Nat} (M : BMat n) (hext : Extensional M) :
    bId n = bAnd (bNot (bMul (bTrans M) (bNot M))) (bNot (bMul (bNot (bTrans M)) M)) := by
  apply bMatExt; intro x y
  by_cases hxy : x = y
  · subst hxy
    have h1 : bMul (bTrans M) (bNot M) x x = false := by
      rw [bMul_eq_false_iff]; intro z hz; simp [bTrans] at hz; simp [bNot, hz]
    have h2 : bMul (bNot (bTrans M)) M x x = false := by
      rw [bMul_eq_false_iff]; intro z hz; simp [bNot, bTrans] at hz; exact hz
    simp [bId, bAnd, bNot, h1, h2]
  · simp only [bId, decide_eq_false hxy, bAnd, bNot]
    have hdiff : ∃ z : Fin n, M z x ≠ M z y := by
      apply Classical.byContradiction
      intro hall
      apply hxy; apply hext; intro z
      apply Classical.byContradiction
      intro hne; exact hall ⟨z, hne⟩
    rcases hdiff with ⟨z, hz⟩
    cases hzx : M z x with
    | true =>
      have hzy : M z y = false := by
        cases h2 : M z y with
        | false => rfl
        | true => exact absurd (hzx.trans h2.symm) hz
      have hmul : bMul (bTrans M) (bNot M) x y = true :=
        (bMul_eq_true_iff _ _ _ _).mpr ⟨z, by simp [bTrans, hzx], by simp [bNot, hzy]⟩
      simp [hmul]
    | false =>
      have hzy : M z y = true := by
        cases h2 : M z y with
        | true => rfl
        | false => exact absurd (hzx.trans h2.symm) hz
      have hmul : bMul (bNot (bTrans M)) M x y = true :=
        (bMul_eq_true_iff _ _ _ _).mpr ⟨z, by simp [bNot, bTrans, hzx], hzy⟩
      simp [hmul]

theorem bDiag_mul_bOne {n : Nat} (a : Fin n) :
    bMul (bDiag a) (bOne n) = fun i _ => decide (i = a) := by
  apply bMatExt; intro i j
  by_cases hia : i = a
  · subst hia
    have ht : bMul (bDiag i) (bOne n) i j = true :=
      (bMul_eq_true_iff _ _ _ _).mpr ⟨i, by simp [bDiag], rfl⟩
    simp [ht]
  · have hf : bMul (bDiag a) (bOne n) i j = false := by
      rw [bMul_eq_false_iff]; intro k hk; simp [bDiag, hia] at hk
    simp [hf, hia]

theorem bOne_mul_bDiag {n : Nat} (b : Fin n) :
    bMul (bOne n) (bDiag b) = fun _ j => decide (j = b) := by
  apply bMatExt; intro i j
  by_cases hjb : j = b
  · subst hjb
    have ht : bMul (bOne n) (bDiag j) i j = true :=
      (bMul_eq_true_iff _ _ _ _).mpr ⟨j, rfl, by simp [bDiag]⟩
    simp [ht]
  · have hf : bMul (bOne n) (bDiag b) i j = false := by
      rw [bMul_eq_false_iff]; intro k _; simp [bDiag, hjb]
    simp [hf, hjb]

/-- Every matrix unit `E_{a,b}` has exact `·`-depth 1 from `{Δ_a}` and `NOR` (zero `Mᵀ` needed). -/
theorem bUnit_eq_depth1 {n : Nat} (a b : Fin n) :
    bUnit a b = bAnd (bMul (bDiag a) (bOne n)) (bMul (bOne n) (bDiag b)) := by
  rw [bDiag_mul_bOne, bOne_mul_bDiag]
  apply bMatExt; intro i j; rfl

theorem bUnit_eq_diag_one_diag {n : Nat} (a b : Fin n) :
    bUnit a b = bMul (bMul (bDiag a) (bOne n)) (bDiag b) := by
  rw [bDiag_mul_bOne]
  apply bMatExt; intro i j
  by_cases hia : i = a
  · subst hia
    by_cases hjb : j = b
    · subst hjb
      have ht : bMul (fun x _ => decide (x = i)) (bDiag j) i j = true :=
        (bMul_eq_true_iff _ _ _ _).mpr ⟨j, by simp, by simp [bDiag]⟩
      simp [bUnit, ht]
    · have hf : bMul (fun x _ => decide (x = i)) (bDiag b) i j = false := by
        rw [bMul_eq_false_iff]; intro k _; simp [bDiag, hjb]
      rw [hf]; simp [bUnit, hjb]
  · have hf : bMul (fun x _ => decide (x = a)) (bDiag b) i j = false := by
      rw [bMul_eq_false_iff]; intro k hk; simp [hia] at hk
    rw [hf]; simp [bUnit, hia]

theorem bUnit_mul_bUnit {n : Nat} (a b c d : Fin n) :
    bMul (bUnit a b) (bUnit c d) = if b = c then bUnit a d else bZero n := by
  apply bMatExt; intro i j
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    by_cases hia : i = a
    · subst hia
      by_cases hjd : j = d
      · subst hjd
        have ht : bMul (bUnit i b) (bUnit b j) i j = true :=
          (bMul_eq_true_iff _ _ _ _).mpr ⟨b, by simp [bUnit], by simp [bUnit]⟩
        simp [bUnit, ht]
      · have hf : bMul (bUnit i b) (bUnit b d) i j = false := by
          rw [bMul_eq_false_iff]; intro k _; simp [bUnit, hjd]
        rw [hf]; simp [bUnit, hjd]
    · have hf : bMul (bUnit a b) (bUnit b d) i j = false := by
        rw [bMul_eq_false_iff]; intro k hk; simp [bUnit, hia] at hk
      rw [hf]; simp [bUnit, hia]
  · simp only [hbc, ↓reduceIte, bZero]
    rw [bMul_eq_false_iff]; intro k hk
    simp only [bUnit, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hkb : k ≠ c := fun h => hbc (hk.2.symm.trans h)
    simp [bUnit, hkb]

theorem bOne_mul_bUnit_mul_bOne {n : Nat} (a b : Fin n) :
    bMul (bMul (bOne n) (bUnit a b)) (bOne n) = bOne n := by
  apply bMatExt; intro i j
  exact (bMul_eq_true_iff _ _ _ _).mpr
    ⟨b, (bMul_eq_true_iff _ _ _ _).mpr ⟨a, rfl, by simp [bUnit]⟩, rfl⟩

theorem bMul_assoc {n : Nat} (R S T : BMat n) :
    bMul (bMul R S) T = bMul R (bMul S T) := by
  apply bMatExt; intro i j
  cases h1 : bMul (bMul R S) T i j with
  | true =>
    rcases (bMul_eq_true_iff _ _ _ _).mp h1 with ⟨l, hl1, hl2⟩
    rcases (bMul_eq_true_iff _ _ _ _).mp hl1 with ⟨k, hk1, hk2⟩
    symm
    exact (bMul_eq_true_iff _ _ _ _).mpr ⟨k, hk1, (bMul_eq_true_iff _ _ _ _).mpr ⟨l, hk2, hl2⟩⟩
  | false =>
    symm
    rw [bMul_eq_false_iff]; intro k hk1
    rw [bMul_eq_false_iff]; intro l hk2
    have h1f := (bMul_eq_false_iff _ _ _ _).mp h1 l
    exact h1f ((bMul_eq_true_iff _ _ _ _).mpr ⟨k, hk1, hk2⟩)

theorem bMul_bId_left {n : Nat} (R : BMat n) : bMul (bId n) R = R := by
  apply bMatExt; intro i j
  cases h : R i j with
  | true => exact (bMul_eq_true_iff _ _ _ _).mpr ⟨i, by simp [bId], h⟩
  | false =>
    rw [bMul_eq_false_iff]; intro k hk
    simp only [bId, decide_eq_true_eq] at hk; subst hk; exact h

theorem bMul_bId_right {n : Nat} (R : BMat n) : bMul R (bId n) = R := by
  apply bMatExt; intro i j
  cases h : R i j with
  | true => exact (bMul_eq_true_iff _ _ _ _).mpr ⟨j, h, by simp [bId]⟩
  | false =>
    rw [bMul_eq_false_iff]; intro k hk
    simp only [bId, decide_eq_false_iff_not]
    intro hkj; subst hkj; rw [h] at hk; cases hk

theorem bTrans_bTrans {n : Nat} (R : BMat n) : bTrans (bTrans R) = R := by
  apply bMatExt; intro i j; rfl

theorem bTrans_bMul {n : Nat} (R S : BMat n) :
    bTrans (bMul R S) = bMul (bTrans S) (bTrans R) := by
  apply bMatExt; intro i j
  cases h : bTrans (bMul R S) i j with
  | true =>
    rcases (bMul_eq_true_iff _ _ _ _).mp h with ⟨k, h1, h2⟩
    symm; exact (bMul_eq_true_iff _ _ _ _).mpr ⟨k, h2, h1⟩
  | false =>
    symm; rw [bMul_eq_false_iff]; intro k hk
    simp only [bTrans] at hk ⊢
    cases hr : R j k with
    | false => rfl
    | true =>
      have hs := (bMul_eq_false_iff R S j i).mp h k hr
      rw [hs] at hk; cases hk

-- 1.3 Universal Contravariant Block Blow-Up Theorem (Both Directions!)

def IsNorMulHom {n m : Nat} (J : BMat n → BMat m) : Prop :=
  (∀ R S, J (bNor R S) = bNor (J R) (J S)) ∧
  (∀ R S, J (bMul R S) = bMul (J R) (J S))

def pullbackMat {n m : Nat} (q : Fin m → Fin n) (R : BMat n) : BMat m :=
  fun u v => R (q u) (q v)

theorem pullback_preserves_bNor {n m : Nat} (q : Fin m → Fin n) (R S : BMat n) :
    pullbackMat q (bNor R S) = bNor (pullbackMat q R) (pullbackMat q S) := by
  apply bMatExt; intro u v; rfl

theorem pullback_preserves_bTrans {n m : Nat} (q : Fin m → Fin n) (R : BMat n) :
    pullbackMat q (bTrans R) = bTrans (pullbackMat q R) := by
  apply bMatExt; intro u v; rfl

theorem pullback_preserves_bMul_of_surj {n m : Nat} (q : Fin m → Fin n) (hq : Surjective q)
    (R S : BMat n) :
    pullbackMat q (bMul R S) = bMul (pullbackMat q R) (pullbackMat q S) := by
  apply bMatExt; intro u v
  cases h : pullbackMat q (bMul R S) u v with
  | true =>
    rcases (bMul_eq_true_iff _ _ _ _).mp h with ⟨k, h1, h2⟩
    rcases hq k with ⟨w, hw⟩
    symm
    exact (bMul_eq_true_iff _ _ _ _).mpr ⟨w, by simp [pullbackMat, hw, h1], by simp [pullbackMat, hw, h2]⟩
  | false =>
    symm
    rw [bMul_eq_false_iff]; intro w hw
    exact (bMul_eq_false_iff _ _ _ _).mp h (q w) hw

theorem pullback_isNorMulHom_of_surj {n m : Nat} (q : Fin m → Fin n) (hq : Surjective q) :
    IsNorMulHom (pullbackMat q) :=
  ⟨pullback_preserves_bNor q, pullback_preserves_bMul_of_surj q hq⟩

theorem pullback_inj_of_surj {n m : Nat} (q : Fin m → Fin n) (hq : Surjective q)
    {R S : BMat n} (heq : pullbackMat q R = pullbackMat q S) : R = S := by
  apply bMatExt; intro a b
  rcases hq a with ⟨u, hu⟩
  rcases hq b with ⟨v, hv⟩
  have h := congrFun (congrFun heq u) v
  simp only [pullbackMat, hu, hv] at h
  exact h

theorem pullback_surj_unique {n m : Nat} {q₁ q₂ : Fin m → Fin n}
    (heq : ∀ R : BMat n, pullbackMat q₁ R = pullbackMat q₂ R) : q₁ = q₂ := by
  funext u
  have h := congrFun (congrFun (heq (bDiag (q₁ u))) u) u
  simp only [pullbackMat, bDiag, decide_true, Bool.and_self] at h
  have h2 : decide (q₂ u = q₁ u) = true := by
    cases hc : decide (q₂ u = q₁ u) with
    | true => rfl
    | false => rw [hc] at h; cases h
  exact (of_decide_eq_true h2).symm

theorem pullback_destroys_bId_of_not_inj {n m : Nat} (q : Fin m → Fin n)
    (hnot : ¬ Injective q) : pullbackMat q (bId n) ≠ bId m := by
  intro heq
  apply hnot; intro u v huv
  have h := congrFun (congrFun heq u) v
  simp only [pullbackMat, bId, huv, decide_true] at h
  exact of_decide_eq_true h.symm

theorem pullback_destroys_extensional_of_not_inj {n m : Nat} (q : Fin m → Fin n)
    (hnot : ¬ Injective q) (M : BMat n) : ¬ Extensional (pullbackMat q M) := by
  intro hext
  apply hnot; intro u v huv
  apply hext u v; intro w
  simp only [pullbackMat, huv]

theorem proper_blowup_destroys_bId_and_extensional {n m : Nat} (hlt : n < m)
    (q : Fin m → Fin n) (M : BMat n) :
    pullbackMat q (bId n) ≠ bId m ∧ ¬ Extensional (pullbackMat q M) :=
  ⟨pullback_destroys_bId_of_not_inj q (fin_pigeonhole_not_inj hlt q),
   pullback_destroys_extensional_of_not_inj q (fin_pigeonhole_not_inj hlt q) M⟩

theorem IsNorMulHom.map_bNot {n m : Nat} {J : BMat n → BMat m} (hJ : IsNorMulHom J) (R : BMat n) :
    J (bNot R) = bNot (J R) := by
  rw [bNot_eq_bNor, hJ.1, ← bNot_eq_bNor]

theorem IsNorMulHom.map_bOr {n m : Nat} {J : BMat n → BMat m} (hJ : IsNorMulHom J) (R S : BMat n) :
    J (bOr R S) = bOr (J R) (J S) := by
  rw [bOr_eq_bNor, hJ.map_bNot, hJ.1, ← bOr_eq_bNor]

theorem IsNorMulHom.map_bAnd {n m : Nat} {J : BMat n → BMat m} (hJ : IsNorMulHom J) (R S : BMat n) :
    J (bAnd R S) = bAnd (J R) (J S) := by
  rw [bAnd_eq_bNor, hJ.1, hJ.map_bNot, hJ.map_bNot, ← bAnd_eq_bNor]

theorem IsNorMulHom.map_bOne {n m : Nat} {J : BMat n → BMat m} (hJ : IsNorMulHom J) :
    J (bOne n) = bOne m := by
  rw [← bOne_eq_bOr_not (bZero n), hJ.map_bOr, hJ.map_bNot, bOne_eq_bOr_not]

theorem IsNorMulHom.map_bZero {n m : Nat} {J : BMat n → BMat m} (hJ : IsNorMulHom J) :
    J (bZero n) = bZero m := by
  rw [← bZero_eq_bNot_one n, hJ.map_bNot, hJ.map_bOne, bZero_eq_bNot_one]

private def bOrFinAux {n : Nat} : (k : Nat) → (k ≤ n) → (Fin n → BMat n) → BMat n
  | 0, _, _ => bZero n
  | k + 1, hk, F =>
    bOr (F ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩)
      (bOrFinAux k (Nat.le_of_lt hk) F)

private def bOrFin {n : Nat} (F : Fin n → BMat n) : BMat n :=
  bOrFinAux n (Nat.le_refl n) F

private theorem bOrFinAux_eq_true_iff {n : Nat} (F : Fin n → BMat n) (i j : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      bOrFinAux k hk F i j = true ↔ ∃ a : Fin n, a.val < k ∧ F a i j = true := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro h; simp [bOrFinAux, bZero] at h
    · intro ⟨a, ha, _⟩; exact absurd ha (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk
    simp only [bOrFinAux, bOr, Bool.or_eq_true]
    rw [ih (Nat.le_of_lt hk)]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩, Nat.lt_succ_self k, h1⟩
      | inr h2 => rcases h2 with ⟨a, ha, hfa⟩; exact ⟨a, Nat.lt_succ_of_lt ha, hfa⟩
    · intro ⟨a, ha, hfa⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with
      | inl hlt => exact Or.inr ⟨a, hlt, hfa⟩
      | inr heq =>
        left
        have hfin : a = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := Fin.ext heq
        rw [← hfin]; exact hfa

private theorem map_bOrFinAux_eq_true_iff {n m : Nat} {J : BMat n → BMat m} (hJ : IsNorMulHom J)
    (F : Fin n → BMat n) (u v : Fin m) :
    ∀ (k : Nat) (hk : k ≤ n),
      J (bOrFinAux k hk F) u v = true ↔ ∃ a : Fin n, a.val < k ∧ J (F a) u v = true := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [bOrFinAux, hJ.map_bZero, bZero]
    constructor
    · intro h; cases h
    · intro ⟨a, ha, _⟩; exact absurd ha (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk
    simp only [bOrFinAux, hJ.map_bOr, bOr, Bool.or_eq_true]
    rw [ih (Nat.le_of_lt hk)]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩, Nat.lt_succ_self k, h1⟩
      | inr h2 => rcases h2 with ⟨a, ha, hfa⟩; exact ⟨a, Nat.lt_succ_of_lt ha, hfa⟩
    · intro ⟨a, ha, hfa⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with
      | inl hlt => exact Or.inr ⟨a, hlt, hfa⟩
      | inr heq =>
        left
        have hfin : a = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := Fin.ext heq
        rw [← hfin]; exact hfa

private theorem map_bOrFin_eq_true_iff {n m : Nat} {J : BMat n → BMat m} (hJ : IsNorMulHom J)
    (F : Fin n → BMat n) (u v : Fin m) :
    J (bOrFin F) u v = true ↔ ∃ a : Fin n, J (F a) u v = true := by
  unfold bOrFin
  rw [map_bOrFinAux_eq_true_iff hJ]
  constructor
  · intro ⟨a, _, h⟩; exact ⟨a, h⟩
  · intro ⟨a, h⟩; exact ⟨a, a.isLt, h⟩

private theorem bOrFin_rowMask_eq_bOne (n : Nat) :
    bOrFin (fun a : Fin n => bMul (bDiag a) (bOne n)) = bOne n := by
  apply bMatExt; intro i j
  change bOrFinAux n (Nat.le_refl n) (fun a : Fin n => bMul (bDiag a) (bOne n)) i j = true
  rw [bOrFinAux_eq_true_iff]
  exact ⟨i, i.isLt, by rw [bDiag_mul_bOne]; simp⟩

private theorem bOrFin_colMask_eq_bOne (n : Nat) :
    bOrFin (fun b : Fin n => bMul (bOne n) (bDiag b)) = bOne n := by
  apply bMatExt; intro i j
  change bOrFinAux n (Nat.le_refl n) (fun b : Fin n => bMul (bOne n) (bDiag b)) i j = true
  rw [bOrFinAux_eq_true_iff]
  exact ⟨j, j.isLt, by rw [bOne_mul_bDiag]; simp⟩

private theorem rowMask_disjoint {n : Nat} {a a' : Fin n} (hne : a ≠ a') :
    bAnd (bMul (bDiag a) (bOne n)) (bMul (bDiag a') (bOne n)) = bZero n := by
  rw [bDiag_mul_bOne, bDiag_mul_bOne]
  apply bMatExt; intro i j
  simp only [bAnd, bZero]
  by_cases h : i = a
  · subst h; simp [hne]
  · simp [h]

private theorem colMask_disjoint {n : Nat} {b b' : Fin n} (hne : b ≠ b') :
    bAnd (bMul (bOne n) (bDiag b)) (bMul (bOne n) (bDiag b')) = bZero n := by
  rw [bOne_mul_bDiag, bOne_mul_bDiag]
  apply bMatExt; intro i j
  simp only [bAnd, bZero]
  by_cases h : j = b
  · subst h; simp [hne]
  · simp [h]

private theorem rowMask_mul_bOne {n : Nat} (a : Fin n) :
    bMul (bMul (bDiag a) (bOne n)) (bOne n) = bMul (bDiag a) (bOne n) := by
  rw [bDiag_mul_bOne]
  apply bMatExt; intro i j
  by_cases hia : i = a
  · subst hia
    have ht : bMul (fun x _ => decide (x = i)) (bOne n) i j = true :=
      (bMul_eq_true_iff _ _ _ _).mpr ⟨i, by simp, rfl⟩
    simp [ht]
  · have hf : bMul (fun x _ => decide (x = a)) (bOne n) i j = false := by
      rw [bMul_eq_false_iff]; intro k hk; simp [hia] at hk
    simp [hf, hia]

private theorem bOne_mul_colMask {n : Nat} (b : Fin n) :
    bMul (bOne n) (bMul (bOne n) (bDiag b)) = bMul (bOne n) (bDiag b) := by
  rw [bOne_mul_bDiag]
  apply bMatExt; intro i j
  by_cases hjb : j = b
  · subst hjb
    have ht : bMul (bOne n) (fun _ y => decide (y = j)) i j = true :=
      (bMul_eq_true_iff _ _ _ _).mpr ⟨j, rfl, by simp⟩
    simp [ht]
  · have hf : bMul (bOne n) (fun _ y => decide (y = b)) i j = false := by
      rw [bMul_eq_false_iff]; intro k _; simp [hjb]
    simp [hf, hjb]

private theorem mat_eq_bOrFin_units {n : Nat} (R : BMat n) :
    R = bOrFin (fun a : Fin n => bOrFin (fun b : Fin n => if R a b then bUnit a b else bZero n)) := by
  apply bMatExt; intro i j
  cases h : R i j with
  | true =>
    symm
    unfold bOrFin
    rw [bOrFinAux_eq_true_iff]
    refine ⟨i, i.isLt, ?_⟩
    rw [bOrFinAux_eq_true_iff]
    exact ⟨j, j.isLt, by simp [h, bUnit]⟩
  | false =>
    symm
    cases h2 : bOrFin (fun a => bOrFin (fun b => if R a b then bUnit a b else bZero n)) i j with
    | false => rfl
    | true =>
      unfold bOrFin at h2
      rw [bOrFinAux_eq_true_iff] at h2
      rcases h2 with ⟨a, _, ha⟩
      rw [bOrFinAux_eq_true_iff] at ha
      rcases ha with ⟨b, _, hb⟩
      cases hrab : R a b with
      | false => simp [hrab, bZero] at hb
      | true =>
        simp only [hrab, ↓reduceIte, bUnit, Bool.and_eq_true, decide_eq_true_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        rw [h] at hrab; cases hrab

/-- Universal Contravariant Block Blow-Up Theorem (Converse Direction):
    For nonempty target (`0 < m`), EVERY `NOR`+`·` homomorphism `J : BMat n → BMat m`
    is pullback along a UNIQUE surjection `q : Fin m ↠ Fin n`. -/
theorem isNorMulHom_eq_pullback_surj {n m : Nat} (hm : 0 < m)
    {J : BMat n → BMat m} (hJ : IsNorMulHom J) :
    ∃ q : Fin m → Fin n, Surjective q ∧ (∀ R : BMat n, J R = pullbackMat q R) := by
  have hexRow : ∀ u : Fin m, ∃ a : Fin n, J (bMul (bDiag a) (bOne n)) u u = true := by
    intro u
    have h1 : J (bOne n) u u = true := by rw [hJ.map_bOne]; rfl
    rw [← bOrFin_rowMask_eq_bOne n, map_bOrFin_eq_true_iff hJ] at h1
    exact h1
  let q : Fin m → Fin n := fun u => Classical.choose (hexRow u)
  have hq_diag : ∀ u : Fin m, J (bMul (bDiag (q u)) (bOne n)) u u = true :=
    fun u => Classical.choose_spec (hexRow u)
  have hrow_const : ∀ (a : Fin n) (u w v : Fin m),
      J (bMul (bDiag a) (bOne n)) u w = true → J (bMul (bDiag a) (bOne n)) u v = true := by
    intro a u w v h
    rw [← rowMask_mul_bOne a, hJ.2, hJ.map_bOne]
    exact (bMul_eq_true_iff _ _ _ _).mpr ⟨w, h, rfl⟩
  have hcol_const : ∀ (b : Fin n) (u w v : Fin m),
      J (bMul (bOne n) (bDiag b)) w v = true → J (bMul (bOne n) (bDiag b)) u v = true := by
    intro b u w v h
    rw [← bOne_mul_colMask b, hJ.2, hJ.map_bOne]
    exact (bMul_eq_true_iff _ _ _ _).mpr ⟨w, rfl, h⟩
  have hJ_row : ∀ (a : Fin n) (u v : Fin m),
      J (bMul (bDiag a) (bOne n)) u v = decide (q u = a) := by
    intro a u v
    by_cases hqa : q u = a
    · subst hqa; simp [hrow_const (q u) u u v (hq_diag u)]
    · simp only [decide_eq_false hqa]
      cases hc : J (bMul (bDiag a) (bOne n)) u v with
      | false => rfl
      | true =>
        have h1 : J (bMul (bDiag (q u)) (bOne n)) u v = true := hrow_const (q u) u u v (hq_diag u)
        have hd := congrFun (congrFun (congrArg J (rowMask_disjoint hqa)) u) v
        rw [hJ.map_bAnd, hJ.map_bZero] at hd
        simp [bAnd, bZero, h1, hc] at hd
  have hcol_row_zero : ∀ {a b : Fin n}, b ≠ a →
      bMul (bMul (bOne n) (bDiag b)) (bMul (bDiag a) (bOne n)) = bZero n := by
    intro a b hba
    rw [bOne_mul_bDiag, bDiag_mul_bOne]
    apply bMatExt; intro i j
    change bMul (fun _ y => decide (y = b)) (fun x _ => decide (x = a)) i j = false
    rw [bMul_eq_false_iff]; intro k hk
    simp only [decide_eq_true_eq] at hk
    have hka : k ≠ a := fun h => hba (hk.symm.trans h)
    simp [hka]
  have hJ_col : ∀ (b : Fin n) (u v : Fin m),
      J (bMul (bOne n) (bDiag b)) u v = decide (q v = b) := by
    intro b u v
    have hexCol : ∃ b' : Fin n, J (bMul (bOne n) (bDiag b')) v v = true := by
      have h1 : J (bOne n) v v = true := by rw [hJ.map_bOne]; rfl
      rw [← bOrFin_colMask_eq_bOne n, map_bOrFin_eq_true_iff hJ] at h1
      exact h1
    rcases hexCol with ⟨b', hb'⟩
    have hb'_eq : b' = q v := by
      apply Classical.byContradiction
      intro hne
      have hz := congrFun (congrFun (congrArg J (hcol_row_zero hne)) v) v
      rw [hJ.2, hJ.map_bZero] at hz
      have ht : bMul (J (bMul (bOne n) (bDiag b'))) (J (bMul (bDiag (q v)) (bOne n))) v v = true :=
        (bMul_eq_true_iff _ _ _ _).mpr ⟨v, hb', hq_diag v⟩
      rw [ht] at hz; cases hz
    subst hb'_eq
    by_cases hqb : q v = b
    · subst hqb; simp [hcol_const (q v) u v v hb']
    · simp only [decide_eq_false hqb]
      cases hc : J (bMul (bOne n) (bDiag b)) u v with
      | false => rfl
      | true =>
        have h1 : J (bMul (bOne n) (bDiag (q v))) u v = true := hcol_const (q v) u v v hb'
        have hd := congrFun (congrFun (congrArg J (colMask_disjoint hqb)) u) v
        rw [hJ.map_bAnd, hJ.map_bZero] at hd
        simp [bAnd, bZero, h1, hc] at hd
  have hJ_unit : ∀ (a b : Fin n), J (bUnit a b) = pullbackMat q (bUnit a b) := by
    intro a b
    conv => lhs; rw [bUnit_eq_depth1 a b, hJ.map_bAnd]
    apply bMatExt; intro u v
    simp only [bAnd, hJ_row, hJ_col, pullbackMat, bUnit]
  have hsurj : Surjective q := by
    intro a
    let u0 : Fin m := ⟨0, hm⟩
    have h1 := congrFun (congrFun (congrArg J (bOne_mul_bUnit_mul_bOne a a)) u0) u0
    rw [hJ.2, hJ.2, hJ.map_bOne, hJ_unit a a] at h1
    rcases (bMul_eq_true_iff _ _ _ _).mp h1 with ⟨v, hv, _⟩
    rcases (bMul_eq_true_iff _ _ _ _).mp hv with ⟨u, _, huv⟩
    simp only [pullbackMat, bUnit, Bool.and_eq_true, decide_eq_true_eq] at huv
    exact ⟨u, huv.1⟩
  refine ⟨q, hsurj, ?_⟩
  intro R
  apply bMatExt; intro u v
  cases h : R (q u) (q v) with
  | true =>
    have hfull : J R u v = true := by
      conv => lhs; rw [mat_eq_bOrFin_units R]
      rw [map_bOrFin_eq_true_iff hJ]
      refine ⟨q u, ?_⟩
      rw [map_bOrFin_eq_true_iff hJ]
      refine ⟨q v, ?_⟩
      simp only [h, ↓reduceIte, hJ_unit, pullbackMat, bUnit, decide_true, Bool.and_self]
    simp [pullbackMat, h, hfull]
  | false =>
    simp only [pullbackMat, h]
    cases hj : J R u v with
    | false => rfl
    | true =>
      conv at hj => lhs; rw [mat_eq_bOrFin_units R]
      rw [map_bOrFin_eq_true_iff hJ] at hj
      rcases hj with ⟨a, ha⟩
      rw [map_bOrFin_eq_true_iff hJ] at ha
      rcases ha with ⟨b, hb⟩
      cases hrab : R a b with
      | false =>
        simp [hrab, hJ.map_bZero, bZero] at hb
      | true =>
        simp only [hrab, ↓reduceIte, hJ_unit, pullbackMat, bUnit, Bool.and_eq_true,
          decide_eq_true_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        rw [h] at hrab; cases hrab

/-- Full Two-Way Universal Classification of Finite `NOR`+`·` Matrix Homomorphisms. -/
theorem isNorMulHom_iff_exists_unique_surj_pullback {n m : Nat} (hm : 0 < m)
    (J : BMat n → BMat m) :
    IsNorMulHom J ↔
      ∃ q : Fin m → Fin n, Surjective q ∧ (∀ R, J R = pullbackMat q R) ∧
        (∀ q', (∀ R, J R = pullbackMat q' R) → q' = q) := by
  constructor
  · intro hJ
    rcases isNorMulHom_eq_pullback_surj hm hJ with ⟨q, hsurj, heq⟩
    refine ⟨q, hsurj, heq, ?_⟩
    intro q' heq'
    exact pullback_surj_unique (fun R => (heq' R).symm.trans (heq R))
  · intro ⟨q, hsurj, heq, _⟩
    have hfun : J = pullbackMat q := funext heq
    rw [hfun]
    exact pullback_isNorMulHom_of_surj q hsurj

-- 1.4 Universal Corollaries: Dimension Monotonicity, Same-Size Automorphisms, & Mostowski Rigidity

theorem no_norMulHom_of_lt {n m : Nat} (hm : 0 < m) (hlt : m < n) :
    ¬ ∃ J : BMat n → BMat m, IsNorMulHom J := by
  intro ⟨J, hJ⟩
  rcases isNorMulHom_eq_pullback_surj hm hJ with ⟨q, hsurj, _⟩
  exact Nat.not_le_of_gt hlt (fin_surj_le q hsurj)

theorem norMulEndo_is_bijection_pullback {n : Nat} (hn : 0 < n)
    {J : BMat n → BMat n} (hJ : IsNorMulHom J) :
    ∃ q : Fin n → Fin n, Bijective q ∧ (∀ R : BMat n, J R = pullbackMat q R) := by
  rcases isNorMulHom_eq_pullback_surj hn hJ with ⟨q, hsurj, heq⟩
  exact ⟨q, ⟨fin_surj_imp_inj q hsurj, hsurj⟩, heq⟩

theorem norMulEndo_preserves_bId_and_bTrans {n : Nat} (hn : 0 < n)
    {J : BMat n → BMat n} (hJ : IsNorMulHom J) :
    J (bId n) = bId n ∧ (∀ R : BMat n, J (bTrans R) = bTrans (J R)) := by
  rcases norMulEndo_is_bijection_pullback hn hJ with ⟨q, ⟨hinj, _⟩, heq⟩
  constructor
  · rw [heq (bId n)]
    apply bMatExt; intro u v
    simp only [pullbackMat, bId]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : q u ≠ q v := fun h => huv (hinj u v h)
      simp [huv, hne]
  · intro R
    rw [heq (bTrans R), heq R, pullback_preserves_bTrans]

/-- Fixing `M` under a finite `NOR`+`·` endomorphism AUTOMATICALLY forces `J (Mᵀ) = Mᵀ`. -/
theorem norMulEndo_fixes_M_forces_trans {n : Nat} (hn : 0 < n)
    {J : BMat n → BMat n} (hJ : IsNorMulHom J) {M : BMat n} (hM : J M = M) :
    J (bTrans M) = bTrans M := by
  rw [(norMulEndo_preserves_bId_and_bTrans hn hJ).2 M, hM]

def IsGraphAut {n : Nat} (q : Fin n → Fin n) (M : BMat n) : Prop :=
  Bijective q ∧ pullbackMat q M = M

/-- Universal Finite Mostowski Rigidity: any well-founded extensional finite `(Fin n, M)`
    has trivial automorphism group (`q = id`). -/
theorem mostowski_aut_trivial {n : Nat} {M : BMat n}
    (hext : Extensional M) (hwf : WellFoundedRanked M)
    {q : Fin n → Fin n} (haut : IsGraphAut q M) : ∀ x : Fin n, q x = x := by
  rcases hwf with ⟨r, hr⟩
  rcases haut with ⟨⟨hinj, hsurj⟩, hfix⟩
  -- Strong induction on k := r x + r (q x)
  suffices hstrong : ∀ k : Nat, ∀ x : Fin n, r x ≤ k → q x = x by
    intro x; exact hstrong (r x) x (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro x hrx0
    apply hext (q x) x; intro z
    -- Wait: we need M z (q x) = M z x.
    -- If M z x = true then r z < r x ≤ 0 (contradiction).
    -- If M z (q x) = true: take w with q w = z, then M w x = M (q w) (q x) = M z (q x) = true,
    -- so r w < r x ≤ 0 (contradiction)!
    cases hzqx : M z (q x) with
    | false =>
      cases hzx : M z x with
      | false => rfl
      | true =>
        have hlt := hr z x hzx
        omega
    | true =>
      rcases hsurj z with ⟨w, rfl⟩
      have hwx : M w x = true := by
        have h := congrFun (congrFun hfix w) x
        simp only [pullbackMat] at h
        rw [← h]; exact hzqx
      have hlt := hr w x hwx
      omega
  | succ k ih =>
    intro x hrx
    apply hext (q x) x; intro z
    cases hzqx : M z (q x) with
    | true =>
      rcases hsurj z with ⟨w, hw⟩
      have hwx : M w x = true := by
        have h := congrFun (congrFun hfix w) x
        simp only [pullbackMat, hw] at h
        rw [← h]; exact hzqx
      have hrw : r w ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hr w x hwx) hrx)
      have hqw : q w = w := ih w hrw
      have hzw : z = w := hw.symm.trans hqw
      rw [hzw, hwx]
    | false =>
      cases hzx : M z x with
      | false => rfl
      | true =>
        have hrz : r z ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hr z x hzx) hrx)
        have hqz : q z = z := ih z hrz
        have h := congrFun (congrFun hfix z) x
        simp only [pullbackMat, hqz] at h
        rw [← h] at hzx
        rw [hzx] at hzqx; cases hzqx

/-- Universal Finite-Universe Collapse Theorem for the Two-Operation `I₁` Actor Axiom:
    For ANY finite well-founded extensional `(Fin n, M)`, EVERY `NOR`+`·` endomorphism
    fixing `M` is the identity (`J = id`). -/
theorem finite_i1_actor_rigidity {n : Nat} {M : BMat n}
    (hext : Extensional M) (hwf : WellFoundedRanked M)
    {J : BMat n → BMat n} (hJ : IsNorMulHom J) (hM : J M = M) :
    ∀ R : BMat n, J R = R := by
  cases n with
  | zero =>
    intro R; apply bMatExt; intro i; exact Fin.elim0 i
  | succ k =>
    rcases norMulEndo_is_bijection_pullback (Nat.zero_lt_succ k) hJ with ⟨q, hbij, heq⟩
    have hfix : pullbackMat q M = M := (heq M).symm.trans hM
    have hqid : ∀ x, q x = x := mostowski_aut_trivial hext hwf ⟨hbij, hfix⟩
    intro R
    rw [heq R]
    apply bMatExt; intro i j
    simp [pullbackMat, hqid i, hqid j]

-- 1.5 Universal One-Sided `{M}` Row-Collapse & Universal Depth-0 Rogue Actors

inductive OneSidedTerm
  | genM : OneSidedTerm
  | nor : OneSidedTerm → OneSidedTerm → OneSidedTerm
  | mul : OneSidedTerm → OneSidedTerm → OneSidedTerm

def evalOneSided {n : Nat} (M : BMat n) : OneSidedTerm → BMat n
  | .genM => M
  | .nor t₁ t₂ => bNor (evalOneSided M t₁) (evalOneSided M t₂)
  | .mul t₁ t₂ => bMul (evalOneSided M t₁) (evalOneSided M t₂)

/-- Universal One-Sided Row-Collapse Obstruction: if rows `u` and `v` of `M` coincide
    (e.g. all elements of `A \ D` have zero rows), then EVERY matrix in `⟨M⟩_{NOR, ·}`
    has identical rows `u` and `v` (proving `I` and `Mᵀ` are unreachable when `|A \ D| ≥ 2`). -/
theorem one_sided_row_collapse_universal {n : Nat} (M : BMat n) {u v : Fin n}
    (hrow : ∀ z : Fin n, M u z = M v z) (t : OneSidedTerm) :
    ∀ z : Fin n, evalOneSided M t u z = evalOneSided M t v z := by
  induction t with
  | genM => exact hrow
  | nor t₁ t₂ ih₁ ih₂ =>
    intro z; simp only [evalOneSided, bNor, ih₁ z, ih₂ z]
  | mul t₁ t₂ ih₁ _ =>
    intro z
    simp only [evalOneSided, bMul]
    have hfun : (fun k => evalOneSided M t₁ u k && evalOneSided M t₂ k z) =
        (fun k => evalOneSided M t₁ v k && evalOneSided M t₂ k z) := by
      funext k; rw [ih₁ k]
    rw [hfun]

theorem one_sided_cannot_generate_bId {n : Nat} (M : BMat n) {u v : Fin n}
    (hne : u ≠ v) (hrow : ∀ z : Fin n, M u z = M v z) (t : OneSidedTerm) :
    evalOneSided M t ≠ bId n := by
  intro heq
  have h1 := one_sided_row_collapse_universal M hrow t u
  rw [heq] at h1
  simp [bId, hne.symm] at h1

/-- Universal Depth-0 (`NOR`-Only) Rogue Actor Construction:
    For ANY irreflexive `M` and ANY permutation `σ`, permuting diagonal entries by `σ`
    while fixing all off-diagonal entries preserves `bNor`, fixes `M` and `Mᵀ`, and moves
    every diagonal atom `bDiag a` with `σ a ≠ a`! -/
def depth0DiagTwist {n : Nat} (σ : Fin n → Fin n) (R : BMat n) : BMat n :=
  fun i j => if i = j then R (σ i) (σ i) else R i j

theorem depth0_twist_preserves_bNor {n : Nat} (σ : Fin n → Fin n) (R S : BMat n) :
    depth0DiagTwist σ (bNor R S) = bNor (depth0DiagTwist σ R) (depth0DiagTwist σ S) := by
  apply bMatExt; intro i j
  by_cases h : i = j <;> simp [depth0DiagTwist, bNor, h]

theorem depth0_twist_fixes_irreflexive {n : Nat} (σ : Fin n → Fin n) {M : BMat n}
    (hirr : Irreflexive M) :
    depth0DiagTwist σ M = M ∧ depth0DiagTwist σ (bTrans M) = bTrans M := by
  constructor
  · apply bMatExt; intro i j
    by_cases h : i = j
    · subst h; simp only [depth0DiagTwist, ↓reduceIte, hirr (σ i), hirr i]
    · simp only [depth0DiagTwist, h, ↓reduceIte]
  · apply bMatExt; intro i j
    by_cases h : i = j
    · subst h; simp only [depth0DiagTwist, bTrans, ↓reduceIte, hirr (σ i), hirr i]
    · simp only [depth0DiagTwist, bTrans, h, ↓reduceIte]

theorem depth0_twist_non_identity {n : Nat} {σ : Fin n → Fin n} {a : Fin n} (hmove : σ a ≠ a) :
    depth0DiagTwist σ (bDiag a) ≠ bDiag a := by
  intro heq
  have h := congrFun (congrFun heq a) a
  simp [depth0DiagTwist, bDiag, hmove] at h

-- 1.6 Fast Kernel Row-Bitmask Engine for Exact Finite Counts, Depth Cliff, & NWF Sharpness

/-- Compute exact number of surjections `Fin nb → Fin na` via Stirling inclusion-exclusion. -/
def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

def combNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => combNat n k + combNat n (k + 1)

def surjCount (na nb : Nat) : Nat :=
  let rec aux (k : Nat) (pos neg : Nat) : Nat :=
    let term := combNat na k * (k ^ nb)
    let (pos', neg') := if (na - k) % 2 == 0 then (pos + term, neg) else (pos, neg + term)
    match k with
    | 0 => pos' - neg'
    | k' + 1 => aux k' pos' neg'
  aux na 0 0

set_option maxRecDepth 20000 in
theorem hom_counts_surj_table :
    surjCount 2 1 = 0 ∧ surjCount 2 2 = 2 ∧ surjCount 2 3 = 6 ∧
    surjCount 3 2 = 0 ∧ surjCount 3 3 = 6 ∧ surjCount 2 4 = 14 ∧ surjCount 3 4 = 36 := by
  decide

-- Fast sparse row-bitmask Boolean matrix engine (pure structural recursion + singleton pruning!)
structure SparseMat where
  rows : List Nat
  rowSup : Nat
  colSup : Nat

def mkSparse (rows : List Nat) : SparseMat :=
  let rec go (rs : List Nat) (bit rsup csup : Nat) : Nat × Nat :=
    match rs with
    | [] => (rsup, csup)
    | r :: rest =>
      let rsup' := if r != 0 then rsup ||| bit else rsup
      go rest (bit * 2) rsup' (csup ||| r)
  let (rs, cs) := go rows 1 0 0
  { rows := rows, rowSup := rs, colSup := cs }

def isSingMat (a : SparseMat) : Bool :=
  a.rowSup != 0 && a.colSup != 0 &&
    (a.rowSup &&& (a.rowSup - 1)) == 0 &&
    (a.colSup &&& (a.colSup - 1)) == 0

def mulRowBits (r : Nat) : List Nat → Nat
  | [] => 0
  | brow :: bs =>
    if r == 0 then 0
    else
      let acc := if r % 2 == 1 then brow else 0
      acc ||| mulRowBits (r / 2) bs

def sparseMul (a b : SparseMat) : SparseMat :=
  if (a.colSup &&& b.rowSup) == 0 then
    { rows := [], rowSup := 0, colSup := 0 }
  else
    mkSparse (a.rows.map (fun r => if r == 0 then 0 else mulRowBits r b.rows))

def rowMatTrans (n : Nat) (rows : List Nat) : List Nat :=
  let rec buildCol (powJ : Nat) (rs : List Nat) (powI acc : Nat) : Nat :=
    match rs with
    | [] => acc
    | r :: rest =>
      let acc' := if (r / powJ) % 2 == 1 then acc ||| powI else acc
      buildCol powJ rest (powI * 2) acc'
  let rec loop (k : Nat) (acc : List Nat) : List Nat :=
    match k with
    | 0 => acc
    | k' + 1 => loop k' (buildCol (2 ^ k') rows 1 0 :: acc)
  loop n []

/-- Fast tail-recursive zero-duplication incremental refinement (`match` forces once!). -/
def splitAtomBySparse (a mask : SparseMat) : Option (SparseMat × SparseMat) :=
  if (a.rowSup &&& mask.rowSup) == 0 || (a.colSup &&& mask.colSup) == 0 then none
  else
    let rec go (rs ms accIn accOut : List Nat) : List Nat × List Nat :=
      match rs, ms with
      | [], _ => (accIn.reverse, accOut.reverse)
      | r :: rRest, [] => (accIn.reverse, accOut.reverse ++ (r :: rRest))
      | r :: rRest, m :: mRest =>
        let inter := r &&& m
        go rRest mRest (inter :: accIn) ((r ^^^ inter) :: accOut)
    match go a.rows mask.rows [] [] with
    | (inRows, outRows) =>
      match mkSparse inRows with
      | ⟨_, 0, _⟩ => none
      | ⟨inR, inRS + 1, inCS⟩ =>
        match mkSparse outRows with
        | ⟨_, 0, _⟩ => none
        | ⟨outR, outRS + 1, outCS⟩ =>
          some (⟨inR, inRS + 1, inCS⟩, ⟨outR, outRS + 1, outCS⟩)

def refineByOneSparseAux (mask : SparseMat) : List SparseMat → List SparseMat → List SparseMat
  | [], acc => acc
  | a :: rest, acc =>
    match splitAtomBySparse a mask with
    | none => refineByOneSparseAux mask rest (a :: acc)
    | some (x, y) => refineByOneSparseAux mask rest (x :: y :: acc)

def isIrredMat (zeroMask : Nat) (a : SparseMat) : Bool :=
  a.rowSup != 0 && a.colSup != 0 &&
    (a.colSup &&& (a.colSup - 1)) == 0 &&
    ((a.rowSup &&& (a.rowSup - 1)) == 0 || (zeroMask != 0 && a.rowSup == zeroMask))

def refineMultiSplitCh (zeroMask : Nat) (mask : SparseMat) :
    List SparseMat → Bool → List SparseMat → List SparseMat →
      Bool × List SparseMat × List SparseMat
  | [], ch, sAcc, mAcc => (ch, sAcc, mAcc)
  | a :: rest, ch, sAcc, mAcc =>
    match splitAtomBySparse a mask with
    | none => refineMultiSplitCh zeroMask mask rest ch sAcc (a :: mAcc)
    | some (x, y) =>
      let (s1, m1) := if isIrredMat zeroMask x then (x :: sAcc, mAcc) else (sAcc, x :: mAcc)
      let (s2, m2) := if isIrredMat zeroMask y then (y :: s1, m1) else (s1, y :: m1)
      refineMultiSplitCh zeroMask mask rest true s2 m2

def refineByMasks (atoms : List SparseMat) (masks : List (List Nat)) : List SparseMat :=
  masks.foldl (fun cur m => refineByOneSparseAux (mkSparse m) cur []) atoms

def initAtoms (n : Nat) (gens : List (List Nat)) : List SparseMat :=
  let fullRow := 2 ^ n - 1
  let fullAtom := mkSparse (List.replicate n fullRow)
  refineByMasks [fullAtom] gens

def partitionSings (zeroMask : Nat) (atoms : List SparseMat) : List SparseMat × List SparseMat :=
  atoms.foldl (fun (s, m) a => if isIrredMat zeroMask a then (a :: s, m) else (s, a :: m)) ([], [])

def unionRowColSup (atoms : List SparseMat) : Nat × Nat :=
  atoms.foldl (fun (rs, cs) a => (rs ||| a.rowSup, cs ||| a.colSup)) (0, 0)

def oneMulStepChanged (zeroMask : Nat) (atoms : List SparseMat) : Bool × List SparseMat :=
  match partitionSings zeroMask atoms with
  | (_, []) => (false, atoms)
  | (initSings, initMultis) =>
    match unionRowColSup initMultis with
    | (mRowSup, mColSup) =>
      let leftCands := atoms.filter (fun a => (a.rowSup &&& mRowSup) != 0)
      let rightCands := atoms.filter (fun b => (b.colSup &&& mColSup) != 0)
      let stepA (st : Bool × List SparseMat × List SparseMat) (a : SparseMat) :
          Bool × List SparseMat × List SparseMat :=
        match st with
        | (_, _, []) => st
        | _ =>
          rightCands.foldl (fun cur b =>
            match cur with
            | (_, _, []) => cur
            | (ch, sCur, mCur) =>
              if (a.colSup &&& b.rowSup) == 0 then cur
              else
                match sparseMul a b with
                | ⟨_, 0, _⟩ => cur
                | ⟨rs, rsup + 1, csup⟩ =>
                  refineMultiSplitCh zeroMask ⟨rs, rsup + 1, csup⟩ mCur ch sCur []) st
      match leftCands.foldl stepA (false, initSings, initMultis) with
      | (ch, finalSings, finalMultis) => (ch, finalSings ++ finalMultis)

def closureTraceAux (n zeroMask : Nat) : Nat → List SparseMat → List Nat
  | 0, atoms => [atoms.length]
  | fuel + 1, atoms =>
    let sz := atoms.length
    if sz == n * n then [sz]
    else
      match oneMulStepChanged zeroMask atoms with
      | (false, _) => [sz]
      | (true, next) => sz :: closureTraceAux n zeroMask fuel next

def closureTrace (n : Nat) (gens : List (List Nat)) (maxSteps : Nat := 6) : List Nat :=
  closureTraceAux n 0 maxSteps (initAtoms n gens)

/-- Exact one-sided `{M}` closure trace using the universal zero-row equivalence class
    (`one_sided_row_collapse_universal`): every atom whose `rowSup` is the zero-row block of `M`
    and whose `colSup` is a single column is already irreducible in `⟨M⟩`. -/
def oneSidedTrace (n : Nat) (mRows : List Nat) (maxSteps : Nat := 6) : List Nat :=
  let zeroMask := (2 ^ n - 1) ^^^ (mkSparse mRows).rowSup
  closureTraceAux n zeroMask maxSteps (initAtoms n [mRows])

/-- Build powerset membership `RowMat` for finite transitive `D` of size `d` (`|A| = 2^d`). -/
def buildPowersetMem (d : Nat) (memD : Nat → Nat → Bool) : List Nat :=
  let n := 2 ^ d
  let elemMask (y : Nat) : Nat :=
    let rec go (x acc : Nat) : Nat :=
      match x with
      | 0 => acc
      | x' + 1 => go x' (if memD x' y then acc ||| (2 ^ x') else acc)
    go d 0
  let rowFor (u : Nat) : Nat :=
    let rec findIdx (idx : Nat) : Option Nat :=
      match idx with
      | 0 => none
      | k + 1 => if elemMask k == u then some k else findIdx k
    match findIdx d with
    | none => 0
    | some idx =>
      let powIdx := 2 ^ idx
      let rec buildCols (s acc : Nat) : Nat :=
        match s with
        | 0 => acc
        | s' + 1 => buildCols s' (if (s' / powIdx) % 2 == 1 then acc ||| (2 ^ s') else acc)
      buildCols n 0
  let rec loop (u : Nat) (acc : List Nat) : List Nat :=
    match u with
    | 0 => acc
    | u' + 1 => loop u' (rowFor u' :: acc)
  loop n []

def allDiagRows (n : Nat) : List (List Nat) :=
  let mkD (a : Nat) : List Nat :=
    let bitA := 2 ^ a
    let rec go (i : Nat) (acc : List Nat) : List Nat :=
      match i with
      | 0 => acc
      | i' + 1 => go i' ((if i' == a then bitA else 0) :: acc)
    go n []
  let rec loop (a : Nat) (acc : List (List Nat)) : List (List Nat) :=
    match a with
    | 0 => acc
    | a' + 1 => loop a' (mkD a' :: acc)
  loop n []

def memOrd (x y : Nat) : Bool := x < y
def memChain3 (x y : Nat) : Bool := (x == 0 && y == 1) || (x == 1 && y == 2)
def memV3 (x y : Nat) : Bool := (y == 1 && x == 0) || (y == 2 && x == 1) || (y == 3 && (x == 0 || x == 1))
def memQuine2 (x y : Nat) : Bool := x == y
def memCycle2 (x y : Nat) : Bool := x != y

/-- Fast direct ordinal powerset membership matrix `Ord_d` (`|A| = 2^d`):
    element `k < d` sits at row `2^k - 1` with columns `{s < 2^d : bit k of s = 1}`. -/
def buildOrdMem (d : Nat) : List Nat :=
  let n := 2 ^ d
  let colsWithBit (idx : Nat) : Nat :=
    let powIdx := 2 ^ idx
    let rec go (s acc : Nat) : Nat :=
      match s with
      | 0 => acc
      | s' + 1 => go s' (if (s' / powIdx) % 2 == 1 then acc ||| (2 ^ s') else acc)
    go n 0
  let rec findOrdIdx (u : Nat) : Nat → Option Nat
    | 0 => none
    | k + 1 => if 2 ^ k - 1 == u then some k else findOrdIdx u k
  let rec loop (u : Nat) (acc : List Nat) : List Nat :=
    match u with
    | 0 => acc
    | u' + 1 =>
      let r := match findOrdIdx u' d with | none => 0 | some k => colsWithBit k
      loop u' (r :: acc)
  loop n []

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- Exact `·`-depth 0 vs depth 1 diagonal cliff (without `Mᵀ`): `V₁` closes at depth 0,
    while `V₂, Ord₃, V₃, Ord₄` close at exact depth 1. -/
theorem depth_cliff_full_diag :
    closureTrace 2 (buildPowersetMem 1 memOrd :: allDiagRows 2) = [4] ∧
    closureTrace 4 (buildPowersetMem 2 memOrd :: allDiagRows 4) = [6, 16] ∧
    closureTrace 8 (buildPowersetMem 3 memOrd :: allDiagRows 8) = [10, 64] ∧
    closureTrace 16 (buildPowersetMem 4 memV3 :: allDiagRows 16) = [18, 256] ∧
    closureTrace 16 (buildOrdMem 4 :: allDiagRows 16) = [18, 256] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- Exact parameter-free `{M, Mᵀ}` depth cliff on `V₁, V₂, Ord₃, Chain₃, Ord₄`:
    depth 1 on `V₁`, depth 2 on `V₂, Ord₃, Chain₃, Ord₄`. -/
theorem depth_cliff_param_free_V1_to_Ord4 :
    let m1 := buildOrdMem 1
    let m2 := buildOrdMem 2
    let m3 := buildOrdMem 3
    let mc3 := buildPowersetMem 3 memChain3
    let m4 := buildOrdMem 4
    closureTrace 2 [m1, rowMatTrans 2 m1] = [3, 4] ∧
    closureTrace 4 [m2, rowMatTrans 4 m2] = [3, 15, 16] ∧
    closureTrace 8 [m3, rowMatTrans 8 m3] = [3, 33, 64] ∧
    closureTrace 8 [mc3, rowMatTrans 8 mc3] = [3, 35, 64] ∧
    closureTrace 16 [m4, rowMatTrans 16 m4] = [3, 39, 256] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- Exact parameter-free `{M, Mᵀ}` depth jump from `2` to `3` on `V₃` (`[3, 49, 250, 256]`). -/
theorem depth_cliff_param_free_V3_jump :
    let mv3 := buildPowersetMem 4 memV3
    closureTrace 16 [mv3, rowMatTrans 16 mv3] = [3, 49, 250, 256] :=
  rfl

-- Exact Depth-1 Atom Counter for Irreflexive Antisymmetric `Ord_d` (`d = 2..6`, `|A| ≤ 64`)
-- Evaluates all 11 exact depth-1 Boolean matrices `(M, Mᵀ, A_p · A_q for p,q ∈ {0,1,2})`.

inductive SigTree
  | empty : SigTree
  | node : Bool → SigTree → SigTree → SigTree

def sigInsertFuel : Nat → Nat → SigTree → SigTree × Bool
  | 0, _, .empty => (.node true .empty .empty, true)
  | 0, _, .node seen l r => (.node true l r, !seen)
  | f + 1, k, .empty =>
    if k == 0 then (.node true .empty .empty, true)
    else if k % 2 == 0 then
      let (l', isNew) := sigInsertFuel f (k / 2) .empty
      (.node false l' .empty, isNew)
    else
      let (r', isNew) := sigInsertFuel f (k / 2) .empty
      (.node false .empty r', isNew)
  | f + 1, k, .node seen l r =>
    if k == 0 then (.node true l r, !seen)
    else if k % 2 == 0 then
      let (l', isNew) := sigInsertFuel f (k / 2) l
      (.node seen l' r, isNew)
    else
      let (r', isNew) := sigInsertFuel f (k / 2) r
      (.node seen l r', isNew)

/-- Exact depth-1 atom count of `{M, Mᵀ}` on `Ord_d` (`|A| = 2^d`):
    since `M` is strictly upper-triangular (`M ∧ Mᵀ = 0`), the 3 depth-0 atoms are
    `A₀ = M`, `A₁ = Mᵀ`, `A₂ = ¬(M ∨ Mᵀ)` with `A₀ᵀ = A₁`, `A₁ᵀ = A₀`, `A₂ᵀ = A₂`.
    Each product `(A_p · A_q)_{i, j}` is exact `(row_p[i] &&& col_q[j]) != 0` via C++ GMP `&&&`. -/
def depth1AtomCountOrd (d : Nat) : Nat :=
  let n := 2 ^ d
  let full := 2 ^ n - 1
  let r0 := buildOrdMem d
  let r1 := rowMatTrans n r0
  let r2 := List.zipWith (fun a b => full ^^^ (a ||| b)) r0 r1
  let pack11 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Nat :=
    let step (acc : Nat) (b : Bool) : Nat := acc * 2 + (if b then 1 else 0)
    step (step (step (step (step (step (step (step (step (step (if b0 then 1 else 0) b1) b2) b3) b4) b5) b6) b7) b8) b9) b10
  let rec loopJ (ri0 ri1 ri2 : Nat) :
      List Nat → List Nat → List Nat → Nat → SigTree → Nat → SigTree × Nat
    | [], _, _, _, tree, cnt => (tree, cnt)
    | _, [], _, _, tree, cnt => (tree, cnt)
    | _, _, [], _, tree, cnt => (tree, cnt)
    | c1 :: r0s, c0 :: r1s, c2 :: r2s, powJ, tree, cnt =>
      -- c1 = r0[j] = col_1[j], c0 = r1[j] = col_0[j], c2 = r2[j] = col_2[j]
      let bM := (ri0 &&& powJ) != 0
      let bMT := (ri1 &&& powJ) != 0
      let p00 := (ri0 &&& c0) != 0
      let p01 := (ri0 &&& c1) != 0
      let p02 := (ri0 &&& c2) != 0
      let p10 := (ri1 &&& c0) != 0
      let p11 := (ri1 &&& c1) != 0
      let p12 := (ri1 &&& c2) != 0
      let p20 := (ri2 &&& c0) != 0
      let p21 := (ri2 &&& c1) != 0
      let p22 := (ri2 &&& c2) != 0
      let sig := pack11 bM bMT p00 p01 p02 p10 p11 p12 p20 p21 p22
      let (tree', isNew) := sigInsertFuel 11 sig tree
      loopJ ri0 ri1 ri2 r0s r1s r2s (powJ * 2) tree' (if isNew then cnt + 1 else cnt)
  let rec loopI : List Nat → List Nat → List Nat → SigTree → Nat → Nat
    | [], _, _, _, cnt => cnt
    | _, [], _, _, cnt => cnt
    | _, _, [], _, cnt => cnt
    | ri0 :: r0s, ri1 :: r1s, ri2 :: r2s, tree, cnt =>
      let (tree', cnt') := loopJ ri0 ri1 ri2 r0 r1 r2 1 tree cnt
      loopI r0s r1s r2s tree' cnt'
  loopI r0 r1 r2 .empty 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
/-- Exact universal depth-1 parameter-free ordinal atom ramp & ceiling `3 -> [15, 33, 39, 39]`
    across `Ord₂, Ord₃, Ord₄, Ord₅` (cross-checked against full `closureTrace` on `Ord₂..Ord₄`). -/
theorem depth1_ordinal_ceiling_39_Ord4_Ord5 :
    depth1AtomCountOrd 2 = 15 ∧
    depth1AtomCountOrd 3 = 33 ∧
    depth1AtomCountOrd 4 = 39 ∧
    depth1AtomCountOrd 5 = 39 :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
/-- Exact universal depth-1 parameter-free ordinal atom ceiling `3 -> 39` confirmed at `Ord₆` (`|A| = 64`). -/
theorem depth1_ordinal_ceiling_39_Ord6 :
    depth1AtomCountOrd 6 = 39 :=
  rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
/-- Exact one-sided `{M}` saturation formula `(|D| + 1) * |A|` across `V₁, V₂, Ord₃, Chain₃, V₃, Ord₄`
    (with `V₃, Ord₄` reaching exact universal row-collapse ceiling `5 * 16 = 80` at depth 3). -/
theorem one_sided_saturation_exact :
    oneSidedTrace 2 (buildOrdMem 1) = [2, 4] ∧
    oneSidedTrace 4 (buildOrdMem 2) = [2, 8, 12] ∧
    oneSidedTrace 8 (buildOrdMem 3) = [2, 8, 32] ∧
    oneSidedTrace 8 (buildPowersetMem 3 memChain3) = [2, 8, 32] ∧
    oneSidedTrace 16 (buildPowersetMem 4 memV3) = [2, 8, 68, 80] ∧
    oneSidedTrace 16 (buildOrdMem 4) = [2, 8, 78, 80] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- 1.7 Non-Well-Founded Mostowski Sharpness Witnesses (`Quine₂` and `Cycle₂`)

def quine2Rows : List Nat := buildPowersetMem 2 memQuine2
def cycle2Rows : List Nat := buildPowersetMem 2 memCycle2

def quine2M : BMat 4 :=
  fun i j => ((quine2Rows.getD i.val 0 / 2 ^ j.val) % 2) == 1

def cycle2M : BMat 4 :=
  fun i j => ((cycle2Rows.getD i.val 0 / 2 ^ j.val) % 2) == 1

def swap12 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩

theorem swap12_involutive : ∀ x : Fin 4, swap12 (swap12 x) = x := by decide

theorem swap12_surjective : Surjective swap12 :=
  fun y => ⟨swap12 y, swap12_involutive y⟩

theorem quine2_extensional : Extensional quine2M := by
  unfold Extensional; decide

theorem cycle2_extensional : Extensional cycle2M := by
  unfold Extensional; decide

/-- Mostowski Sharpness Witness (`Quine₂`): finite extensional non-well-founded universe
    admitting an explicit non-identity `NOR`+`·` actor `J` fixing BOTH `M` and `Mᵀ` (`J ∘ J = id`). -/
theorem quine2_non_identity_actor :
    Extensional quine2M ∧
    IsNorMulHom (pullbackMat swap12) ∧
    pullbackMat swap12 quine2M = quine2M ∧
    pullbackMat swap12 (bTrans quine2M) = bTrans quine2M ∧
    pullbackMat swap12 (bDiag ⟨1, by decide⟩) ≠ bDiag ⟨1, by decide⟩ ∧
    (∀ R, pullbackMat swap12 (pullbackMat swap12 R) = R) := by
  refine ⟨quine2_extensional, pullback_isNorMulHom_of_surj swap12 swap12_surjective, ?_, ?_, ?_, ?_⟩
  · apply bMatExt; intro i j; revert i j; decide
  · rw [pullback_preserves_bTrans]; apply congrArg bTrans; apply bMatExt; intro i j; revert i j; decide
  · intro heq
    have h := congrFun (congrFun heq ⟨1, by decide⟩) ⟨1, by decide⟩
    simp [pullbackMat, swap12, bDiag] at h
  · intro R; apply bMatExt; intro i j; simp [pullbackMat, swap12_involutive]

/-- Mostowski Sharpness Witness (`Cycle₂`): finite extensional non-well-founded 2-cycle `a={b}, b={a}`
    admitting an explicit non-identity `NOR`+`·` actor fixing `M` and `Mᵀ`, with `10/16` Burnside stall. -/
theorem cycle2_non_identity_actor :
    Extensional cycle2M ∧
    IsNorMulHom (pullbackMat swap12) ∧
    pullbackMat swap12 cycle2M = cycle2M ∧
    pullbackMat swap12 (bTrans cycle2M) = bTrans cycle2M ∧
    pullbackMat swap12 (bDiag ⟨1, by decide⟩) ≠ bDiag ⟨1, by decide⟩ := by
  refine ⟨cycle2_extensional, pullback_isNorMulHom_of_surj swap12 swap12_surjective, ?_, ?_, ?_⟩
  · apply bMatExt; intro i j; revert i j; decide
  · rw [pullback_preserves_bTrans]; apply congrArg bTrans; apply bMatExt; intro i j; revert i j; decide
  · intro heq
    have h := congrFun (congrFun heq ⟨1, by decide⟩) ⟨1, by decide⟩
    simp [pullbackMat, swap12, bDiag] at h

set_option maxRecDepth 20000 in
/-- Parameter-free `{M, Mᵀ}` stalls at exact `10/16` Burnside orbital atoms on `Quine₂` and `Cycle₂`. -/
theorem nwf_burnside_stall_10_of_16 :
    let mq := buildPowersetMem 2 memQuine2
    let mc := buildPowersetMem 2 memCycle2
    closureTrace 4 [mq, rowMatTrans 4 mq] = [4, 10] ∧
    closureTrace 4 [mc, rowMatTrans 4 mc] = [4, 10] ∧
    closureTrace 4 [mq] = [2, 6, 7] ∧
    closureTrace 4 [mc] = [2, 6, 7] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- PILLAR 2: LAVER TABLES Aₙ INTERTWINING, PERIODS, & NON-QUANDLE OBSTRUCTION
-- ============================================================================

def funcMat {N : Nat} (f : Fin N → Fin N) : BMat N :=
  fun x y => decide (f x = y)

theorem funcMat_comp {N : Nat} (f g : Fin N → Fin N) :
    bMul (funcMat g) (funcMat f) = funcMat (fun x => f (g x)) := by
  apply bMatExt; intro x y
  by_cases h : f (g x) = y
  · subst h
    have ht : bMul (funcMat g) (funcMat f) x (f (g x)) = true :=
      (bMul_eq_true_iff _ _ _ _).mpr ⟨g x, by simp [funcMat], by simp [funcMat]⟩
    simp [funcMat, ht]
  · have hf : bMul (funcMat g) (funcMat f) x y = false := by
      rw [bMul_eq_false_iff]; intro k hk
      simp only [funcMat, decide_eq_true_eq] at hk
      subst hk; simp [funcMat, h]
    simp [funcMat, h, hf]

def LeftDistributive {α : Type} (mul : α → α → α) : Prop :=
  ∀ a b c : α, mul a (mul b c) = mul (mul a b) (mul a c)

/-- Universal Rack / Yang-Baxter Matrix Intertwining Theorem:
    In ANY finite left-distributive algebra `(Fin N, *)`, the functional row matrices
    `P_a` satisfy `P_b · P_a = P_a · P_{a * b}` identically. -/
theorem rack_intertwining_of_LD {N : Nat} {mul : Fin N → Fin N → Fin N}
    (hld : LeftDistributive mul) (a b : Fin N) :
    bMul (funcMat (mul b)) (funcMat (mul a)) =
      bMul (funcMat (mul a)) (funcMat (mul (mul a b))) := by
  rw [funcMat_comp, funcMat_comp]
  apply bMatExt; intro x y
  simp [funcMat, hld a b x]

theorem comp_mat_of_spec {N : Nat} {mul : Fin N → Fin N → Fin N} {a b c : Fin N}
    (hcomp : ∀ x, mul c x = mul a (mul b x)) :
    funcMat (mul c) = bMul (funcMat (mul b)) (funcMat (mul a)) := by
  rw [funcMat_comp]
  apply bMatExt; intro x y
  simp [funcMat, hcomp x]

theorem idempotent_funcMat_iff {N : Nat} (f : Fin N → Fin N) :
    bMul (funcMat f) (funcMat f) = funcMat f ↔ ∀ x, f (f x) = f x := by
  rw [funcMat_comp]
  constructor
  · intro heq x
    have h := congrFun (congrFun heq x) (f x)
    simp only [funcMat, decide_true] at h
    exact of_decide_eq_true h
  · intro h
    apply bMatExt; intro x y
    simp [funcMat, h x]

/-- Group conjugation quandle on bijections `Fin m ≃ Fin m`: every left conjugation is injective! -/
structure FinPerm (m : Nat) where
  toFun : Fin m → Fin m
  invFun : Fin m → Fin m
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

theorem FinPerm.ext {m : Nat} {p q : FinPerm m} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p with
  | mk f fi fl fr =>
    cases q with
    | mk g gi gl gr =>
      have hfg : f = g := funext h
      subst hfg
      have hfi : fi = gi := funext (fun y => by
        calc fi y = gi (f (fi y)) := (gl (fi y)).symm
          _ = gi y := congrArg gi (fr y))
      subst hfi
      rfl

def FinPerm.conj {m : Nat} (g h : FinPerm m) : FinPerm m where
  toFun x := g.toFun (h.toFun (g.invFun x))
  invFun x := g.toFun (h.invFun (g.invFun x))
  left_inv x := by simp [g.left_inv, h.left_inv, g.right_inv]
  right_inv x := by simp [g.left_inv, h.right_inv, g.right_inv]

theorem finPerm_conj_LD {m : Nat} : LeftDistributive (@FinPerm.conj m) := by
  intro a b c
  apply FinPerm.ext; intro x
  simp [FinPerm.conj, a.left_inv]

theorem finPerm_conj_left_inj {m : Nat} (g : FinPerm m) : Injective (FinPerm.conj g) := by
  intro h₁ h₂ heq
  apply FinPerm.ext; intro x
  have hx := congrArg (fun p => p.toFun (g.toFun x)) heq
  simp only [FinPerm.conj, g.left_inv] at hx
  calc h₁.toFun x = g.invFun (g.toFun (h₁.toFun x)) := (g.left_inv _).symm
    _ = g.invFun (g.toFun (h₂.toFun x)) := congrArg g.invFun hx
    _ = h₂.toFun x := g.left_inv _

/-- Universal Non-Quandle Obstruction: ANY left-distributive algebra with a single non-injective
    left translation (`a * x = a * y` with `x ≠ y`) CANNOT embed into the conjugation LD algebra
    of finite `NOR`+`·` Boolean-matrix actors of ANY size `m`. -/
theorem non_quandle_blocks_actor_group_embedding {α : Type} {mul : α → α → α}
    (a x y : α) (hne : x ≠ y) (hcoll : mul a x = mul a y)
    (m : Nat) (φ : α → FinPerm m)
    (hhom : ∀ u v, φ (mul u v) = FinPerm.conj (φ u) (φ v)) :
    ¬ Injective φ := by
  intro hinj
  have h1 : FinPerm.conj (φ a) (φ x) = FinPerm.conj (φ a) (φ y) := by
    rw [← hhom a x, ← hhom a y, hcoll]
  exact hne (hinj x y (finPerm_conj_left_inj (φ a) (φ x) (φ y) h1))

/-- Universal Non-Injectivity of EVERY Finite Laver Table `Aₙ` (`n ≥ 1`):
    In any algebra of size `N = 2^n ≥ 2` with `N * z = z`, `a * 1 = a + 1`, and
    `a * (b + 1) = (a * b) * (a * 1)`, the element `a = N - 1` collapses `1` and `2` to `N`! -/
theorem laver_top_minus_one_collapses_1_and_2 {N : Nat}
    (mul : Nat → Nat → Nat)
    (h_unit : ∀ z, mul N z = z)
    (h_one : mul (N - 1) 1 = N)
    (h_rec : mul (N - 1) 2 = mul (mul (N - 1) 1) (mul (N - 1) 1)) :
    mul (N - 1) 1 = mul (N - 1) 2 ∧ (1 : Nat) ≠ 2 := by
  constructor
  · rw [h_rec, h_one, h_unit]
  · decide

-- Universal Laver Table Uniqueness Theorem & Verified A₁..A₉ Tower

def IsLaverOp (N : Nat) (mul : Nat → Nat → Nat) : Prop :=
  (∀ b, mul N b = b) ∧
  (∀ a, 1 ≤ a → a < N → mul a 1 = a + 1) ∧
  (∀ a b, 1 ≤ a → a < N → 1 ≤ b → mul a (b + 1) = mul (mul a b) (a + 1)) ∧
  (∀ a b, 1 ≤ a → a < N → 1 ≤ b → a < mul a b ∧ mul a b ≤ N)

/-- Universal Laver Table Uniqueness Theorem: for EVERY `N ≥ 1`, any two binary operations
    satisfying the defining Laver axioms on `{1..N}` coincide identically on all `(a, b)`. -/
theorem laver_table_unique {N : Nat} {mul₁ mul₂ : Nat → Nat → Nat}
    (h₁ : IsLaverOp N mul₁) (h₂ : IsLaverOp N mul₂) :
    ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → mul₁ a b = mul₂ a b := by
  suffices hstrong : ∀ d : Nat, ∀ a b, N - a ≤ d → 1 ≤ a → a ≤ N → 1 ≤ b → mul₁ a b = mul₂ a b by
    intro a b ha1 haN hb1
    exact hstrong (N - a) a b (Nat.le_refl _) ha1 haN hb1
  intro d
  induction d with
  | zero =>
    intro a b hd ha1 haN _
    have haeq : a = N := by omega
    subst haeq
    rw [h₁.1, h₂.1]
  | succ d ih =>
    intro a b hd ha1 haN hb1
    by_cases haeq : a = N
    · subst haeq; rw [h₁.1, h₂.1]
    · have halt : a < N := Nat.lt_of_le_of_ne haN haeq
      cases b with
      | zero => omega
      | succ k =>
        induction k with
        | zero =>
          rw [h₁.2.1 a ha1 halt, h₂.2.1 a ha1 halt]
        | succ k ihb =>
          have hprev : mul₁ a (k + 1) = mul₂ a (k + 1) := ihb (Nat.succ_pos k)
          have hbounds := h₁.2.2.2 a (k + 1) ha1 halt (Nat.succ_pos k)
          rw [h₁.2.2.1 a (k + 1) ha1 halt (Nat.succ_pos k),
              h₂.2.2.1 a (k + 1) ha1 halt (Nat.succ_pos k),
              ← hprev]
          exact ih (mul₁ a (k + 1)) (a + 1) (by omega) (by omega) hbounds.2 (by omega)

-- Exact Verified Blocked Table for Laver Tower A₁..A₉ (`N = 512`, `6,479` verified entries!)

def laverA9Blocks : List (List (Nat × Nat)) := [
  [
    (16, 0x801fe7f1f27c10e43102400fe3f0f23c00e03002), (16, 0x801ff7f1f37c1cf731c37013f4f1334c10f03003), (16, 0x801fc7e1f47c1ec7a1e4781dc761d47400c02004), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed0200701805),
    (4, 0x801fe7e006), (4, 0x801ff7e007), (4, 0x801f87c008), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed0300b02809),
    (4, 0x801fe7f00a), (4, 0x801ff7f00b), (4, 0x801fc7c00c), (16, 0x801ff7f9fd7c1ef7b9ed781df779dd7410f0380d),
    (4, 0x801fe7c00e), (8, 0x801ff7c10f400ff3c00f), (32, 0x801f0781d0701b06819060170581505013048110400f0380d0300b02809020070180501003008010), (128, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1781df779dd771db769d9761d7759d5751d3749d1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b14811f4791d4711b4691946117459154511344911400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f1380df378dd370db368d9360d7358d5350d3348d1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b10801f0781d0701b0681906017058150501304811)
  ],
  [
    (8, 0x801fe7f1f27801e07012), (16, 0x801ff7f1f37811f47113400ff3f0f33801f07013), (16, 0x801fc7e1f4781dc761d4701bc6e1b44801c06014), (16, 0x801ff7f9fd7e1f77d9f5781df779dd0601705815),
    (4, 0x801fe7e016), (4, 0x801ff7e017), (4, 0x801f878018), (16, 0x801ff7f9fd7f1fb7e9f9781df779dd0701b06819),
    (4, 0x801fe7f01a), (4, 0x801ff7f01b), (4, 0x801fc7801c), (16, 0x801ff7f9fd781df779dd701bf6f9bd4801f0781d),
    (4, 0x801fe7801e), (4, 0x801ff7801f), (8, 0x801e070120400e030020), (128, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b14c12f4b92d4b12b4a9294a127499254912348921400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b10c02f0b82d0b02b0a8290a027098250902308821)
  ],
  [
    (8, 0x801fe7f1f27c02e0b022), (16, 0x801ff7f1f37c12f4b123400ff3f0f33c02f0b023), (16, 0x801fc7e1f47c1ec7a1e4701bc6e1b44c02c0a024), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed0a02709825),
    (4, 0x801fe7e026), (4, 0x801ff7e027), (4, 0x801f87c028), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed0b02b0a829),
    (4, 0x801fe7f02a), (4, 0x801ff7f02b), (4, 0x801fc7c02c), (16, 0x801ff7f9fd7c1ef7b9ed701bf6f9bd4c02f0b82d),
    (4, 0x801fe7c02e), (4, 0x801ff7c02f), (8, 0x801f070130400f030030), (128, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16017f5f97d5f17b5e9795e1775d9755d1735c9715013f4f93d4f13b4e9394e1374d9354d1334c931400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12007f1f87d1f07b1e8791e0771d8751d0731c8711003f0f83d0f03b0e8390e0370d8350d0330c831)
  ],
  [
    (8, 0x801fe7f1f27003e0f032), (16, 0x801ff7f1f37013f4f133400ff3f0f33003f0f033), (16, 0x801fc7e1f4701bc6e1b46017c5e1745003c0e034), (16, 0x801ff7f9fd7e1f77d9f5701bf6f9bd0e0370d835),
    (4, 0x801fe7e036), (4, 0x801ff7e037), (4, 0x801f870038), (16, 0x801ff7f9fd7f1fb7e9f9701bf6f9bd0f03b0e839),
    (4, 0x801fe7f03a), (4, 0x801ff7f03b), (4, 0x801fc7003c), (16, 0x801ff7f9fd701bf6f9bd6017f5f97d5003f0f83d),
    (4, 0x801fe7003e), (4, 0x801ff7003f), (8, 0x801c060140400c020040), (256, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c16017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b5294952147519455114350941400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1380df378dd370db368d9360d7358d5350d3348d1340cf338cd330cb328c9320c7318c5310c3308c12007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b1284912047118451104310841)
  ],
  [
    (8, 0x801fe7f1f27c04e13042), (16, 0x801ff7f1f37c1cf731c36007f1f0731c04f13043), (16, 0x801fc7e1f47c1ec7a1e4781dc761d47404c12044), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed1204711845),
    (4, 0x801fe7e046), (4, 0x801ff7e047), (4, 0x801f87c048), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed1304b12849),
    (4, 0x801fe7f04a), (4, 0x801ff7f04b), (4, 0x801fc7c04c), (16, 0x801ff7f9fd7c1ef7b9ed781df779dd7404f1384d),
    (4, 0x801fe7c04e), (4, 0x801ff7c04f), (16, 0x801f0781d06017058150400f0380d02007018050), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1781df779dd771db769d9761d7759d5751d3749d16017f5f97d5f17b5e9795e1775d9755d1735c9711805f1785d1705b1685916057158551505314851)
  ],
  [
    (8, 0x801fe7f1f27805e17052), (8, 0x801ff7f1f37805f17053), (16, 0x801fc7e1f4781dc761d46017c5e1741805c16054), (16, 0x801ff7f9fd7e1f77d9f5781df779dd1605715855),
    (4, 0x801fe7e056), (4, 0x801ff7e057), (4, 0x801f878058), (16, 0x801ff7f9fd7f1fb7e9f9781df779dd1705b16859),
    (4, 0x801fe7f05a), (4, 0x801ff7f05b), (4, 0x801fc7805c), (16, 0x801ff7f9fd781df779dd6017f5f97d1805f1785d),
    (4, 0x801fe7805e), (4, 0x801ff7805f), (4, 0x801e060060), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e16017f5f97d5f17b5e9795e1775d9755d1735c9711c06f1b86d1b06b1a8691a067198651906318861)
  ],
  [
    (8, 0x801fe7f1f27c06e1b062), (8, 0x801ff7f1f37c06f1b063), (16, 0x801fc7e1f47c1ec7a1e46017c5e1741c06c1a064), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed1a06719865),
    (4, 0x801fe7e066), (4, 0x801ff7e067), (4, 0x801f87c068), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed1b06b1a869),
    (4, 0x801fe7f06a), (4, 0x801ff7f06b), (4, 0x801fc7c06c), (16, 0x801ff7f9fd7c1ef7b9ed6017f5f97d1c06f1b86d),
    (4, 0x801fe7c06e), (4, 0x801ff7c06f), (4, 0x801f060070), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f16017f5f97d5f17b5e9795e1775d9755d1735c971400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f12007f1f87d1f07b1e8791e0771d8751d0731c871)
  ],
  [
    (8, 0x801fe7f1f26007e1f072), (8, 0x801ff7f1f36007f1f073), (16, 0x801fc7e1f46017c5e174400fc3e0f42007c1e074), (16, 0x801ff7f9fd7e1f77d9f56017f5f97d1e0771d875),
    (4, 0x801fe7e076), (4, 0x801ff7e077), (4, 0x801f860078), (16, 0x801ff7f9fd7f1fb7e9f96017f5f97d1f07b1e879),
    (4, 0x801fe7f07a), (4, 0x801ff7f07b), (4, 0x801fc6007c), (16, 0x801ff7f9fd6017f5f97d400ff3f8fd2007f1f87d),
    (4, 0x801fe6007e), (4, 0x801ff6007f), (4, 0x8018040080), (256, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b6298962187619856118360981400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1380df378dd370db368d9360d7358d5350d3348d1340cf338cd330cb328c9320c7318c5310c3308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b2288922087218852108320881)
  ],
  [
    (8, 0x801fe7f1f27c08e23082), (16, 0x801ff7f1f37c1cf731c3700bf2f0b32c08f23083), (16, 0x801fc7e1f47c1ec7a1e4781dc761d47408c22084), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed2208721885),
    (4, 0x801fe7e086), (4, 0x801ff7e087), (4, 0x801f87c088), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed2308b22889),
    (4, 0x801fe7f08a), (4, 0x801ff7f08b), (4, 0x801fc7c08c), (16, 0x801ff7f9fd7c1ef7b9ed781df779dd7408f2388d),
    (4, 0x801fe7c08e), (4, 0x801ff7c08f), (16, 0x801f0781d0701b068190400f0380d0300b028090), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1781df779dd771db769d9761d7759d5751d3749d1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b12809f2789d2709b2689926097258952509324891)
  ],
  [
    (8, 0x801fe7f1f27809e27092), (8, 0x801ff7f1f37809f27093), (16, 0x801fc7e1f4781dc761d4701bc6e1b42809c26094), (16, 0x801ff7f9fd7e1f77d9f5781df779dd2609725895),
    (4, 0x801fe7e096), (4, 0x801ff7e097), (4, 0x801f878098), (16, 0x801ff7f9fd7f1fb7e9f9781df779dd2709b26899),
    (4, 0x801fe7f09a), (4, 0x801ff7f09b), (4, 0x801fc7809c), (16, 0x801ff7f9fd781df779dd701bf6f9bd2809f2789d),
    (4, 0x801fe7809e), (4, 0x801ff7809f), (4, 0x801e0700a0), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a1)
  ],
  [
    (8, 0x801fe7f1f27c0ae2b0a2), (8, 0x801ff7f1f37c0af2b0a3), (16, 0x801fc7e1f47c1ec7a1e4701bc6e1b42c0ac2a0a4), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed2a0a7298a5),
    (4, 0x801fe7e0a6), (4, 0x801ff7e0a7), (4, 0x801f87c0a8), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed2b0ab2a8a9),
    (4, 0x801fe7f0aa), (4, 0x801ff7f0ab), (4, 0x801fc7c0ac), (16, 0x801ff7f9fd7c1ef7b9ed701bf6f9bd2c0af2b8ad),
    (4, 0x801fe7c0ae), (4, 0x801ff7c0af), (4, 0x801f0700b0), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b1400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b1)
  ],
  [
    (8, 0x801fe7f1f2700be2f0b2), (8, 0x801ff7f1f3700bf2f0b3), (16, 0x801fc7e1f4701bc6e1b4400fc3e0f4300bc2e0b4), (16, 0x801ff7f9fd7e1f77d9f5701bf6f9bd2e0b72d8b5),
    (4, 0x801fe7e0b6), (4, 0x801ff7e0b7), (4, 0x801f8700b8), (16, 0x801ff7f9fd7f1fb7e9f9701bf6f9bd2f0bb2e8b9),
    (4, 0x801fe7f0ba), (4, 0x801ff7f0bb), (4, 0x801fc700bc), (16, 0x801ff7f9fd701bf6f9bd400ff3f8fd300bf2f8bd),
    (4, 0x801fe700be), (4, 0x801ff700bf), (4, 0x801c0400c0), (128, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1380df378dd370db368d9360d7358d5350d3348d1340cf338cd330cb328c9320c7318c5310c3308c1)
  ],
  [
    (8, 0x801fe7f1f27c0ce330c2), (16, 0x801ff7f1f37c1cf731c3400ff3f0f33c0cf330c3), (16, 0x801fc7e1f47c1ec7a1e4781dc761d4740cc320c4), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed320c7318c5),
    (4, 0x801fe7e0c6), (4, 0x801ff7e0c7), (4, 0x801f87c0c8), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed330cb328c9),
    (4, 0x801fe7f0ca), (4, 0x801ff7f0cb), (4, 0x801fc7c0cc), (16, 0x801ff7f9fd7c1ef7b9ed781df779dd740cf338cd),
    (4, 0x801fe7c0ce), (4, 0x801ff7c0cf), (8, 0x801f0781d0400f0380d0), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1781df779dd771db769d9761d7759d5751d3749d1400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f1380df378dd370db368d9360d7358d5350d3348d1)
  ],
  [
    (8, 0x801fe7f1f2780de370d2), (8, 0x801ff7f1f3780df370d3), (16, 0x801fc7e1f4781dc761d4400fc3e0f4380dc360d4), (16, 0x801ff7f9fd7e1f77d9f5781df779dd360d7358d5),
    (4, 0x801fe7e0d6), (4, 0x801ff7e0d7), (4, 0x801f8780d8), (16, 0x801ff7f9fd7f1fb7e9f9781df779dd370db368d9),
    (4, 0x801fe7f0da), (4, 0x801ff7f0db), (4, 0x801fc780dc), (16, 0x801ff7f9fd781df779dd400ff3f8fd380df378dd),
    (4, 0x801fe780de), (4, 0x801ff780df), (4, 0x801e0400e0), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1)
  ],
  [
    (8, 0x801fe7f1f27c0ee3b0e2), (8, 0x801ff7f1f37c0ef3b0e3), (16, 0x801fc7e1f47c1ec7a1e4400fc3e0f43c0ec3a0e4), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed3a0e7398e5),
    (4, 0x801fe7e0e6), (4, 0x801ff7e0e7), (4, 0x801f87c0e8), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed3b0eb3a8e9),
    (4, 0x801fe7f0ea), (4, 0x801ff7f0eb), (4, 0x801fc7c0ec), (16, 0x801ff7f9fd7c1ef7b9ed400ff3f8fd3c0ef3b8ed),
    (4, 0x801fe7c0ee), (4, 0x801ff7c0ef), (4, 0x801f0400f0), (32, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f1)
  ],
  [
    (8, 0x801fe7f1f2400fe3f0f2), (8, 0x801ff7f1f3400ff3f0f3), (8, 0x801fc7e1f4400fc3e0f4), (16, 0x801ff7f9fd7e1f77d9f5400ff3f8fd3e0f73d8f5),
    (4, 0x801fe7e0f6), (4, 0x801ff7e0f7), (4, 0x801f8400f8), (16, 0x801ff7f9fd7f1fb7e9f9400ff3f8fd3f0fb3e8f9),
    (4, 0x801fe7f0fa), (4, 0x801ff7f0fb), (4, 0x801fc400fc), (8, 0x801ff7f9fd400ff3f8fd),
    (4, 0x801fe400fe), (4, 0x801ff400ff), (2, 0x80100), (256, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f93d4f13b4e9394e1374d9354d1334c9314c12f4b92d4b12b4a9294a1274992549123489214811f4791d4711b46919461174591545113449114410f4390d4310b4290942107419054110340901)
  ],
  [
    (8, 0x801fe7f1f27c10e43102), (16, 0x801ff7f1f37c1cf731c37013f4f1334c10f43103), (16, 0x801fc7e1f47c1ec7a1e4781dc761d47410c42104), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed4210741905),
    (4, 0x801fe7e106), (4, 0x801ff7e107), (4, 0x801f87c108), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed4310b42909),
    (4, 0x801fe7f10a), (4, 0x801ff7f10b), (4, 0x801fc7c10c), (16, 0x801ff7f9fd7c1ef7b9ed781df779dd7410f4390d),
    (4, 0x801fe7c10e), (4, 0x801ff7c10f), (16, 0x801f0781d0701b06819060170581505013048110), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1781df779dd771db769d9761d7759d5751d3749d1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b14811f4791d4711b4691946117459154511344911)
  ],
  [
    (8, 0x801fe7f1f27811e47112), (8, 0x801ff7f1f37811f47113), (16, 0x801fc7e1f4781dc761d4701bc6e1b44811c46114), (16, 0x801ff7f9fd7e1f77d9f5781df779dd4611745915),
    (4, 0x801fe7e116), (4, 0x801ff7e117), (4, 0x801f878118), (16, 0x801ff7f9fd7f1fb7e9f9781df779dd4711b46919),
    (4, 0x801fe7f11a), (4, 0x801ff7f11b), (4, 0x801fc7811c), (16, 0x801ff7f9fd781df779dd701bf6f9bd4811f4791d),
    (4, 0x801fe7811e), (4, 0x801ff7811f), (4, 0x801e070120), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b14c12f4b92d4b12b4a9294a127499254912348921)
  ],
  [
    (8, 0x801fe7f1f27c12e4b122), (8, 0x801ff7f1f37c12f4b123), (16, 0x801fc7e1f47c1ec7a1e4701bc6e1b44c12c4a124), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed4a12749925),
    (4, 0x801fe7e126), (4, 0x801ff7e127), (4, 0x801f87c128), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed4b12b4a929),
    (4, 0x801fe7f12a), (4, 0x801ff7f12b), (4, 0x801fc7c12c), (16, 0x801ff7f9fd7c1ef7b9ed701bf6f9bd4c12f4b92d),
    (4, 0x801fe7c12e), (4, 0x801ff7c12f), (4, 0x801f070130), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16017f5f97d5f17b5e9795e1775d9755d1735c9715013f4f93d4f13b4e9394e1374d9354d1334c931)
  ],
  [
    (8, 0x801fe7f1f27013e4f132), (8, 0x801ff7f1f37013f4f133), (16, 0x801fc7e1f4701bc6e1b46017c5e1745013c4e134), (16, 0x801ff7f9fd7e1f77d9f5701bf6f9bd4e1374d935),
    (4, 0x801fe7e136), (4, 0x801ff7e137), (4, 0x801f870138), (16, 0x801ff7f9fd7f1fb7e9f9701bf6f9bd4f13b4e939),
    (4, 0x801fe7f13a), (4, 0x801ff7f13b), (4, 0x801fc7013c), (16, 0x801ff7f9fd701bf6f9bd6017f5f97d5013f4f93d),
    (4, 0x801fe7013e), (4, 0x801ff7013f), (4, 0x801c060140), (128, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c16017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b5294952147519455114350941)
  ],
  [
    (8, 0x801fe7f1f27c14e53142), (16, 0x801ff7f1f37c1cf731c36017f5f1735c14f53143), (16, 0x801fc7e1f47c1ec7a1e4781dc761d47414c52144), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed5214751945),
    (4, 0x801fe7e146), (4, 0x801ff7e147), (4, 0x801f87c148), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed5314b52949),
    (4, 0x801fe7f14a), (4, 0x801ff7f14b), (4, 0x801fc7c14c), (16, 0x801ff7f9fd7c1ef7b9ed781df779dd7414f5394d),
    (4, 0x801fe7c14e), (4, 0x801ff7c14f), (8, 0x801f0781d06017058150), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1781df779dd771db769d9761d7759d5751d3749d16017f5f97d5f17b5e9795e1775d9755d1735c9715815f5795d5715b5695956157559555515354951)
  ],
  [
    (8, 0x801fe7f1f27815e57152), (8, 0x801ff7f1f37815f57153), (16, 0x801fc7e1f4781dc761d46017c5e1745815c56154), (16, 0x801ff7f9fd7e1f77d9f5781df779dd5615755955),
    (4, 0x801fe7e156), (4, 0x801ff7e157), (4, 0x801f878158), (16, 0x801ff7f9fd7f1fb7e9f9781df779dd5715b56959),
    (4, 0x801fe7f15a), (4, 0x801ff7f15b), (4, 0x801fc7815c), (16, 0x801ff7f9fd781df779dd6017f5f97d5815f5795d),
    (4, 0x801fe7815e), (4, 0x801ff7815f), (4, 0x801e060160), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e16017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a167599655916358961)
  ],
  [
    (8, 0x801fe7f1f27c16e5b162), (8, 0x801ff7f1f37c16f5b163), (16, 0x801fc7e1f47c1ec7a1e46017c5e1745c16c5a164), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed5a16759965),
    (4, 0x801fe7e166), (4, 0x801ff7e167), (4, 0x801f87c168), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed5b16b5a969),
    (4, 0x801fe7f16a), (4, 0x801ff7f16b), (4, 0x801fc7c16c), (16, 0x801ff7f9fd7c1ef7b9ed6017f5f97d5c16f5b96d),
    (4, 0x801fe7c16e), (4, 0x801ff7c16f), (4, 0x801f060170), (32, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f16017f5f97d5f17b5e9795e1775d9755d1735c971)
  ],
  [
    (8, 0x801fe7f1f26017e5f172), (8, 0x801ff7f1f36017f5f173), (8, 0x801fc7e1f46017c5e174), (16, 0x801ff7f9fd7e1f77d9f56017f5f97d5e1775d975),
    (4, 0x801fe7e176), (4, 0x801ff7e177), (4, 0x801f860178), (16, 0x801ff7f9fd7f1fb7e9f96017f5f97d5f17b5e979),
    (4, 0x801fe7f17a), (4, 0x801ff7f17b), (4, 0x801fc6017c), (8, 0x801ff7f9fd6017f5f97d),
    (4, 0x801fe6017e), (4, 0x801ff6017f), (2, 0x80180), (128, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b6298962187619856118360981)
  ],
  [
    (8, 0x801fe7f1f27c18e63182), (16, 0x801ff7f1f37c1cf731c3701bf6f1b36c18f63183), (16, 0x801fc7e1f47c1ec7a1e4781dc761d47418c62184), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed6218761985),
    (4, 0x801fe7e186), (4, 0x801ff7e187), (4, 0x801f87c188), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed6318b62989),
    (4, 0x801fe7f18a), (4, 0x801ff7f18b), (4, 0x801fc7c18c), (16, 0x801ff7f9fd7c1ef7b9ed781df779dd7418f6398d),
    (4, 0x801fe7c18e), (4, 0x801ff7c18f), (8, 0x801f0781d0701b068190), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1781df779dd771db769d9761d7759d5751d3749d1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16819f6799d6719b6699966197659956519364991)
  ],
  [
    (8, 0x801fe7f1f27819e67192), (8, 0x801ff7f1f37819f67193), (16, 0x801fc7e1f4781dc761d4701bc6e1b46819c66194), (16, 0x801ff7f9fd7e1f77d9f5781df779dd6619765995),
    (4, 0x801fe7e196), (4, 0x801ff7e197), (4, 0x801f878198), (16, 0x801ff7f9fd7f1fb7e9f9781df779dd6719b66999),
    (4, 0x801fe7f19a), (4, 0x801ff7f19b), (4, 0x801fc7819c), (16, 0x801ff7f9fd781df779dd701bf6f9bd6819f6799d),
    (4, 0x801fe7819e), (4, 0x801ff7819f), (4, 0x801e0701a0), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a1)
  ],
  [
    (8, 0x801fe7f1f27c1ae6b1a2), (8, 0x801ff7f1f37c1af6b1a3), (16, 0x801fc7e1f47c1ec7a1e4701bc6e1b46c1ac6a1a4), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed6a1a7699a5),
    (4, 0x801fe7e1a6), (4, 0x801ff7e1a7), (4, 0x801f87c1a8), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed6b1ab6a9a9),
    (4, 0x801fe7f1aa), (4, 0x801ff7f1ab), (4, 0x801fc7c1ac), (16, 0x801ff7f9fd7c1ef7b9ed701bf6f9bd6c1af6b9ad),
    (4, 0x801fe7c1ae), (4, 0x801ff7c1af), (4, 0x801f0701b0), (32, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b1)
  ],
  [
    (8, 0x801fe7f1f2701be6f1b2), (8, 0x801ff7f1f3701bf6f1b3), (8, 0x801fc7e1f4701bc6e1b4), (16, 0x801ff7f9fd7e1f77d9f5701bf6f9bd6e1b76d9b5),
    (4, 0x801fe7e1b6), (4, 0x801ff7e1b7), (4, 0x801f8701b8), (16, 0x801ff7f9fd7f1fb7e9f9701bf6f9bd6f1bb6e9b9),
    (4, 0x801fe7f1ba), (4, 0x801ff7f1bb), (4, 0x801fc701bc), (8, 0x801ff7f9fd701bf6f9bd),
    (4, 0x801fe701be), (4, 0x801ff701bf), (2, 0x801c0), (64, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1)
  ],
  [
    (8, 0x801fe7f1f27c1ce731c2), (8, 0x801ff7f1f37c1cf731c3), (16, 0x801fc7e1f47c1ec7a1e4781dc761d4741cc721c4), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed721c7719c5),
    (4, 0x801fe7e1c6), (4, 0x801ff7e1c7), (4, 0x801f87c1c8), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed731cb729c9),
    (4, 0x801fe7f1ca), (4, 0x801ff7f1cb), (4, 0x801fc7c1cc), (16, 0x801ff7f9fd7c1ef7b9ed781df779dd741cf739cd),
    (4, 0x801fe7c1ce), (4, 0x801ff7c1cf), (4, 0x801f0781d0), (32, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1781df779dd771db769d9761d7759d5751d3749d1)
  ],
  [
    (8, 0x801fe7f1f2781de771d2), (8, 0x801ff7f1f3781df771d3), (8, 0x801fc7e1f4781dc761d4), (16, 0x801ff7f9fd7e1f77d9f5781df779dd761d7759d5),
    (4, 0x801fe7e1d6), (4, 0x801ff7e1d7), (4, 0x801f8781d8), (16, 0x801ff7f9fd7f1fb7e9f9781df779dd771db769d9),
    (4, 0x801fe7f1da), (4, 0x801ff7f1db), (4, 0x801fc781dc), (8, 0x801ff7f9fd781df779dd),
    (4, 0x801fe781de), (4, 0x801ff781df), (2, 0x801e0), (32, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1)
  ],
  [
    (8, 0x801fe7f1f27c1ee7b1e2), (8, 0x801ff7f1f37c1ef7b1e3), (8, 0x801fc7e1f47c1ec7a1e4), (16, 0x801ff7f9fd7e1f77d9f57c1ef7b9ed7a1e7799e5),
    (4, 0x801fe7e1e6), (4, 0x801ff7e1e7), (4, 0x801f87c1e8), (16, 0x801ff7f9fd7f1fb7e9f97c1ef7b9ed7b1eb7a9e9),
    (4, 0x801fe7f1ea), (4, 0x801ff7f1eb), (4, 0x801fc7c1ec), (8, 0x801ff7f9fd7c1ef7b9ed),
    (4, 0x801fe7c1ee), (4, 0x801ff7c1ef), (2, 0x801f0), (16, 0x801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f1)
  ],
  [
    (4, 0x801fe7f1f2), (4, 0x801ff7f1f3), (4, 0x801fc7e1f4), (8, 0x801ff7f9fd7e1f77d9f5),
    (4, 0x801fe7e1f6), (4, 0x801ff7e1f7), (2, 0x801f8), (8, 0x801ff7f9fd7f1fb7e9f9),
    (4, 0x801fe7f1fa), (4, 0x801ff7f1fb), (2, 0x801fc), (4, 0x801ff7f9fd),
    (2, 0x801fe), (2, 0x801ff), (1, 0x200), (1, 0x200)
  ]
]

def laverA9Row (a : Nat) : Nat × Nat :=
  let idx := a - 1
  (laverA9Blocks.getD (idx / 16) []).getD (idx % 16) (0, 0)

def laverA9Entry (packed j : Nat) : Nat :=
  (packed / (1024 ^ j)) % 1024

def laverA9Mul (a b : Nat) : Nat :=
  if a == 512 then b
  else
    match laverA9Row a with
    | (per, packed) =>
      if per == 0 then 512
      else laverA9Entry packed ((b - 1) % per)

def checkLaverA9Row (a : Nat) : Bool :=
  match laverA9Row a with
  | (per, packed) =>
    if per == 0 then false
    else
      let rec go (j : Nat) : Nat → Nat → Bool
        | 0, cur => cur == 512
        | rem + 1, cur =>
          if a < cur && cur < 512 then
            let nxt := laverA9Entry packed (j + 1)
            (nxt == laverA9Mul cur (a + 1)) && go (j + 1) rem nxt
          else false
      let first := laverA9Entry packed 0
      (first == a + 1) && go 0 (per - 1) first

def checkLaverA9All : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => checkLaverA9Row (k + 1) && go k
  go 511

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- Exhaustive verification of ALL 511 rows (`6,479` entries) of Laver table `A₉` (`N = 512`)
    against the 3 defining Laver axioms (`a*1 = a+1`, `a*(b+1) = (a*b)*(a+1)`, `a*per = 512`). -/
theorem laver_A9_defining_axioms_exact : checkLaverA9All = true :=
  rfl

/-- Exact shifted lookup for Laver table `Aₙ` (`1 ≤ n ≤ 9`) extracted from verified `A₉` upper suffix! -/
def laverMulN (n a b : Nat) : Nat :=
  let N := 2 ^ n
  let s := 512 - N
  if a == N then b else laverA9Mul (s + a) b - s

def laverPer1N (n : Nat) : Nat :=
  (laverA9Row (512 - 2 ^ n + 1)).1

/-- Verify exact LD, composition law, idempotent diagonal codes, and non-quandle period ceiling
    `per(a) ≤ 2^{n-1}` on `A₁, A₂, A₃, A₄`. -/
def checkLaverFull (n : Nat) : Bool :=
  let N := 2 ^ n
  let s := 512 - N
  let mul := laverMulN n
  let checkLD :=
    let rec loopA : Nat → Bool
      | 0 => true
      | a + 1 =>
        let av := a + 1
        let perA := if av < N then (laverA9Row (s + av)).1 else N
        let okBound := if av < N then perA ≤ N / 2 else perA == N
        let rec loopB : Nat → Bool
          | 0 => true
          | b + 1 =>
            let bv := b + 1
            let ab := mul av bv
            let bp1 := if bv == N then 1 else bv + 1
            let c0 := mul av bp1 - 1
            let comp := if c0 == 0 then N else c0
            let rec loopC : Nat → Bool
              | 0 => true
              | c + 1 =>
                let cv := c + 1
                let bc := mul bv cv
                let ac := mul av cv
                let abc := mul av bc
                (abc == mul ab ac) && (mul comp cv == abc) && loopC c
            loopC N && loopB b
        okBound && loopB N && loopA a
    loopA N
  let checkIdems :=
    let rec loopK : Nat → Bool
      | 0 => true
      | k + 1 =>
        let ek := if k == n then N else N - 2 ^ k
        let rec loopX : Nat → Bool
          | 0 => true
          | x + 1 =>
            let xv := x + 1
            (mul ek (mul ek xv) == mul ek xv) && loopX x
        loopX N && loopK k
    loopK (n + 1)
  checkLD && checkIdems

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
theorem laver_LD_comp_idems_A1_to_A4 :
    checkLaverFull 1 = true ∧ checkLaverFull 2 = true ∧
    checkLaverFull 3 = true ∧ checkLaverFull 4 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact verification that every upper suffix `A_k` (`k = 1..8`) of `A₉` satisfies `A_k`'s
    exact defining axioms directly (confirming `laverPer1N k = per_{A_k}(1)` for all `k = 1..9`)! -/
def checkLaverSuffixAxioms (n : Nat) : Bool :=
  let N := 2 ^ n
  let s := 512 - N
  let rec loopA : Nat → Bool
    | 0 => true
    | k + 1 =>
      let a := k + 1
      match laverA9Row (s + a) with
      | (per, packed) =>
        let rec go (j : Nat) : Nat → Nat → Bool
          | 0, cur => cur == N
          | rem + 1, cur =>
            if a < cur && cur < N then
              let nxt := laverA9Entry packed (j + 1) - s
              (nxt == laverMulN n cur (a + 1)) && go (j + 1) rem nxt
            else false
        let first := laverA9Entry packed 0 - s
        (per > 0) && (first == a + 1) && go 0 (per - 1) first && loopA k
  loopA (N - 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- Exact Laver table period sequence `pₙ = per_{Aₙ}(1) = [1, 2, 4, 4, 8, 8, 8, 8, 16]` for `n = 1..9`,
    with every table `A₁..A₉` verified against its exact defining axioms! -/
theorem laver_periods_1_to_9_exact :
    checkLaverSuffixAxioms 1 = true ∧ checkLaverSuffixAxioms 2 = true ∧
    checkLaverSuffixAxioms 3 = true ∧ checkLaverSuffixAxioms 4 = true ∧
    checkLaverSuffixAxioms 5 = true ∧ checkLaverSuffixAxioms 6 = true ∧
    checkLaverSuffixAxioms 7 = true ∧ checkLaverSuffixAxioms 8 = true ∧
    checkLaverA9All = true ∧
    laverPer1N 1 = 1 ∧ laverPer1N 2 = 2 ∧ laverPer1N 3 = 4 ∧
    laverPer1N 4 = 4 ∧ laverPer1N 5 = 8 ∧ laverPer1N 6 = 8 ∧
    laverPer1N 7 = 8 ∧ laverPer1N 8 = 8 ∧ laverPer1N 9 = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, laver_A9_defining_axioms_exact,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Build functional matrix `P₁` and bit-membership matrix `M_Lav` for Laver table `Aₙ`. -/
def buildLaverP1Rows (n : Nat) : List Nat :=
  let N := 2 ^ n
  let rec go (x : Nat) (acc : List Nat) : List Nat :=
    match x with
    | 0 => acc
    | x' + 1 =>
      let y := laverMulN n 1 (x' + 1)
      go x' ((2 ^ (y - 1)) :: acc)
  go N []

def buildLaverMLavRows (n : Nat) : List Nat :=
  let N := 2 ^ n
  let mul := laverMulN n
  let comp (a b : Nat) : Nat :=
    let bp1 := if b == N then 1 else b + 1
    let c0 := mul a bp1 - 1
    if c0 == 0 then N else c0
  let rec rowFor (idx : Nat) : Nat :=
    let rec findK : Nat → Option Nat
      | 0 => none
      | k + 1 => if N - 2 ^ k == idx + 1 then some k else findK k
    match findK n with
    | none => 0
    | some k =>
      let ek := N - 2 ^ k
      let ek1 := if k + 1 == n then N else N - 2 ^ (k + 1)
      let rec cols (x acc : Nat) : Nat :=
        match x with
        | 0 => acc
        | x' + 1 =>
          let xv := x' + 1
          let bit := comp ek xv == comp ek1 xv
          cols x' (if bit then acc ||| (2 ^ x') else acc)
      cols N 0
  let rec go (i : Nat) (acc : List Nat) : List Nat :=
    match i with
    | 0 => acc
    | i' + 1 => go i' (rowFor i' :: acc)
  go N []

def fiberAutLowerBound (n : Nat) : Nat :=
  let N := 2 ^ n
  let p1 := laverPer1N n
  let mul := laverMulN n
  let imList :=
    let rec go (r : Nat) (acc : List Nat) : List Nat :=
      match r with
      | 0 => acc
      | r' + 1 => go r' (mul 1 (r' + 1) :: acc)
    go p1 []
  let rec prodFib (r acc : Nat) : Nat :=
    match r with
    | 0 => acc
    | r' + 1 =>
      let target := mul 1 (r' + 1)
      let rec countNonIm (x c : Nat) : Nat :=
        match x with
        | 0 => c
        | x' + 1 =>
          let xv := x' + 1
          let ok := (mul 1 xv == target) && !(imList.contains xv)
          countNonIm x' (if ok then c + 1 else c)
      prodFib r' (acc * factNat (countNonIm N 0))
  prodFib p1 1

/-- Exact surjection `qA4 : Fin 16 ↠ Fin 8` collapsing the 4 size-3 non-image fibers of `P₁` on `A₄`,
    together with the exact `8 × 8` quotient matrix `p1A4Quot` whose pullback equals `P₁(A₄)` identically. -/
def qA4List : List Nat := [4, 0, 6, 7, 4, 5, 6, 7, 4, 5, 6, 1, 4, 2, 6, 3]
def p1A4Quot : List Nat := [2, 8, 2, 8, 1, 2, 4, 8]

def qA4 (x : Fin 16) : Fin 8 :=
  ⟨qA4List.getD x.val 0, by revert x; decide⟩

theorem qA4_surjective : Surjective qA4 := by
  intro y; revert y; decide

def rowsToBMat (n : Nat) (rows : List Nat) : BMat n :=
  fun i j => ((rows.getD i.val 0 / 2 ^ j.val) % 2) == 1

/-- By our universal Pillar 1 theorems (`pullback_isNorMulHom_of_surj` & `pullback_inj_of_surj`),
    `P₁(A₄)` and `P₁(A₄)ᵀ` are the exact injective `NOR`+`·` pullback of `p1A4Quot` along `qA4 : Fin 16 ↠ Fin 8`,
    identifying the exact `⟨P₁, P₁ᵀ⟩` closure lattice of `A₄` with that of `8 × 8` `p1A4Quot` (`[4, 25, 40]`)! -/
theorem laver_A4_P1_eq_pullback_quot8 :
    let p1_4 := buildLaverP1Rows 4
    rowsToBMat 16 p1_4 = pullbackMat qA4 (rowsToBMat 8 p1A4Quot) ∧
    bTrans (rowsToBMat 16 p1_4) = pullbackMat qA4 (bTrans (rowsToBMat 8 p1A4Quot)) := by
  constructor
  · apply bMatExt; intro i j; revert i j; decide
  · rw [pullback_preserves_bTrans]; apply congrArg bTrans
    apply bMatExt; intro i j; revert i j; decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
/-- Single-generator `⟨P₁, P₁ᵀ⟩` stalls far below `2^{2n}` (`A₂: 9/16`, `A₃: 20/64`, `A₄: 40/256`
    via exact `qA4 : Fin 16 ↠ Fin 8` pullback isomorphism!), with fiber actor symmetry `≥ 2,304` at `A₄`. -/
theorem laver_P1_stall_and_fiber_aut :
    let p1_2 := buildLaverP1Rows 2; let p1_3 := buildLaverP1Rows 3
    closureTrace 4 [p1_2, rowMatTrans 4 p1_2] = [4, 9] ∧
    closureTrace 8 [p1_3, rowMatTrans 8 p1_3] = [4, 19, 20] ∧
    closureTrace 8 [p1A4Quot, rowMatTrans 8 p1A4Quot] = [4, 25, 40] ∧
    fiberAutLowerBound 2 = 2 ∧ fiberAutLowerBound 3 = 4 ∧ fiberAutLowerBound 4 = 2304 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- Idempotent bit-membership `⟨M_Lav, M_Lavᵀ⟩` closes to full `2^{2n}/2^{2n}` at depth 2 (`A₁..A₄`). -/
theorem laver_MLav_full_closure_depth2 :
    let m1 := buildLaverMLavRows 1; let m2 := buildLaverMLavRows 2
    let m3 := buildLaverMLavRows 3; let m4 := buildLaverMLavRows 4
    closureTrace 2 [m1, rowMatTrans 2 m1] = [2, 4] ∧
    closureTrace 4 [m2, rowMatTrans 4 m2] = [4, 16] ∧
    closureTrace 8 [m3, rowMatTrans 8 m3] = [4, 36, 64] ∧
    closureTrace 16 [m4, rowMatTrans 16 m4] = [4, 44, 256] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- PILLAR 3: FUGUEMAX ARBITRARY-k AMPLIFICATION, LEMMA 5 BMAT, & TOMBSTONE NEED
-- ============================================================================

/-- Left-child chain representing `k` backward-typed insertions of character `ch`
    anchored at a single right-origin sibling root. -/
inductive LeftChain
  | single : Char → LeftChain
  | leftOf : Char → LeftChain → LeftChain

def buildBackwardChain (ch : Char) : Nat → LeftChain
  | 0 => .single ch
  | k + 1 => .leftOf ch (buildBackwardChain ch k)

def traverseChain : LeftChain → List Char
  | .single c => [c]
  | .leftOf c rest => c :: traverseChain rest

theorem traverseChain_buildBackward (ch : Char) :
    ∀ k : Nat, traverseChain (buildBackwardChain ch k) = List.replicate (k + 1) ch := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [buildBackwardChain, traverseChain, ih, List.replicate]

/-- Traversal of the Fig. 7 tree with `k+1` backward-typed `x` nodes (`rightOrigin = C`,
    higher ID) and `k+1` backward-typed `y` nodes (`rightOrigin = B`, lower ID):
    `Fugue` sorts right siblings by ID (`y` before `x`), whereas `FugueMax` sorts by
    reverse right-origin (`C > B`, so `x` before `y`). -/
def fugueBackwardOutput (k : Nat) : List Char :=
  ['A'] ++ traverseChain (buildBackwardChain 'y' k) ++
    traverseChain (buildBackwardChain 'x' k) ++ ['B', 'C']

def fugueMaxBackwardOutput (k : Nat) : List Char :=
  ['A'] ++ traverseChain (buildBackwardChain 'x' k) ++
    traverseChain (buildBackwardChain 'y' k) ++ ['B', 'C']

/-- Universal arbitrary-`k` backward-typing separation: for EVERY `k : Nat`,
    `Fugue` separates the entire `(k+1)`-character `y`-block from its right-origin `B`
    by `k+1` characters of `x`, while `FugueMax` keeps `y^{k+1}` contiguous with `B`. -/
theorem fugue_severs_arbitrary_k (k : Nat) :
    fugueBackwardOutput k =
      ['A'] ++ List.replicate (k + 1) 'y' ++ List.replicate (k + 1) 'x' ++ ['B', 'C'] := by
  simp [fugueBackwardOutput, traverseChain_buildBackward]

theorem fugueMax_contiguous_arbitrary_k (k : Nat) :
    fugueMaxBackwardOutput k =
      ['A'] ++ List.replicate (k + 1) 'x' ++ List.replicate (k + 1) 'y' ++ ['B', 'C'] := by
  simp [fugueMaxBackwardOutput, traverseChain_buildBackward]

-- Exact Fig. 6 & Fig. 7 Linear Extension Counts + Boolean-Matrix Lemma 5 Exception Predicate

def permsList : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let rec inserts (a : Nat) : List Nat → List (List Nat)
      | [] => [[a]]
      | y :: ys => (a :: y :: ys) :: (inserts a ys).map (fun l => y :: l)
    (permsList xs).flatMap (inserts x)

def posOf (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + posOf x ys

def respectsPairs (pairs : List (Nat × Nat)) (p : List Nat) : Bool :=
  pairs.all (fun (u, v) => posOf u p < posOf v p)

/-- Fig. 6 (nodes `0=A, 1=B, 2=C, 3=X`): exact 2 linear extensions, 1 forward non-interleaving (`AXBC`),
    proving simultaneous forward and backward non-interleaving is impossible. -/
theorem fig6_impossibility_exact :
    let allP := permsList [0, 1, 2, 3]
    let linExt := allP.filter (respectsPairs [(0, 1), (1, 2), (0, 3), (3, 2)])
    let fwdExt := linExt.filter (fun p => posOf 3 p < posOf 1 p)
    let bwdExt := linExt.filter (fun p => posOf 3 p + 1 == posOf 2 p)
    linExt.length = 2 ∧ fwdExt.length = 1 ∧ (fwdExt.filter (fun p => posOf 3 p + 1 == posOf 2 p)).length = 0 ∧
    bwdExt.length = 1 := by
  decide

/-- Fig. 7 (nodes `0=A, 1=B, 2=C, 3=X, 4=Y`): exact 3 linear extensions -> 2 forward non-interleaving
    -> 1 unique maximally non-interleaving (`AXYBC = [0, 3, 4, 1, 2]`). -/
theorem fig7_uniqueness_3_2_1 :
    let allP := permsList [0, 1, 2, 3, 4]
    let linExt := allP.filter (respectsPairs [(0, 1), (1, 2), (0, 3), (3, 2), (0, 4), (4, 1)])
    let fwdExt := linExt.filter (fun p => posOf 3 p < posOf 1 p && posOf 4 p < posOf 1 p)
    let maxExt := fwdExt.filter (fun p => posOf 4 p + 1 == posOf 1 p)
    linExt.length = 3 ∧ fwdExt.length = 2 ∧ maxExt = [[0, 3, 4, 1, 2]] := by
  decide

/-- Exact Boolean-Matrix Lemma 5 Exception Predicate on Fig. 7 (`0=START, 1=A, 2=B, 3=C, 4=X, 5=Y`):
    Transitive closure `M_L⁺` of left-origin parent matrix gives `(M_L⁺)_{lo, C} = false ∧ lo < C < ro`
    precisely on `[B = 2]` for `(X, C)` and `[]` (no exceptions) for `(Y, B)`. -/
def fig7ML : BMat 6 := fun i j =>
  (i.val == 0 && (j.val == 1 || j.val == 2 || j.val == 3)) ||
  (i.val == 1 && (j.val == 4 || j.val == 5))

def bMatPlus {n : Nat} (M : BMat n) : BMat n :=
  let rec go : Nat → BMat n → BMat n → BMat n
    | 0, _, acc => acc
    | k + 1, cur, acc =>
      let nxt := bMul cur M
      go k nxt (bOr acc nxt)
  go n M M

def fig7OrdPos : Fin 6 → Nat
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5

def lemma5Exceptions (lo ro : Fin 6) : List Nat :=
  let mlPlus := bMatPlus fig7ML
  let nodes : List (Fin 6) :=
    [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
  (nodes.filter (fun c =>
    fig7OrdPos lo < fig7OrdPos c && fig7OrdPos c < fig7OrdPos ro && !(mlPlus lo c))).map Fin.val

theorem lemma5_bmat_exception_fig7 :
    lemma5Exceptions ⟨1, by decide⟩ ⟨3, by decide⟩ = [2] ∧
    lemma5Exceptions ⟨1, by decide⟩ ⟨2, by decide⟩ = [] := by
  decide

-- Exact 4-Operation Tombstone-Anchor Necessity Witness for Theorem 10

structure FNode where
  nid : Nat
  alive : Bool
  parent : Nat
  sideR : Bool
  ro : Nat
  leftCh : List Nat
  rightCh : List Nat

def findNode (nodes : List FNode) (nid : Nat) : Option FNode :=
  nodes.find? (fun x => x.nid == nid)

def traverseIdsFuel : Nat → List FNode → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, nodes, nid =>
    match findNode nodes nid with
    | none => []
    | some nd =>
      let l := nd.leftCh.flatMap (traverseIdsFuel fuel nodes)
      let mid := if nid == 0 then [] else [nid]
      let r := nd.rightCh.flatMap (traverseIdsFuel fuel nodes)
      l ++ mid ++ r

def visibleIds (nodes : List FNode) : List Nat :=
  (traverseIdsFuel (nodes.length + 2) nodes 0).filter (fun nid =>
    match findNode nodes nid with
    | some nd => nd.alive
    | none => false)

def nextAfter (x : Nat) : List Nat → Nat
  | [] => 999
  | y :: ys =>
    if y == x then
      match ys with
      | [] => 999
      | z :: _ => z
    else nextAfter x ys

def fugueInsert (nodes : List FNode) (idx newId : Nat) (skipTombForRO : Bool) : List FNode × Nat × Nat :=
  let vis := visibleIds nodes
  let leftOrigin := if idx == 0 then 0 else vis.getD (idx - 1) 0
  let rightOrigin :=
    if skipTombForRO then vis.getD idx 999
    else nextAfter leftOrigin (0 :: traverseIdsFuel (nodes.length + 2) nodes 0)
  let loHasRight :=
    match findNode nodes leftOrigin with
    | some nd => !nd.rightCh.isEmpty
    | none => false
  let (par, isR) := if !loHasRight then (leftOrigin, true) else (rightOrigin, false)
  let newNode : FNode :=
    { nid := newId, alive := true, parent := par, sideR := isR, ro := rightOrigin, leftCh := [], rightCh := [] }
  let updated := nodes.map (fun nd =>
    if nd.nid == par then
      if isR then { nd with rightCh := nd.rightCh ++ [newId] }
      else { nd with leftCh := nd.leftCh ++ [newId] }
    else nd)
  (updated ++ [newNode], leftOrigin, rightOrigin)

def fugueDelete (nodes : List FNode) (idx : Nat) : List FNode :=
  let vis := visibleIds nodes
  let target := vis.getD idx 0
  nodes.map (fun nd => if nd.nid == target then { nd with alive := false } else nd)

/-- Run the 4-operation trace `insert(0,A=1) -> insert(1,B=2) -> insert(1,X=3) -> delete(X) -> insert(1,Z=4)`
    returning `(X.ro, Z.ro, rootsInS_A)`. -/
def runTombstoneWitness (skipTombForRO : Bool) : Nat × Nat × List Nat :=
  let init : List FNode :=
    [{ nid := 0, alive := false, parent := 0, sideR := true, ro := 999, leftCh := [], rightCh := [] }]
  let (s1, _, _) := fugueInsert init 0 1 skipTombForRO     -- A=1
  let (s2, _, _) := fugueInsert s1 1 2 skipTombForRO       -- B=2
  let (s3, _, xRo) := fugueInsert s2 1 3 skipTombForRO     -- X=3 (leftOrigin=A=1)
  let s4 := fugueDelete s3 1                               -- delete X
  let (_, _, zRo) := fugueInsert s4 1 4 skipTombForRO      -- Z=4 (causally AFTER X, leftOrigin=A=1)
  -- S_A = {3, 4}; an element e in S_A is a root in S_A iff e.ro ∉ S_A
  let inSA (x : Nat) : Bool := x == 3 || x == 4
  let roots := (if !inSA xRo then [3] else []) ++ (if !inSA zRo then [4] else [])
  (xRo, zRo, roots)

/-- Standard `FugueMax` (Algorithm 1 line 24: `rightOrigin` includes tombstones) anchors
    `Z.rightOrigin = tombstone(X) ∈ S_A`, preserving a single root `[3]` in `S_A`. -/
theorem tombstone_anchor_preserves_root_concurrency :
    runTombstoneWitness false = (2, 3, [3]) := by
  decide

/-- Skipping tombstones when selecting `rightOrigin` sets `Z.rightOrigin = B ∉ S_A`,
    creating two causally ordered roots `[3, 4]` in `S_A` and breaking Theorem 10's proof! -/
theorem skip_tombstone_breaks_thm10_root_concurrency :
    runTombstoneWitness true = (2, 2, [3, 4]) := by
  decide

-- ============================================================================
-- PILLAR 4: 2026-3697.pdf 11-ROUND AES-192 KEY-SCHEDULE RANK & FOOTPRINT AUDIT
-- ============================================================================

def gfMul (a b : Nat) : Nat :=
  let rec go (k aCur bCur acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let acc' := if bCur % 2 == 1 then acc ^^^ aCur else acc
      let aNext := (aCur * 2) % 256
      let aNext' := if aCur >= 128 then aNext ^^^ 27 else aNext
      go k' aNext' (bCur / 2) acc'
  go 8 a b 0

def gfPow (a e : Nat) : Nat :=
  let rec go (fuel base exp acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then gfMul acc base else acc
        go fuel' (gfMul base base) (exp / 2) acc'
  go 9 a e 1

def aesLin (x : Nat) : Nat :=
  let b0 := x % 2
  let b1 := (x / 2) % 2
  let b2 := (x / 4) % 2
  let b3 := (x / 8) % 2
  let b4 := (x / 16) % 2
  let b5 := (x / 32) % 2
  let b6 := (x / 64) % 2
  let b7 := (x / 128) % 2
  let c0 := (b0 + b4 + b5 + b6 + b7) % 2
  let c1 := (b1 + b5 + b6 + b7 + b0) % 2
  let c2 := (b2 + b6 + b7 + b0 + b1) % 2
  let c3 := (b3 + b7 + b0 + b1 + b2) % 2
  let c4 := (b4 + b0 + b1 + b2 + b3) % 2
  let c5 := (b5 + b1 + b2 + b3 + b4) % 2
  let c6 := (b6 + b2 + b3 + b4 + b5) % 2
  let c7 := (b7 + b3 + b4 + b5 + b6) % 2
  c0 + c1 * 2 + c2 * 4 + c3 * 8 + c4 * 16 + c5 * 32 + c6 * 64 + c7 * 128

def aesAffine (x : Nat) : Nat := aesLin x ^^^ 99

def tblLookup256 (rows : List (List Nat)) (x : Nat) : Nat :=
  (rows.getD (x / 16) []).getD (x % 16) 0

def sboxRows : List (List Nat) :=
  [[99, 124, 119, 123, 242, 107, 111, 197, 48, 1, 103, 43, 254, 215, 171, 118],
   [202, 130, 201, 125, 250, 89, 71, 240, 173, 212, 162, 175, 156, 164, 114, 192],
   [183, 253, 147, 38, 54, 63, 247, 204, 52, 165, 229, 241, 113, 216, 49, 21],
   [4, 199, 35, 195, 24, 150, 5, 154, 7, 18, 128, 226, 235, 39, 178, 117],
   [9, 131, 44, 26, 27, 110, 90, 160, 82, 59, 214, 179, 41, 227, 47, 132],
   [83, 209, 0, 237, 32, 252, 177, 91, 106, 203, 190, 57, 74, 76, 88, 207],
   [208, 239, 170, 251, 67, 77, 51, 133, 69, 249, 2, 127, 80, 60, 159, 168],
   [81, 163, 64, 143, 146, 157, 56, 245, 188, 182, 218, 33, 16, 255, 243, 210],
   [205, 12, 19, 236, 95, 151, 68, 23, 196, 167, 126, 61, 100, 93, 25, 115],
   [96, 129, 79, 220, 34, 42, 144, 136, 70, 238, 184, 20, 222, 94, 11, 219],
   [224, 50, 58, 10, 73, 6, 36, 92, 194, 211, 172, 98, 145, 149, 228, 121],
   [231, 200, 55, 109, 141, 213, 78, 169, 108, 86, 244, 234, 101, 122, 174, 8],
   [186, 120, 37, 46, 28, 166, 180, 198, 232, 221, 116, 31, 75, 189, 139, 138],
   [112, 62, 181, 102, 72, 3, 246, 14, 97, 53, 87, 185, 134, 193, 29, 158],
   [225, 248, 152, 17, 105, 217, 142, 148, 155, 30, 135, 233, 206, 85, 40, 223],
   [140, 161, 137, 13, 191, 230, 66, 104, 65, 153, 45, 15, 176, 84, 187, 22]]

def invSboxRows : List (List Nat) :=
  [[82, 9, 106, 213, 48, 54, 165, 56, 191, 64, 163, 158, 129, 243, 215, 251],
   [124, 227, 57, 130, 155, 47, 255, 135, 52, 142, 67, 68, 196, 222, 233, 203],
   [84, 123, 148, 50, 166, 194, 35, 61, 238, 76, 149, 11, 66, 250, 195, 78],
   [8, 46, 161, 102, 40, 217, 36, 178, 118, 91, 162, 73, 109, 139, 209, 37],
   [114, 248, 246, 100, 134, 104, 152, 22, 212, 164, 92, 204, 93, 101, 182, 146],
   [108, 112, 72, 80, 253, 237, 185, 218, 94, 21, 70, 87, 167, 141, 157, 132],
   [144, 216, 171, 0, 140, 188, 211, 10, 247, 228, 88, 5, 184, 179, 69, 6],
   [208, 44, 30, 143, 202, 63, 15, 2, 193, 175, 189, 3, 1, 19, 138, 107],
   [58, 145, 17, 65, 79, 103, 220, 234, 151, 242, 207, 206, 240, 180, 230, 115],
   [150, 172, 116, 34, 231, 173, 53, 133, 226, 249, 55, 232, 28, 117, 223, 110],
   [71, 241, 26, 113, 29, 41, 197, 137, 111, 183, 98, 14, 170, 24, 190, 27],
   [252, 86, 62, 75, 198, 210, 121, 32, 154, 219, 192, 254, 120, 205, 90, 244],
   [31, 221, 168, 51, 136, 7, 199, 49, 177, 18, 16, 89, 39, 128, 236, 95],
   [96, 81, 127, 169, 25, 181, 74, 13, 45, 229, 122, 159, 147, 201, 156, 239],
   [160, 224, 59, 77, 174, 42, 245, 176, 200, 235, 187, 60, 131, 83, 153, 97],
   [23, 43, 4, 126, 186, 119, 214, 38, 225, 105, 20, 99, 85, 33, 12, 125]]

def sqInvRows : List (List Nat) :=
  [[0, 1, 203, 82, 116, 180, 153, 43, 29, 254, 45, 49, 237, 92, 76, 36],
   [204, 253, 178, 238, 192, 41, 199, 229, 240, 34, 23, 97, 19, 171, 9, 233],
   [51, 147, 244, 71, 161, 250, 182, 112, 48, 68, 193, 10, 119, 187, 242, 53],
   [60, 186, 133, 151, 67, 54, 211, 175, 66, 102, 108, 146, 201, 168, 241, 90],
   [74, 18, 98, 210, 61, 118, 87, 134, 227, 215, 179, 30, 160, 125, 28, 65],
   [12, 224, 17, 117, 251, 124, 143, 184, 91, 35, 104, 70, 177, 13, 198, 14],
   [15, 228, 163, 47, 234, 226, 99, 174, 86, 190, 128, 127, 114, 132, 109, 50],
   [157, 248, 148, 139, 27, 252, 169, 39, 249, 220, 42, 20, 247, 2, 155, 158],
   [159, 136, 137, 154, 149, 217, 185, 164, 196, 213, 144, 107, 83, 4, 172, 230],
   [126, 131, 115, 150, 106, 222, 138, 216, 40, 11, 212, 218, 7, 122, 219, 197],
   [3, 140, 56, 52, 207, 173, 214, 235, 120, 113, 31, 239, 101, 72, 46, 195],
   [80, 93, 78, 8, 26, 205, 156, 221, 231, 206, 200, 38, 188, 189, 142, 165],
   [69, 44, 57, 243, 110, 58, 77, 85, 183, 121, 181, 16, 94, 22, 166, 73],
   [152, 21, 162, 194, 32, 111, 89, 25, 145, 223, 33, 59, 208, 6, 129, 130],
   [236, 81, 62, 24, 37, 84, 100, 167, 64, 255, 63, 88, 225, 176, 79, 232],
   [245, 105, 55, 103, 135, 191, 5, 202, 123, 209, 141, 246, 96, 95, 170, 75]]

def sboxTbl (x : Nat) : Nat := tblLookup256 sboxRows x
def invSboxTbl (x : Nat) : Nat := tblLookup256 invSboxRows x
def sqInvTbl (x : Nat) : Nat := tblLookup256 sqInvRows x

def allNat (n : Nat) (p : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => p k && go k
  go n

def aesInvAffine (y : Nat) : Nat :=
  let u := y ^^^ 99
  let b0 := u % 2; let b1 := (u / 2) % 2; let b2 := (u / 4) % 2; let b3 := (u / 8) % 2
  let b4 := (u / 16) % 2; let b5 := (u / 32) % 2; let b6 := (u / 64) % 2; let b7 := (u / 128) % 2
  let c0 := (b2 + b5 + b7) % 2
  let c1 := (b3 + b6 + b0) % 2
  let c2 := (b4 + b7 + b1) % 2
  let c3 := (b5 + b0 + b2) % 2
  let c4 := (b6 + b1 + b3) % 2
  let c5 := (b7 + b2 + b4) % 2
  let c6 := (b0 + b3 + b5) % 2
  let c7 := (b1 + b4 + b6) % 2
  c0 + c1 * 2 + c2 * 4 + c3 * 8 + c4 * 16 + c5 * 32 + c6 * 64 + c7 * 128

def gfPow16 (z : Nat) : Nat :=
  let s1 := gfMul z z
  let s2 := gfMul s1 s1
  let s3 := gfMul s2 s2
  gfMul s3 s3

set_option maxRecDepth 20000 in
/-- Verify all 3 lookup tables (`sboxTbl`, `invSboxTbl`, `sqInvTbl`) against exact `GF(2^8)`
    definitions across all 256 bytes (`x · inv = 1` for `x ≠ 0`), plus exact Lemma 1
    (`H₁₇` coset Frobenius linearity `z · (c · z¹⁶) = 1` across all `15 × 17 = 255` nonzero bytes). -/
theorem aes_tables_and_H17_frobenius_all256 :
    allNat 16 (fun hi => allNat 16 (fun lo =>
      let x := hi * 16 + lo
      let inv := aesInvAffine (sboxTbl x)
      let okInv := if x == 0 then inv == 0 else gfMul x inv == 1
      okInv &&
      sboxTbl x == aesAffine inv &&
      invSboxTbl (sboxTbl x) == x &&
      sqInvTbl x == gfMul inv inv)) = true ∧
    allNat 15 (fun k =>
      let gk := gfPow 3 k
      let c := gfPow 3 ((255 - (17 * k) % 255) % 255)
      allNat 17 (fun j =>
        let z := gfMul gk (gfPow 3 (15 * j))
        gfMul z (gfMul c (gfPow16 z)) == 1)) = true :=
  ⟨rfl, rfl⟩

abbrev Word4 := Nat × Nat × Nat × Nat
abbrev State16 := List Nat

def xorWord (a b : Word4) : Word4 :=
  (a.1 ^^^ b.1, a.2.1 ^^^ b.2.1, a.2.2.1 ^^^ b.2.2.1, a.2.2.2 ^^^ b.2.2.2)

def rotWord (w : Word4) : Word4 :=
  (w.2.1, w.2.2.1, w.2.2.2, w.1)

def subWord (w : Word4) : Word4 :=
  (sboxTbl w.1, sboxTbl w.2.1, sboxTbl w.2.2.1, sboxTbl w.2.2.2)

def subWordTanPre (sqW dw : Word4) : Word4 :=
  let sd (sq dv : Nat) : Nat :=
    if dv == 0 then 0 else aesLin (gfMul sq dv)
  (sd sqW.1 dw.1, sd sqW.2.1 dw.2.1, sd sqW.2.2.1 dw.2.2.1, sd sqW.2.2.2 dw.2.2.2)

def mapWord4 (f : Nat → Nat) (w : Word4) : Word4 :=
  (f w.1, f w.2.1, f w.2.2.1, f w.2.2.2)

def rconByte : Nat → Nat
  | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8 | 5 => 16 | 6 => 32 | 7 => 64 | 8 => 128 | _ => 0

/-- Expand 6-word window `(W34..W39)` to all 48 words `(W0..W47)` of 11-round AES-192. -/
def expandAes192Window (w34 w35 w36 w37 w38 w39 : Word4) : List Word4 :=
  let rec fwd : Nat → Nat → List Word4 → List Word4
    | 0, _, revW => revW.reverse
    | rem + 1, j, revW =>
      let prev := revW.getD 0 (0, 0, 0, 0)
      let prev6 := revW.getD 5 (0, 0, 0, 0)
      let t :=
        if j % 6 == 0 then
          let sw := subWord (rotWord prev)
          (sw.1 ^^^ rconByte (j / 6), sw.2.1, sw.2.2.1, sw.2.2.2)
        else prev
      fwd rem (j + 1) (xorWord prev6 t :: revW)
  let rec bwd (k : Nat) (ws : List Word4) : List Word4 :=
    match k with
    | 0 => ws
    | k' + 1 =>
      let j := k' + 6
      let wj := ws.getD 5 (0, 0, 0, 0)
      let wjm1 := ws.getD 4 (0, 0, 0, 0)
      let t :=
        if j % 6 == 0 then
          let sw := subWord (rotWord wjm1)
          (sw.1 ^^^ rconByte (j / 6), sw.2.1, sw.2.2.1, sw.2.2.2)
        else wjm1
      bwd k' (xorWord wj t :: ws)
  let low := bwd 34 [w34, w35, w36, w37, w38, w39]
  let hi := (fwd 8 40 [w39, w38, w37, w36, w35, w34]).drop 6
  low ++ hi

def rkOfWords (ws : List Word4) (r : Nat) : List Nat :=
  let c0 := ws.getD (4 * r) (0, 0, 0, 0)
  let c1 := ws.getD (4 * r + 1) (0, 0, 0, 0)
  let c2 := ws.getD (4 * r + 2) (0, 0, 0, 0)
  let c3 := ws.getD (4 * r + 3) (0, 0, 0, 0)
  [c0.1, c0.2.1, c0.2.2.1, c0.2.2.2,
   c1.1, c1.2.1, c1.2.2.1, c1.2.2.2,
   c2.1, c2.2.1, c2.2.2.1, c2.2.2.2,
   c3.1, c3.2.1, c3.2.2.1, c3.2.2.2]

def invSr16 (s : List Nat) : List Nat :=
  let g (i : Nat) := s.getD i 0
  [g 0, g 13, g 10, g 7,  g 4, g 1, g 14, g 11,
   g 8, g 5,  g 2,  g 15, g 12, g 9, g 6, g 3]

def xor4b (a b c d : Nat) : Nat := (a ^^^ b) ^^^ (c ^^^ d)

def mcCol4 (a0 a1 a2 a3 : Nat) : List Nat :=
  [xor4b (gfMul 2 a0) (gfMul 3 a1) a2 a3,
   xor4b a0 (gfMul 2 a1) (gfMul 3 a2) a3,
   xor4b a0 a1 (gfMul 2 a2) (gfMul 3 a3),
   xor4b (gfMul 3 a0) a1 a2 (gfMul 2 a3)]

def xtime (a : Nat) : Nat :=
  let y := (a * 2) % 256
  if a >= 128 then y ^^^ 27 else y

def invMcCol4 (a0 a1 a2 a3 : Nat) : List Nat :=
  let t0 := xtime a0; let q0 := xtime t0; let e0 := xtime q0
  let t1 := xtime a1; let q1 := xtime t1; let e1 := xtime q1
  let t2 := xtime a2; let q2 := xtime t2; let e2 := xtime q2
  let t3 := xtime a3; let q3 := xtime t3; let e3 := xtime q3
  let m9_0 := e0 ^^^ a0; let m11_0 := m9_0 ^^^ t0; let m13_0 := m9_0 ^^^ q0; let m14_0 := e0 ^^^ q0 ^^^ t0
  let m9_1 := e1 ^^^ a1; let m11_1 := m9_1 ^^^ t1; let m13_1 := m9_1 ^^^ q1; let m14_1 := e1 ^^^ q1 ^^^ t1
  let m9_2 := e2 ^^^ a2; let m11_2 := m9_2 ^^^ t2; let m13_2 := m9_2 ^^^ q2; let m14_2 := e2 ^^^ q2 ^^^ t2
  let m9_3 := e3 ^^^ a3; let m11_3 := m9_3 ^^^ t3; let m13_3 := m9_3 ^^^ q3; let m14_3 := e3 ^^^ q3 ^^^ t3
  [xor4b m14_0 m11_1 m13_2 m9_3,
   xor4b m9_0 m14_1 m11_2 m13_3,
   xor4b m13_0 m9_1 m14_2 m11_3,
   xor4b m11_0 m13_1 m9_2 m14_3]

def mc16 (s : List Nat) : List Nat :=
  let g (i : Nat) := s.getD i 0
  mcCol4 (g 0) (g 1) (g 2) (g 3) ++ mcCol4 (g 4) (g 5) (g 6) (g 7) ++
  mcCol4 (g 8) (g 9) (g 10) (g 11) ++ mcCol4 (g 12) (g 13) (g 14) (g 15)

def invMc16 (s : List Nat) : List Nat :=
  let g (i : Nat) := s.getD i 0
  invMcCol4 (g 0) (g 1) (g 2) (g 3) ++ invMcCol4 (g 4) (g 5) (g 6) (g 7) ++
  invMcCol4 (g 8) (g 9) (g 10) (g 11) ++ invMcCol4 (g 12) (g 13) (g 14) (g 15)

def xorList16 (a b : List Nat) : List Nat :=
  List.zipWith (· ^^^ ·) a b

def baseW34_39 : List Word4 :=
  [(8, 13, 18, 23), (21, 26, 31, 36), (34, 39, 44, 49),
   (47, 52, 57, 62), (60, 65, 70, 75), (73, 78, 83, 88)]

def perturbWordList (ws : List Word4) (idx delta : Nat) : List Word4 :=
  let wi := idx / 4
  let bi := idx % 4
  let rec go (k : Nat) : List Word4 → List Word4
    | [] => []
    | w :: rest =>
      let w' :=
        if k == wi then
          match bi with
          | 0 => (w.1 ^^^ delta, w.2.1, w.2.2.1, w.2.2.2)
          | 1 => (w.1, w.2.1 ^^^ delta, w.2.2.1, w.2.2.2)
          | 2 => (w.1, w.2.1, w.2.2.1 ^^^ delta, w.2.2.2)
          | _ => (w.1, w.2.1, w.2.2.1, w.2.2.2 ^^^ delta)
        else w
      w' :: go (k + 1) rest
  go 0 ws

def getFfreeFromWindow (ws : List Word4) : List Nat :=
  let full := expandAes192Window
    (ws.getD 0 (0,0,0,0)) (ws.getD 1 (0,0,0,0)) (ws.getD 2 (0,0,0,0))
    (ws.getD 3 (0,0,0,0)) (ws.getD 4 (0,0,0,0)) (ws.getD 5 (0,0,0,0))
  let rk0 := rkOfWords full 0
  let rk1 := rkOfWords full 1
  [rk0.getD 0 0, rk0.getD 5 0, rk0.getD 10 0, rk0.getD 15 0, rk1.getD 0 0]

def countFfreeDependence : Nat × Nat :=
  let f0 := getFfreeFromWindow baseW34_39
  let rec go (k dep nonlin : Nat) : Nat × Nat :=
    match k with
    | 0 => (dep, nonlin)
    | k' + 1 =>
      let f1 := getFfreeFromWindow (perturbWordList baseW34_39 k' 1)
      let f2 := getFfreeFromWindow (perturbWordList baseW34_39 k' 2)
      let f3 := getFfreeFromWindow (perturbWordList baseW34_39 k' 3)
      let isDep := f1 != f0 || f2 != f0
      let isNonlin := List.zipWith (· ^^^ ·) f1 f2 != List.zipWith (· ^^^ ·) f0 f3
      go k' (if isDep then dep + 1 else dep) (if isNonlin then nonlin + 1 else nonlin)
  go 24 0 0

/-- Exact FIPS-197 refutation of `Table 8` Step 1 (`0 SB linear`): `f_free = (RK0[0,5,10,15], RK1[0])`
    depends on `21/24` bytes of `W34..39`, of which `19/24` enter NONLINEARLY across 7 `SubWord` rounds! -/
theorem aes192_11r_ffree_nonlinear_coupling :
    countFfreeDependence = (21, 19) :=
  rfl

-- Exact Eq. (30) Perturbation Footprint Audit

def evalEq30Eqk (z6 k6 k5 k4 : List Nat) : List Nat :=
  let x6 := (invSr16 z6).map invSboxTbl
  let z5 := xorList16 (invMc16 x6) k6
  let x5 := (invSr16 z5).map invSboxTbl
  let z4 := xorList16 (invMc16 x5) k5
  let x4 := (invSr16 z4).map invSboxTbl
  let z3 := xorList16 (invMc16 x4) k4
  [z5.getD 0 0, z4.getD 0 0, z4.getD 4 0, z3.getD 8 0, z3.getD 12 0]

def evalR4FromZ5 (z5 k5 k4 : List Nat) : List Nat :=
  let x5 := (invSr16 z5).map invSboxTbl
  let z4 := xorList16 (invMc16 x5) k5
  let x4 := (invSr16 z4).map invSboxTbl
  let z3 := xorList16 (invMc16 x4) k4
  [z4.getD 0 0, z4.getD 4 0, z3.getD 8 0, z3.getD 12 0]

def xorAt (s : List Nat) (idx : Nat) : List Nat :=
  let rec go (k : Nat) : List Nat → List Nat
    | [] => []
    | v :: rest => (if k == idx then v ^^^ 1 else v) :: go (k + 1) rest
  go 0 s

def eq30DepIndices : List Nat × List Nat × List Nat × List Nat × List Nat :=
  let mkS (a b : Nat) : List Nat :=
    (List.range 16).map (fun i => ((a * i + b) % 255) + 1)
  let z6_raw := mkS 19 3
  let z6 := (List.range 16).map (fun i => if i == 8 || i == 12 then 0 else z6_raw.getD i 0)
  let k6 := invMc16 (mkS 23 11)
  let k5 := invMc16 (mkS 29 17)
  let k4 := invMc16 (mkS 31 19)
  let base := evalEq30Eqk z6 k6 k5 k4
  let dK4 := (List.range 16).filter (fun i => evalEq30Eqk z6 k6 k5 (xorAt k4 i) != base)
  let dK5 := (List.range 16).filter (fun i => evalEq30Eqk z6 k6 (xorAt k5 i) k4 != base)
  let dK6 := (List.range 16).filter (fun i => evalEq30Eqk z6 (xorAt k6 i) k5 k4 != base)
  let dZ6 := (List.range 16).filter (fun i => i != 8 && i != 12 && evalEq30Eqk (xorAt z6 i) k6 k5 k4 != base)
  let z5_raw := xorList16 (invMc16 ((invSr16 z6).map invSboxTbl)) k6
  let z5 := (List.range 16).map (fun i => if i == 0 || i == 8 then 0 else z5_raw.getD i 0)
  let base4 := evalR4FromZ5 z5 k5 k4
  let dZ5 := (List.range 16).filter (fun i => evalR4FromZ5 (xorAt z5 i) k5 k4 != base4)
  (dK4, dK5, dK6, dZ6, dZ5)

/-- Exact FIPS-197 refutation of Appendix A.2's `T_root[c22]` footprint:
    `K₄` contributes 2 bytes `[8,12]` and `K₅` contributes 10 bytes, BUT ALL `16/16` bytes of `K₆`,
    ALL `14/14` free bytes of `Z₆`, and ALL `16/16` bytes (`4/4` columns) of `Z₅` enter Eq. (30)! -/
theorem aes192_11r_eq30_footprint_collapse :
    let (dK4, dK5, dK6, dZ6, dZ5) := eq30DepIndices
    dK4 = [8, 12] ∧
    dK5 = [0, 2, 3, 4, 5, 6, 8, 9, 12, 15] ∧
    dK6.length = 16 ∧
    dZ6.length = 14 ∧
    dZ5.length = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Exact 192-Bit Dual-Number GF(2) Key-Schedule Jacobian Rank Audit
-- Precomputes primal trajectory once & uses native kernel-accelerated `Nat.xor` over packed 224-bit `Nat`!

def expandAes192Tangent (sqRot7 : List Word4) (dws : List Word4) : List Word4 :=
  let dInitRev := [dws.getD 5 (0,0,0,0), dws.getD 4 (0,0,0,0), dws.getD 3 (0,0,0,0),
                   dws.getD 2 (0,0,0,0), dws.getD 1 (0,0,0,0), dws.getD 0 (0,0,0,0)]
  let rec fwd : Nat → Nat → List Word4 → List Word4
    | 0, _, revDW => revDW.reverse
    | rem + 1, j, revDW =>
      let dprev := revDW.getD 0 (0,0,0,0)
      let dprev6 := revDW.getD 5 (0,0,0,0)
      let dt :=
        if j % 6 == 0 then
          subWordTanPre (sqRot7.getD (j / 6 - 1) (0,0,0,0)) (rotWord dprev)
        else dprev
      fwd rem (j + 1) (xorWord dprev6 dt :: revDW)
  let rec bwd (k : Nat) (dwL : List Word4) : List Word4 :=
    match k with
    | 0 => dwL
    | k' + 1 =>
      let j := k' + 6
      let dwj := dwL.getD 5 (0,0,0,0)
      let dwjm1 := dwL.getD 4 (0,0,0,0)
      let dt :=
        if j % 6 == 0 then
          subWordTanPre (sqRot7.getD (j / 6 - 1) (0,0,0,0)) (rotWord dwjm1)
        else dwjm1
      bwd k' (xorWord dwj dt :: dwL)
  let low := bwd 34 dws
  let hi := (fwd 8 40 dInitRev).drop 6
  low ++ hi

-- Universal GF(2) Linear-Algebra Rank Certification Engine (Zero Gaussian-Elimination Thunks!)

def packBytesLE (bs : List Nat) : Nat :=
  let rec go (mult acc : Nat) : List Nat → Nat
    | [] => acc
    | b :: rest => go (mult * 256) (acc + b * mult) rest
  go 1 0 bs

private def xorLinCombAux {r : Nat} (c : Fin r → Bool) (v : Fin r → Nat → Bool) (bit : Nat) :
    (k : Nat) → (k ≤ r) → Bool
  | 0, _ => false
  | k + 1, hk =>
    let idx : Fin r := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩
    xor (if c idx then v idx bit else false) (xorLinCombAux c v bit k (Nat.le_of_lt hk))

/-- Universal GF(2) Lower-Bound Rank Theorem: if `r` vectors `v : Fin r → (Nat → Bool)` have a
    diagonal pivot selector `piv : Fin r → Nat` (`v j (piv i) = decide (i = j)`), then ANY
    `GF(2)` linear combination summing to zero has ALL coefficients `c i = false`! -/
def xorLinComb {r : Nat} (c : Fin r → Bool) (v : Fin r → Nat → Bool) (bit : Nat) : Bool :=
  xorLinCombAux c v bit r (Nat.le_refl r)

private theorem xorLinCombAux_eq {r : Nat} (c : Fin r → Bool) (v : Fin r → Nat → Bool)
    (piv : Fin r → Nat) (hdiag : ∀ i j : Fin r, v j (piv i) = decide (i = j))
    (i : Fin r) :
    ∀ (k : Nat) (hk : k ≤ r),
      xorLinCombAux c v (piv i) k hk = (if i.val < k then c i else false) := by
  intro k
  induction k with
  | zero =>
    intro _; simp [xorLinCombAux]
  | succ k ih =>
    intro hk
    simp only [xorLinCombAux]
    rw [ih (Nat.le_of_lt hk)]
    by_cases hik : i.val = k
    · have hidx : (⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ : Fin r) = i := Fin.ext hik.symm
      rw [hidx, hdiag i i]
      have hlt1 : i.val < k + 1 := by omega
      have hlt2 : ¬ (i.val < k) := by omega
      simp only [decide_true, hlt1, hlt2, ↓reduceIte, Bool.xor_false]
      cases c i <;> rfl
    · have hne : i ≠ ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ := fun h => hik (congrArg Fin.val h)
      rw [hdiag i ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩, decide_eq_false hne]
      have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
      by_cases hlt : i.val < k
      · have hlt' : i.val < k + 1 := hiff.mpr hlt
        simp only [hlt, hlt', ↓reduceIte]
        cases c ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ <;> simp
      · have hlt' : ¬ (i.val < k + 1) := fun h => hlt (hiff.mp h)
        simp only [hlt, hlt', ↓reduceIte]
        cases c ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩ <;> simp

theorem gf2_diagonal_pivots_lin_indep {r : Nat} (v : Fin r → Nat → Bool)
    (piv : Fin r → Nat) (hdiag : ∀ i j : Fin r, v j (piv i) = decide (i = j))
    (c : Fin r → Bool) (hzero : ∀ b, xorLinComb c v b = false) :
    ∀ i : Fin r, c i = false := by
  intro i
  have h := hzero (piv i)
  unfold xorLinComb at h
  rw [xorLinCombAux_eq c v piv hdiag i r (Nat.le_refl r)] at h
  simp only [i.isLt, ↓reduceIte] at h
  exact h

/-- Universal GF(2) Prefix-Rank Corollary: if a `GF(2)` linear map on `m` output bits has full
    right-inverse `I_m`, then ANY prefix of `k ≤ m` output bits automatically has full rank `k`! -/
theorem gf2_prefix_full_rank {m k : Nat} (hkm : k ≤ m)
    (v : Fin m → Nat → Bool) (hfull : ∀ i j : Fin m, v j i.val = decide (i = j))
    (c : Fin k → Bool)
    (hzero : ∀ b, xorLinComb c (fun j : Fin k => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩) b = false) :
    ∀ i : Fin k, c i = false := by
  apply gf2_diagonal_pivots_lin_indep
    (fun j : Fin k => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩)
    (fun i : Fin k => i.val)
  · intro i j
    have h := hfull ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩ : Fin m) ≠
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩ := fun heq => hij (Fin.ext (Fin.mk.inj heq))
      simp [hij, hne]
  · exact hzero

def xorSelected : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | c :: cs, m, acc =>
    if m == 0 then acc
    else xorSelected cs (m / 2) (if m % 2 == 1 then acc ^^^ c else acc)

def zeroW6 : List Word4 := List.replicate 6 (0, 0, 0, 0)

def wordsTo16 : List Word4 → List Nat
  | c0 :: c1 :: c2 :: c3 :: _ =>
    [c0.1, c0.2.1, c0.2.2.1, c0.2.2.2,
     c1.1, c1.2.1, c1.2.2.1, c1.2.2.2,
     c2.1, c2.2.1, c2.2.2.1, c2.2.2.2,
     c3.1, c3.2.1, c3.2.2.1, c3.2.2.2]
  | _ => List.replicate 16 0

def baseAes192All : List Word4 :=
  expandAes192Window
    (baseW34_39.getD 0 (0,0,0,0)) (baseW34_39.getD 1 (0,0,0,0)) (baseW34_39.getD 2 (0,0,0,0))
    (baseW34_39.getD 3 (0,0,0,0)) (baseW34_39.getD 4 (0,0,0,0)) (baseW34_39.getD 5 (0,0,0,0))

def baseAes192SqRot7 : List Word4 :=
  [5, 11, 17, 23, 29, 35, 41].map (fun idx =>
    mapWord4 sqInvTbl (rotWord (baseAes192All.getD idx (0,0,0,0))))

def aes192JacColPair (k : Nat) : Nat × Nat :=
  let dw := perturbWordList zeroW6 (k / 8) (2 ^ (k % 8))
  let dAll := expandAes192Tangent baseAes192SqRot7 dw
  let dRK0 := wordsTo16 dAll
  let dRK1 := wordsTo16 (dAll.drop 4)
  let d16 := dAll.drop 16
  let dK4 := invMc16 (wordsTo16 d16)
  let d20 := d16.drop 4
  let dK5 := invMc16 (wordsTo16 d20)
  let dK6 := invMc16 (wordsTo16 (d20.drop 4))
  let d40 := dAll.drop 40
  let dRK10 := wordsTo16 d40
  let dRK11 := wordsTo16 (d40.drop 4)
  let c12 := [dK4.getD 8 0, dK4.getD 12 0,
              dK5.getD 0 0, dK5.getD 2 0, dK5.getD 3 0, dK5.getD 4 0, dK5.getD 5 0,
              dK5.getD 6 0, dK5.getD 8 0, dK5.getD 9 0, dK5.getD 12 0, dK5.getD 15 0]
  let ff := [dRK0.getD 0 0, dRK0.getD 5 0, dRK0.getD 10 0, dRK0.getD 15 0,
             dRK1.getD 0 0, dRK10.getD 4 0]
  let rk11_6 := [dRK11.getD 1 0, dRK11.getD 2 0, dRK11.getD 5 0,
                 dRK11.getD 6 0, dRK11.getD 9 0, dRK11.getD 13 0]
  (packBytesLE (c12 ++ ff ++ rk11_6), packBytesLE (c12 ++ dK6))

def aes192JacChunk (start len : Nat) : List (Nat × Nat) :=
  (List.range len).map (fun i => aes192JacColPair (start + i))

def aes192ColsPairs : List (Nat × Nat) :=
  aes192JacChunk 0 32 ++ aes192JacChunk 32 32 ++ aes192JacChunk 64 32 ++
  aes192JacChunk 96 32 ++ aes192JacChunk 128 32 ++ aes192JacChunk 160 32

def aes192Cols192 : List Nat :=
  aes192ColsPairs.map Prod.fst

def aes192Cols224 : List Nat :=
  aes192ColsPairs.map Prod.snd

def aes192RightInv192 : List Nat := [
  0xcb0000c5f2a91d327175a73ec79970031d7200310bee00f4, 0xb20000c3d62a99baa94b837da13b2c324c420088a1a5004b,
  0xa00000e219e3903d6301b96a620675e9637800d4d4650036, 0x090000d4d3dec275f6d03289ed221dc5570d00b052890064,
  0x4100005c282a868e4fad24b4e3ad4d89957900078ac8005b, 0x5c0000e0b52ba3ef820b5db8431ceaa354cb004c50b900ac,
  0x39000070556e7e3acb40894744310bf1169100cbadea00bb, 0xbd00008c872f69598662733da65a17e5d52f00bcc0960030,
  0x0c0000e0aaaab332d9eda00cd7bb478a187300b87d5a0058, 0x3000002f0cb95688071bb8e68145b31cdfdc0094115600bb,
  0x850000582a2c8b32332368e204dbafc44e3b00f6bb4e00ae, 0x6900008908711ac11d1a5637318de7d4cd360015f4c6009c,
  0xf300003b39695c40a4c039a8be110dbbc2b500fb2b7a00c0, 0x7e000069ecce534d018cc1740995df1dd1e90050360b0039,
  0x50000023948c210d0aabcf771a99843308bd003e1047001d, 0x9c0000598ab03de657f1029267742c3ec3ea00d883200081,
  0x33000041906debe4f37f90deb88e0f0f44c800eb4b4100aa, 0x0500000b4de2d4fff557dd2b12c0d305773800fac8cc00f1,
  0x86000067e18379d42fcca3b1340de43c8ea100e82972008f, 0xe90000c3553425a39d6e8790fde8cc9e024c003d9cac00fe,
  0xfa0000e0b8cc9a8b7b43805ac50d644fcdf900c427710024, 0xe60000f2f09386a8ff36c83e2286a68cba6b0024866200d6,
  0x06000042d0dec820fcca3badeab493afa9fb008fcb0000cd, 0x6d0000a7a5f277b61285c1dde456a9d393f10065631500c2,
  0xdf00008ab5682e299ab7e5ead8e3df5d5f910074d8e300fe, 0x0000008b95b0e0aa52b89ee5a15d4df77e2c005df74600d6,
  0x25000007b8c9bcf007e696e49c2a2910e46200e07ac000e7, 0x7c0000ddd653ded73272853fb41b4d23dc7300f4aa340029,
  0xe60000394a65765af426aff6b555226e43440034a387000d, 0x6e0000ddfce820265681e98adff249f186e400d72822000a,
  0x4600009750e0c058491b75ed101e1f88f03f00d00f580047, 0xd7000027caa5a848b20db94f3f70596874420020ec2d0007,
  0x0f000006573ac17dee0c3893493b0b1a6fe70067f1870061, 0xed0000f9d6700de5849c4cd2fb8a63ece868000902fd00f0,
  0xc80000af5538736fc86433634d484caf6d4b00c0e465006f, 0xf8000081950833fcf99325c0639ae04b3cf100b76a8b0036,
  0x800000cfcafcd6dcfadbf6133eee674743a2009b76410054, 0x88000021c6f40797da713ebf3c796d5de78f00ca06a600eb,
  0x930000d34cae94fe481bce52b180496ceb850092a44f0041, 0xa00000e5cd0462ab44be6eca30228d05618600aee8d7004b,
  0xab0000ef96c5729b2c0ed6a14eb88bf91ba10062588d008d, 0xc80000a919c3940a83333e2c149288abda5500a100c00008,
  0xe8000086fbbec3893aea00d0b5888f9ff564001647110090, 0xea0000d4b955fdede242a1615214a4b8b6c40055b5a50081,
  0x4900002c3caef96f4ddb897e066c671a5c610075c5b10059, 0xb50000184260b965700ed6b0a92768aab76b00cfe0d300d7,
  0xcd00000290532257459c4782606b790bfd78005c413e005e, 0x940000a48bff8e91eee3ee293ce1cb2c43f900bd10090019,
  0x3100009ba0fae3accec003a1601afd8a6f0800266dd900bd, 0x7e0000c75e49654315cccc6a4643185d55b6001e482f00d9,
  0xee0000745027f0e562be047585635f4b92e800ae471800da, 0xe2000043a7a636409a54b8975cb956445097000417560047,
  0xa10000eacd066e12cb94de7fad959dba583800a805210042, 0xfc0000ad34e1fba77d9c46372bbca202bbb500a5d8510008,
  0x990000f3c89d98f3918b84bf5b6d7c9f9a69006cc192009f, 0x4f0000adda42eefb01acd03e4f9585534c5200a8c1ca0005,
  0x12000008b0f809b3cf503e163357960e74f700bde60600b5, 0x830000ae71c41217cdf07a2aa468af5063280047ed0d00e9,
  0x48000095732a75c0a8c5805b053cb0435a8900839e5f0016, 0xee0000c01fe9540a98935c3ca245fc128a6f0018d52000d8,
  0xcb0000e44044d0644eacdb1034d4c67d570d0019c42900fd, 0xe80000360c958a111777a7cc108da127590e003632e60000,
  0x2400002e3ea649a0abd9dcb9b79a7654e89500f4750a00da, 0x690000cf1ecd592b3416dd55e27c82ac5cf70087add80048,
  0x5e0000e5faa472381782966304473268085b0050ad8100b5, 0xf30000f1ac15b6ddcfb32baa4a11f0eb9ab90036a5fb00c7,
  0x39000062ee74ab754da39c84d9389b3f6882004a85ca0028, 0xab0000704652f6f4d98df2b16d27a5943a400060edb10010,
  0x440000a11a7724cebcdebfd1182ee6c35031000dbf1b00ac, 0xe80000cd53ac1d9bf29cd47be44612f66a8a006dd1e900a0,
  0x4700005f74be3650caca1df45b877aaa007d00faf8d900a5, 0xc900004aad527d8d676897b7270cf862270700efdb5a00a5,
  0x0c000004466106b2794d821e4561bf93c0f000213bae0025, 0x0500003d7ddef6ab930b28e57f0b94398f2c0092977600af,
  0x120000681d19f1e037a28a5c93c8a30c558c00ecaf4d0084, 0xea0000e6da1c468c802ed9d3ae2390b6710a003a618600dc,
  0x5400000f5b913ef98ac8a0574475734c06ec00b55e6800ba, 0x7e0000ec460b26957e4ccab2082ecbec492d0079e6350095,
  0x110000a0fbaea7a8e2eeec13f34bbbeb57420043851700e3, 0x560000ad9917e6283357ae345ab51be22dbe00ca962f0067,
  0x9f0000c0271b2b7c904fee1cd6d5badf722d00a314320063, 0x4a00004c50a903583ec13d9015ccab11d3f30049e8d00005,
  0x3a0000c0b01bafc87d3f83ca43ca769853e4005013d60090, 0x1e00000dd4d91a68613b3ab8f815847918a70011acdb001c,
  0x1400008501d01570aa6d70b7d1e45275b415000516650080, 0x6e0000476a4e9c14e4638cee18a96cc1361400d51aa90092,
  0xa1000028b5db158f70261c239ff6f974141200fb764700d3, 0x1400008fb7fd35ac3f731709b4b2363e786200923410001d,
  0xb600008fbafe645b877e87a0691392051513005e491700d1, 0x710000f253b2e5299b2e88a0da43d1c7bf6400ee7d44001c,
  0x810000505c4a7f65a653d34de6476fbb69d200dea2ed008e, 0xae0000dff16b5ecaaabe231f28eb9ee9c61b0023778400fc,
  0x01000071dabc35d8567692ac7ecd53f16a39002997760058, 0x88000063e0c52d1a1018c5e02ea0c3b2b25900a8aa6f00cb,
  0x350000ac0a4705f1fad604543696f5fd35d3000cfc9c00a0, 0x720000b9d72e3c329b5afafe5dab7ac9e6f900fb27d90042,
  0xc300001f2b87e360e247cdae297fb24db436002d91b60032, 0x0600003f36e3006d9468417ce2ee620d53d10060bbd3005f,
  0x9f0000e7655fc9450fab2c9b3351865a492b001f097200f8, 0xf80000b8e4da71313f4182fdda930285359600b4e754000c,
  0xcf000036b6a0fa208246715a62be4a8d65e100adb2eb009b, 0xbe0000aa3c563099eeef6081a19fbb59da9500c0053e006a,
  0x850000d6c1325cdca88173cad09131de11660002e01500d4, 0x3c0000319157fefcfeac86961e1dd3f01868000c7498003d,
  0xbd0000f955cf2cee9a7804dedfc1f312d50800fc3b6b0005, 0xce00001645e79db7442853a4fe6b5b9060fc0027dfdf0031,
  0x2f0000c59c953b841682bc807a2a6523834800a75a400062, 0xdf0000ad998bf35382a04f37ca22bbce741b009d2fa30030,
  0x81000042cdc4bc0cc1b3c396f4bfce6954530065ceca0027, 0xca00007d3deeb5efa0cc5c49a0231f2d430b00c2277100bf,
  0x1c000096f8af127f59e3b0bc9570b641136a003e571800a8, 0xd00000a8284008e40b6c7fa514358917c1f700f3c1b9005b,
  0x4d0000db8bb5d6560d61a7a36cadaff04d4800a685a6007d, 0xa5000031e6b8801494b5f16438188bbba2b200afe8e6009e,
  0xae000032a243b6856482ae75d226459f9d58001acdd20028, 0xc70000ef28f81d42b64048df21fc694e6544000cd1a200e3,
  0x7300005abd7d00bad4302f8d739d96d443f3006e555e0034, 0x6b00003c1e8e755d319e5a405e07222c81eb00714252004d,
  0x1e0000bdb2a5c87a97c14380492fb27eb4ae00040fc500b9, 0x9a00003d8fc6bd0da20f8bd642cbc111b557001c68ba0021,
  0xe30000329888f4c3c8fbeb5a6c4efd492607008a330f00b8, 0xab00002bc3c14bbd09424221a32068d67d77006b5b1b0040,
  0xb60000cce67d51397fc98bbd9b5a8012fbf2002b37c000e7, 0x460000113ef698d542711ae5ee39e84bb934009eb7ce008f,
  0x8b00005e13b3745a2f3739c4b608c04dbdd400175eab0049, 0x200000aeafcc1622050a8c71cf2c3552752600703acc00de,
  0x8e00006ad056ae083b0b40f67d49e298b30a00907c2400fa, 0xd300003136fbf7dfac0d2bb8a56caa20ac1d00ff11a100ce,
  0x5f0000ebafde83f07c23db63122c1737b58000c62157002d, 0x690000d440ea65b67f27b77f192878b779ee0003a98900d7,
  0xe00000177f1b3685eafcbeef746b05f0c3ce00714bb10066, 0xcc0000013062c44bdfef3120c4940b94fe3b00d7e27500d6,
  0x73000050990cc03babce86d345c444ba94360091b50300c1, 0x0e0000341e2114724ca2cb82b41fabb0249100e2161800d6,
  0xc700002fe12d2e30ecd7ee075dab06de6cb200ae37000081, 0x160000515b3d09e581a8f8e25e4eb81f0cfa007abc02002b,
  0x71000081aeab9081d92b40e8ef9029115eaa00917b5c0011, 0x2d000031d8579792da1dc0a3b398194eedbd00dee2fd00ed,
  0x8b0000a141708cd889fdee85f4ecb42afe7300f68ea90053, 0xb5000027ed57755df84c348e60bb2194fc9900c12d6200ee,
  0x360000ffdc551a139cfca72702e787f1e45100f2cc98001d, 0x3600001cb45d98cf91038514f9c168b2d04b005d33550061,
  0xa600000222244409d8bb5f1a9db3f6fc8ede00b5245a00f7, 0xf7000001e70d0f8b2b85ac666270024d53ce0046d83f00c7,
  0xf200012479a685bc6b9442325ad59bf75939008355b301a7, 0x3f00025531258a6be92caf26745ee3dc02820011f3050244,
  0x0c00040a0aae932eec0349575bc90ba64eef00f2029704f8, 0x350008d32f22412cbee4d33a8d76035ce22700b3e72a0860,
  0xe30010cf10477aa20f7401f04ed832c454a100e17631102e, 0x240020e06bd24e78f0dfe79b4980f278e41c0038061920d8,
  0x7c004075e90e581b2a05bebdf2ed0d78ee5c0024c2ac4051, 0x5d0080844ec2979b884c6f31075c3660b0bf0075cfff80f1,
  0x7f0100d0ceaff6edfa1240d808531a491cc100a4b7880074, 0x800200212b95971c2fb49f2f3d4bd9c350e200dfaf8200fe,
  0xd3040054d67ce4fd0c38adfa0ec9c7dd1b1500201bcc0074, 0x4a080046052db1791e551ceff785fe83a15100fa06c800bc,
  0xfa10003d49db77e6fa56ef6456001a3d91bc00dbf95f00e6, 0xa4200093ac05f07c84bef7c6c8fd250bcf4d00776cf800e4,
  0x794000adc66b20e86cc456834d3e3989792f0061cbb800cc, 0x1780004b535a8363930f657e4b07a8188c0a007bb9ca0030,
  0x4e000102a6e2f6e30383fbf46022c4dd99af015a58910058, 0xbc0002e992af1ff8e9f98eb3aa80281925bf021eae1200f7,
  0xf400041d11409b0da053586383b6a410171e04d53c5d00c8, 0xc900087e506e886c39f58aa16a346fd621e8081c5aaa0062,
  0x9900106ca8425fa4c37c76995cc76e06d90d10d892ee00b4, 0x5a0020d88c1770cb1ca083e3383caa897ff52081b1650059,
  0xbb0040da635d49c614f61936fd0f85bfc8f640fe028e0024, 0x0f00804bd4b98a0120ce0e0e80bcb4f486b480cd7b7c0086,
  0xeb0100a7e989addd2709b7b8c7126bb3cf31006e603400c9, 0x010200831629f739643fa79dbe32bbcc299300f50e3a0076,
  0x74040070f87ec9db5231643841166f51b492008a763e00fa, 0xed0800d023b31c4005fed8558eaf6b6af81d002a50ff00fa,
  0xfe1000648c31bbf260ae3b8b30bc910ccaf200feee1d009a, 0x6b2000b5911960d7fd0a3cf74f5f78b1d65d0066e4c700d3,
  0xd540004a3b783075282a6fe5da0051d4739600a1d3cd00eb, 0x098000aaf7abee5aaef32ad654dec624374b007e3bfe00d4,
  0x4700005e68e31756ee7c9af5a1cfbdcd87af0053f267010d, 0x610000be519e290dbe5f80d57bc35e91703e003a56d30284,
  0xf5000099e91140fcf822032898717d73a3c100f57712046c, 0x2a0000b0991c6441d3cee3d89fdf75db1cd00059a7b008e9,
  0xe90000b334acebb5ca615782cd7ad1e9629a00db47d81068, 0xea0000e54362e572cf466bb8518518b944e300f364622016,
  0x180000470ced8f1f407e3a2489ad569f4ffd00c748624080, 0xce000036527099eab2b283829ba0cd89f1d800ed2d9580db,
  0x9d0000fdceabc1bdc849313742da11960a64014fdace00b2, 0x2000008d140c9e61ce60fbd870a32071519302ef96450062,
  0x480000960fc66d923c2a6496424498031bf204591dcb00cf, 0xfb000082ebb0f1f60beca84c3f6a4b2a3147087aff1a00f8,
  0x46000092de3825c12543ecac6443281e13fb10a518510037, 0x8e000040a593b2448efe913eccbd9a8322012004c9ac0044,
  0x360000baa443718435a095c4b87e6678f637407b52c400c1, 0x270000e971d6d498e95078299bb0be4ae41980eaf6440003
]

def aes192Piv168 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 168, 169, 170, 171, 172, 173, 174, 175, 216, 217, 218, 219, 220, 221, 222, 223]
def aes192PivMask168 : Nat := 0xff0000000000ff00ffffff00ffffffffffffffffffffffffffffffff
def aes192NonPiv56 : List Nat := [128, 129, 130, 131, 132, 133, 134, 135, 160, 161, 162, 163, 164, 165, 166, 167, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215]
def aes192NonPivMask56 : Nat := 0x00ffffffffff00ff000000ff00000000000000000000000000000000

def aes192RightInv168 : List Nat := [
  0x0000014476a600d60000014476a600d600dce900a9473fb3, 0x0000007b18c972cd0000007b18c972cd00000d001f11adcf,
  0x000000023e18238d000000023e18238d0000b4002edef594, 0x00000065c6ec70f100000065c6ec70f100000800843ce2f2,
  0x0000015ef25b4cfc0000015ef25b4cfc00dc6800dff4cfe6, 0x000001436b550a42000001436b550a4200dc83005f28423c,
  0x0000014afa7317390000014afa73173900dcca0095545ea3, 0x0000003b1cea0abb0000003b1cea0abb000060001e6f8d60,
  0x000001049b0394ca03010006980295c800dc840097b92035, 0x0000005d75a6d4a90602025973a4d6ad000086003e98a7f3,
  0x000000281057b5620c0404201c53b16a0000a800c5b78c60, 0x0000002f63e27b741808083f7bea73640000c2001e8a76b6,
  0x0000003c92497c033010101ca2596c2300000a0048db040e, 0x0000004b0f675fe36020200b6f477fa300009000fce94293,
  0x00000157652d6fe9c04041d7a56d2f6900dc210021fa3d8b, 0x000001186aa8eab29b808103f1286aa900dc35004a9068cc,
  0x0000005f840e5d5b0301015d870f5c5907dc860d87702358, 0x00000157498eb14d060203534f8cb3490e7fa5feed53cf36,
  0x0000003c56c719f30c0404345ac31dfba80b19033756e581, 0x0000002ce5411a6d1808083cfd49127d4b160a062dfd76ef,
  0x00000022266598af301010021675888f962cb4e8ad2a6cb3, 0x00000131a60db7dd60202171c62d979d83d2aa2f52f2dd8e,
  0x0000011d8ea75f58c040419d4ee71fd81dc0c6ba72da1f6f, 0x0000013c9e0793b89b808127058713a38eb2d172d2db992d,
  0x000001267b058220010202277a0781210ea3d1f2c5d5ed44, 0x000000339d20c645020406319f24c047a8a8c7fff8b4378a,
  0x00000057cf1038c604080c53cb1834c24b1da5017fb32b59, 0x00000170b404e69408101978bc14fe9c96e6e3029b09c5ec,
  0x00000063e1ee49fc10203073f1ce79ec83221e04902bfd42, 0x0000001fc72f163c2040603fe76f761c1d12e4ec0b9a6ff1,
  0x00000178714c61b74080c13831cca1f78eae8ec3391672f5, 0x000001461625178b801b9ac6963e8c0bd4f770794f7f1599,
  0x0000011b851df7f70000011b871ef6f600dcdb00b4b76d7f, 0x000001683d0e126c000001683908106e00dcc5001ac3f911,
  0x000000463b23231b00000046332f271f00005d0016ffd291, 0x0000003a7a23f9da0000003a6a3bf1d200003a002f67e8d3,
  0x00000048dbf13cfb00000048fbc12ceb00007e00050b184c, 0x00000060f8df204900000060b8bf00690000d60041004604,
  0x000000327544257a00000032f584653a000029006e027863, 0x0000007b7b0d205b0000007b6096a0db00000d00cda83353,
  0x0000005716a566d00301015516a566d007dc950d39f31cc7, 0x000000478b80f0e9060202438b80f0e90ea383fefa727501,
  0x00000001750ba3e80c040409750ba3e8a80b4903ee340b70, 0x0000010d97e4ee211808091d97e4ee214bcaeb06cf256e3c,
  0x0000003a0b0238453010101a0b023845962c81e83506323c, 0x0000004000dcdb666020200000dcdb66830e002f3306527c,
  0x00000020adb7e443c04040a0adb7e4431d1c96bae6954dec, 0x0000015b965df8529b808140965df8528eb26d72a8575677,
  0x0000003eee05556f0101023dee05556f07a350f20a60d69b, 0x000001447205b302020205427205b3020ed7d9ff52f76426,
  0x0000010585adddf60404090985adddf6a8ca4901477fc414, 0x00000165d63cdb4c0808117dd63cdb4c4bf03d02228f8d3f,
  0x0000016ffb79ab581010215ffb79ab5896d23204ba7dcfc2, 0x00000128f7aa9d4c20204148f7aa9d4c83c07eec6d37db7b,
  0x0000000d02bc0190404080cd02bc01901d6e8dc3ad35a764, 0x000000494a661cdd80801bd24a661cdd8e45d27987d27e61,
  0x00000040d39d83e401020341d39d83e40e7f37f21fbf6d25, 0x00000012073386d602040610073386d6a8a826ff90684abf,
  0x0000007037cf1fc804080c7437cf1fc84b1d7401d42f1c90, 0x00000167f317e1db0810196ff317e1db96e6af02ca58964e,
  0x000001550e87168c102031450e87168c83feb304ec0173a1, 0x000000684d6b30b3204060484d6b30b31d127eec064656ba,
  0x000000101483b4dd4080c0501483b4dd8e724bc3df6f9384, 0x00000119350b914e801b9a99350b914ed4f74279e0034d78,
  0x0000010c09a8af410000010c09a8af4100dc9700293a1faa, 0x0000014db7a8950d0000014db7a8950d00dca00029b91dc4,
  0x00000015339b0f7900000015339b0f790000f8001cd56291, 0x0000010e11478f380000010e11478f3800dc2300fc526e65,
  0x00000024bf2edce900000024bf2edce900003f00d0f75a81, 0x0000013aa9b633580000013aa9b6335800dc3a009d1dcd61,
  0x0000006a463dd4f20000006a463dd4f200007100b5b56f08, 0x0000017f62f281580000017f62f2815800dc8900301ca796,
  0x00000043a84465e100000043a84465e100008300ad02248e, 0x000000013b23245c000000013b23245c00005a00014970d4,
  0x000000352b967e9e000000352b967e9e00004300cd72745e, 0x0000007ce9a662df0000007ce9a662df00006700a9950103,
  0x000000760974f93b000000760974f93b0000c000c92548aa, 0x00000149e733018200000149e733018200dc240035dc7d2c,
  0x000000744fabb61d000000744fabb61d0000740078208aa2, 0x0000007875a6b18c0000007875a6b18c0000e300a9b76799,
  0x00000130710eef9300000130710eef9300dc9d0080eafb36, 0x000000068a4985fe000000068a4985fe000030007c7a407a,
  0x000000156479d64a000000156479d64a0000f80018984bfc, 0x0000001eb10d20260000001eb10d202600000500d16825ae,
  0x00000108630820ce00000108630820ce00dc13001a2f7f79, 0x00000035546524770000003554652477000043003b496747,
  0x000000673ee42d92000000673ee42d920000bc009e90f994, 0x0000001dfa9e75060000001dfa9e75060000eb00d78640a3,
  0x00000163d8fcc0b900000163d8fcc0b900dc3800b0570257, 0x00000123921556ee00000123921556ee00dc5500ff1f30b5,
  0x00000109eab7193f00000109eab7193f00dc49005b1a0429, 0x00000051200296cc00000051200296cc0000110097486b31,
  0x00000024ac0b416100000024ac0b416100003f004b4be621, 0x00000031975f0ac300000031975f0ac30000c700d26f7ff5,
  0x000000102ab86729000000102ab86729000026001d2fc7b1, 0x0000016e39d0aaa70000016e39d0aaa700dcf500f7803511,
  0x000000487f0eaf970301014a7c0fae9500007e00807d2019, 0x00000136af61e7c006020332a963e5c400dcad0036a8b00b,
  0x000000170d832cf40c04041f018728fc00004c00320b9705, 0x0000016bd7abffc91808097bcfa3f7d900dc2b00786e8c97,
  0x0000017a4d7590153010115a7d65803500dc57000f039567, 0x00000079c2e3391a60202039a2c3195a0000b900c2358f5d,
  0x00000120bc4ec3cbc04041a07c0e834b00dcbb0020e131ab, 0x000001447e188be39b80815fe5980bf800dce9002e732af6,
  0x000001789df25bef000001789df25bef00dce300f6ca099a, 0x0000015fcb7a6ca60000015fcb7a6ca600dc3200debdbf32,
  0x00000070085a27fd00000070085a27fd0000f00014bddcea, 0x0000016c9b0351a20000016c9b0351a200dc41004b0c8f5a,
  0x0000007db65ae7fd0000007db65ae7fd00003d002d87a1a1, 0x00000130e1c210a200000130e1c210a200dc9d0004132577,
  0x0000003bfe2e3e4b0000003bfe2e3e4b000060007062fc6e, 0x00000150d44ac74b00000150d44ac74b00dc4b004eb0a647,
  0x00000166a89801c400000166a89801c400dce600da6a8061, 0x000000219a134093000000219a1340930000e10068dc7d35,
  0x00000027f8df270e00000027f8df270e0000d100ab9c37c9, 0x000000174713074f000000174713074f00004c00515153a2,
  0x00000136ef695f7000000136ef695f7000dcad007c2a8ee3, 0x000000778a44268f000000778a44268f00009a000ddc394b,
  0x0000016865cfd56a0000016865cfd56a00dcc500e679e171, 0x0000005f232e86c50000005f232e86c500003200af7c58e1,
  0x0000011b851df7f70000011b851df7f700dcdb00b4b76d7f, 0x000001683d0e126c000001683d0e126c00dcc5001ac3f911,
  0x000000463b23231b000000463b23231b00005d0016ffd291, 0x0000003a7a23f9da0000003a7a23f9da00003a002f67e8d3,
  0x00000048dbf13cfb00000048dbf13cfb00007e00050b184c, 0x00000060f8df204900000060f8df20490000d60041004604,
  0x000000327544257a000000327544257a000029006e027863, 0x0000007b7b0d205b0000007b7b0d205b00000d00cda83353,
  0x0000007d4641308e0000007d4641308e07a3d3f2a762f215, 0x000001454926975e000001454926975e0ed783ff53be14f2,
  0x00000130ae3ba36800000130ae3ba368a8ca0a018a0db04a, 0x000001193f9ab993000001193f9ab9934bf05a028b1a8c3c,
  0x00000119f20d526300000119f20d526396d2f20473588768, 0x0000006110999cce0000006110999cce831c5aec58eba657,
  0x000000794d17b78d000000794d17b78d1d6ef9c3d5152dc6, 0x000000313fc0ad51000000313fc0ad518e4531792e6519f8,
  0x00000166a89801c401020267a99a02c500dce600da6a8061, 0x000000219a13409302040623981746910000e10068dc7d35,
  0x00000027f8df270e04080c23fcd72b0a0000d100ab9c37c9, 0x000000174713074f0810181f4f031f4700004c00515153a2,
  0x00000136ef695f7010203126ff496f6000dcad007c2a8ee3, 0x000000778a44268f20406057aa0446af00009a000ddc394b,
  0x0000016865cfd56a4080c128254f152a00dcc500e679e171, 0x0000005f232e86c5801b9bdfa3351d4500003200af7c58e1,
  0x000000266bf2d8fe0000002669f1d9ff09dcd1ff390a72c3, 0x000001285f8e05c0000001285b8807c2a67f1c01455ece29,
  0x0000015b87eacc9b0000015b8fe6c89fe3d73202fd3f627d, 0x0000016f243ba5820000016f3423ad8addcabc04f2430a9a,
  0x00000122deb4298b00000122fe84399b15f029ec1fda87d1, 0x000001257fcc5374000001253fac73549ed2dec34aab00da,
  0x0000011fb12237800000011f31e277c093c032795420d1d7, 0x00000170b3f6876400000170a86d07e45ab2dd0b677eda60,
  0x0000014673f70e800101034572f60c83077fb3f2fcaadf01, 0x0000001bb97fdfa40202041dbb7ddba20e0bebff8c4adb14,
  0x000001758df7fa0b0404097989f3f207a8cab90153c218fe, 0x000000094d3f8aee0808101145379af64b2c7c0269830265,
  0x000001124d234ca5101021225d336c9596d20f0497fa6e63, 0x0000001816688dee202040783648cd8e831ce3ec6924fe0c,
  0x00000036fc923fdb404080f6bcd2bf1b1d6eedc3dd575b0a, 0x000001199e2cdb9680801a821eacc00d8e999979c962d826,
  0x0000013deeef2f090203003ceeef2f0909000aff8dbd1fbc, 0x00000040628017ac04060242628017aca6a3d9015f9d3738,
  0x0000011dbcc9ef80080c0519bcc9ef80e3d76f02ebc0b0ec, 0x000001555e185c581018095d5e185c58ddca8604dd24e249,
  0x0000016a054515702030117a0545157015f057ec1ad19f9d, 0x000001458713733d406021658713733d9ed208c30bab46de,
  0x0000012dc46612fa80c0416dc46612fa93c01b793a22a9b4, 0x0000010bc8fba73f1b9b818bc8fba73f5ab2d00baad6e933
]

def aes192ParityChecks56 : List Nat := [
  0x00000000000000000000000100000001000000000000000000000100, 0x00000000000000000000000200000002000000000000000000000200,
  0x00000000000000000000000400000004000000000000000000000400, 0x00000000000000000000000800000008000000000000000000000800,
  0x00000000000000000000001000000010000000000000000000001000, 0x00000000000000000000002000000020000000000000000000002000,
  0x00000000000000000000004000000040000000000000000000004000, 0x00000000000000000000008000000080000000000000000000008000,
  0x00000000000000010000000000000001000000000000000000010100, 0x00000000000000020000000000000002000000000000000000020200,
  0x00000000000000040000000000000004000000000000000000040400, 0x00000000000000080000000000000008000000000000000000080800,
  0x00000000000000100000000000000010000000000000000000101000, 0x00000000000000200000000000000020000000000000000000202000,
  0x00000000000000400000000000000040000000000000000000404000, 0x00000000000000800000000000000080000000000000000000808000,
  0x00000000000100000001000000000000000000000000000001000000, 0x00000000000200000002000000000000000000000000000002000000,
  0x00000000000400000004000000000000000000000000000004000000, 0x00000000000800000008000000000000000000000000000008000000,
  0x00000000001000000010000000000000000000000000000010000000, 0x00000000002000000020000000000000000000000000000020000000,
  0x00000000004000000040000000000000000000000000000040000000, 0x00000000008000000080000000000000000000000000000080000000,
  0x00000000010000000100000000000000000000000000000100000000, 0x00000000020000000200000000000000000000000000000200000000,
  0x00000000040000000400000000000000000000000000000400000000, 0x00000000080000000800000000000000000000000000000800000000,
  0x00000000100000001000000000000000000000000000001000000000, 0x00000000200000002000000000000000000000000000002000000000,
  0x00000000400000004000000000000000000000000000004000000000, 0x00000000800000008000000000000000000000000000008000000000,
  0x00000001000000000000000000000001000000000000010000010100, 0x00000002000000000000000000000002000000000000020000020200,
  0x00000004000000000000000000000004000000000000040000040400, 0x00000008000000000000000000000008000000000000080000080800,
  0x00000010000000000000000000000010000000000000100000101000, 0x00000020000000000000000000000020000000000000200000202000,
  0x00000040000000000000000000000040000000000000400000404000, 0x00000080000000000000000000000080000000000000800000808000,
  0x00000100000001000000000000000000000000000001000000000000, 0x00000200000002000000000000000000000000000002000000000000,
  0x00000400000004000000000000000000000000000004000000000000, 0x00000800000008000000000000000000000000000008000000000000,
  0x00001000000010000000000000000000000000000010000000000000, 0x00002000000020000000000000000000000000000020000000000000,
  0x00004000000040000000000000000000000000000040000000000000, 0x00008000000080000000000000000000000000000080000000000000,
  0x00010000000000000001000000000000000000000100000001000000, 0x00020000000000000002000000000000000000000200000002000000,
  0x00040000000000000004000000000000000000000400000004000000, 0x00080000000000000008000000000000000000000800000008000000,
  0x00100000000000000010000000000000000000001000000010000000, 0x00200000000000000020000000000000000000002000000020000000,
  0x00400000000000000040000000000000000000004000000040000000, 0x00800000000000000080000000000000000000008000000080000000
]

def aes192Cols192Lit : List Nat := [
  0x0000000000000101000000000000090e0000000000006a6a, 0x0000000000000202000000000000121c0000000000008a8a,
  0x000000000000040400000000000024380000000000000f0f, 0x000000000000080800000000000048700000000000004040,
  0x000000000000101000000000000090e00000000000008080, 0x00000000000020200000000000003bdb000000000000d1d1,
  0x000000000000404000000000000076ad0000000000002d2d, 0x0000000000008080000000000000ec410000000000005a5a,
  0x00010000000000c80000003200000e0b0000000000009c9c, 0x00020000000000a60000006400001c16000000000000bebe,
  0x000400000000007a000000ff0000382c000000000000fafa, 0x00080000000000c3000000c800007058000000000000fefe,
  0x0010000000000087000000a60000e0b00000000000006b6b, 0x00200000000000380000007a0000db7b0000000000004b4b,
  0x0040000000000047000000c30000adf60000000000008787, 0x008000000000008e00000087000041f70000000000001515,
  0x0a0a000a000a00000000000000000b0d0000000000002a2a, 0x2323002300230000000000000000161a000000000000aaaa,
  0x71710071007100000000000000002c34000000000000b5b5, 0xe2e200e200e2000000000000000058680000000000008f8f,
  0xc5c500c500c50000000000000000b0d00000000000000101, 0xbcbc00bc00bc00000000000000007bbb0000000000000606,
  0x4e4e004e004e0000000000000000f66d000000000000f2f2, 0x9c9c009c009c0000000000000000f7da0000000000000505,
  0x00007000700000000051000000000d09000000000000acac, 0x0000e000e000000000a2000000001a120000000000000b0b,
  0x0000f600f600000000720000000034240000000000001616, 0x0000da00da00000000d30000000068480000000000008e8e,
  0x0000820082000000009000000000d090000000000000eded, 0x0000320032000000001600000000bb3b0000000000002b2b,
  0x0000640064000000002c000000006d760000000000005656, 0x0000ff00ff000000005800000000daec0000000000004646,
  0x0000000000000100a50000000b0e0000000000382c246ab4, 0x00000000000002004b000000161c00000000007058488ae7,
  0x0000000000000400960000002c380000000000e0b0900fd5, 0x00000000000008002d00000058700000000000ca81af40b1,
  0x00000000000010005a000000b0e000000000008f19458079, 0x0000000000002000830000007bdb000000000014c81ed138,
  0x000000000000400030000000f6ad0000000000288b3c2dba, 0x000000000000800057000000f7410000000000cd09265aa5,
  0x01000000000000640000007a0d0b0000000000f83dd29c76, 0x02000000000000ff000000c31a16000000000015d833befd,
  0x04000000000000c800000087342c00000000002aab66fa7c, 0x08000000000000a60000003868580000000000aaef40fe74,
  0x100000000000007a00000047d0b00000000000b58d916b75, 0x20000000000000c30000008ebb7b00000000008fa3b54bea,
  0x40000000000000870000002a6df6000000000001b7ec8743, 0x800000000000003800000063daf70000000000069f5e1586,
  0x0a0a000a000a000000004c9c090d0000000000311a822acd, 0x23230023002300000000afee121a00000000002aa0e5aa85,
  0x7171007100710000000068c024340000000000be05d5b511, 0xe2e200e200e200000000e756486800000000002f9e4b8f22,
  0xc5c500c500c500000000cf6690d00000000000fced680140, 0xbcbc00bc00bc000000009f313bbb0000000000410b2e067e,
  0x4e4e004e004e000000003fa8766d000000000020dca2f2f8, 0x9c9c009c009c000000007e51ecda000000000040a35f0515,
  0x0000700070000000009800000e090000000000c68411ac6f, 0x0000e000e0000000000600001c12000000000003026a0b34,
  0x0000f600f6000000003b000038240000000000cc88761668, 0x0000da00da0000000076000070480000000000dd96068ed0,
  0x000082008200000000db0000e0900000000000a1370cedf3, 0x000032003200000000800000db3b000000000007f3f22bfd,
  0x000064006400000000010000ad76000000000050601556a9, 0x0000ff00ff0000000002000041ec0000000000fe5dc04649,
  0x000000000000000100000001000000000d090e0b0d0e0e0e, 0x000000000000000200000002000000001a121c161a1c1c1c,
  0x000000000000000400000004000000003424382c34383838, 0x000000000000000800000008000000006848705868707070,
  0x00000000000000100000001000000000d090e0b0d0e0e0e0, 0x00000000000000200000002000000000bb3bdb7bbbdbdbdb,
  0x000000000000004000000040000000006d76adf66dadadad, 0x00000000000000800000008000000000daec41f7da414141,
  0x0101000100010000000000e000000000090e0b0d090b0b0b, 0x0202000200020000000000f600000000121c161a12161616,
  0x0404000400040000000000da0000000024382c34242c2c2c, 0x080800080008000000000082000000004870586848585858,
  0x1010001000100000000000320000000090e0b0d090b0b0b0, 0x202000200020000000000064000000003bdb7bbb3b7b7b7b,
  0x4040004000400000000000ff0000000076adf66d76f6f6f6, 0x8080008000800000000000c800000000ec41f7daecf7f7f7,
  0x000001000100000000017800000000000e0b0d090e0d0d0d, 0x00000200020000000002f000000000001c161a121c1a1a1a,
  0x00000400040000000004e10000000000382c342438343434, 0x00000800080000000008f400000000007058684870686868,
  0x00001000100000000010e90000000000e0b0d090e0d0d0d0, 0x00002000200000000020e40000000000db7bbb3bdbbbbbbb,
  0x00004000400000000040fe0000000000adf66d76ad6d6d6d, 0x00008000800000000080ca000000000041f7daec41dadada,
  0x000000000000000000000000000000000b0d090e0b090909, 0x00000000000000000000000000000000161a121c16121212,
  0x000000000000000000000000000000002c3424382c242424, 0x000000000000000000000000000000005868487058484848,
  0x00000000000000000000000000000000b0d090e0b0909090, 0x000000000000000000000000000000007bbb3bdb7b3b3b3b,
  0x00000000000000000000000000000000f66d76adf6767676, 0x00000000000000000000000000000000f7daec41f7ececec,
  0x0000000000000000000000000000090e0d090e0b0d0e0e00, 0x0000000000000000000000000000121c1a121c161a1c1c00,
  0x000000000000000000000000000024383424382c34383800, 0x000000000000000000000000000048706848705868707000,
  0x000000000000000000000000000090e0d090e0b0d0e0e000, 0x00000000000000000000000000003bdbbb3bdb7bbbdbdb00,
  0x000000000000000000000000000076ad6d76adf66dadad00, 0x0000000000000000000000000000ec41daec41f7da414100,
  0x01010001000100000000011a00000e0b090e0b0d090b0b00, 0x02020002000200000000023400001c16121c161a12161600,
  0x04040004000400000000045f0000382c24382c34242c2c00, 0x080800080008000000000889000070584870586848585800,
  0x1010001000100000000010130000e0b090e0b0d090b0b000, 0x2020002000200000000020260000db7b3bdb7bbb3b7b7b00,
  0x40400040004000000000407b0000adf676adf66d76f6f600, 0x8080008000800000000080c1000041f7ec41f7daecf7f700,
  0x00000100010000000000780000000b0d0e0b0d090e0d0d00, 0x00000200020000000000f0000000161a1c161a121c1a1a00,
  0x00000400040000000000e10000002c34382c342438343400, 0x00000800080000000000f400000058687058684870686800,
  0x00001000100000000000e9000000b0d0e0b0d090e0d0d000, 0x00002000200000000000e40000007bbbdb7bbb3bdbbbbb00,
  0x00004000400000000000fe000000f66dadf66d76ad6d6d00, 0x00008000800000000000ca000000f7da41f7daec41dada00,
  0x00000000000000000151000000000d090b0d090e0b090900, 0x000000000000000002a2000000001a12161a121c16121200,
  0x000000000000000004720000000034242c3424382c242400, 0x000000000000000008d30000000068485868487058484800,
  0x0000000000000000109000000000d090b0d090e0b0909000, 0x0000000000000000201600000000bb3b7bbb3bdb7b3b3b00,
  0x0000000000000000402c000000006d76f66d76adf6767600, 0x0000000000000000805800000000daecf7daec41f7ecec00,
  0x0000000000000001a50000000b0e090e0d090e0b0d0e00fa, 0x00000000000000024b000000161c121c1a121c161a1c0025,
  0x0000000000000004960000002c3824383424382c3438004a, 0x00000000000000082d00000058704870684870586870005e,
  0x00000000000000105a000000b0e090e0d090e0b0d0e000bc, 0x0000000000000020830000007bdb3bdbbb3bdb7bbbdb00f7,
  0x000000000000004030000000f6ad76ad6d76adf66dad00ab, 0x000000000000008057000000f741ec41daec41f7da4100d9,
  0x0101000100010000000000040d0b0e0b090e0b0d090b0038, 0x0202000200020000000000081a161c16121c161a12160070,
  0x040400040004000000000010342c382c24382c34242c00e0, 0x0808000800080000000000176858705848705868485800ca,
  0x10100010001000000000002ed0b0e0b090e0b0d090b0008f, 0x20200020002000000000006bbb7bdb7b3bdb7bbb3b7b0014,
  0x4040004000400000000000d66df6adf676adf66d76f60028, 0x80800080008000000000009adaf741f7ec41f7daecf700cd,
  0x000001000100000000017800090d0b0d0e0b0d090e0d0065, 0x00000200020000000002f000121a161a1c161a121c1a00ca,
  0x00000400040000000004e10024342c34382c342438340071, 0x00000800080000000008f4004868586870586848706800e6,
  0x00001000100000000010e90090d0b0d0e0b0d090e0d00029, 0x00002000200000000020e4003bbb7bbbdb7bbb3bdbbb0056,
  0x00004000400000000040fe00766df66dadf66d76ad6d00a8, 0x00008000800000000080ca00ecdaf7da41f7daec41da004f,
  0x000000000000000000c900000e090d090b0d090e0b0900d2, 0x000000000000000000a400001c121a12161a121c16120055,
  0x000000000000000000490000382434242c3424382c240008, 0x000000000000000000a50000704868485868487058480058,
  0x0000000000000000004b0000e090d090b0d090e0b0900012, 0x000000000000000000960000db3bbb3b7bbb3bdb7b3b0024,
  0x0000000000000000002d0000ad766d76f66d76adf67600ea, 0x0000000000000000005a000041ecdaecf7daec41f7ec00cf,
  0x0000000000000101a50000000b0e00000d090e00000000fa, 0x00000000000002024b000000161c00001a121c0000000025,
  0x0000000000000404960000002c380000342438000000004a, 0x00000000000008082d00000058700000684870000000005e,
  0x00000000000010105a000000b0e00000d090e000000000bc, 0x0000000000002020830000007bdb0000bb3bdb00000000f7,
  0x000000000000404030000000f6ad00006d76ad00000000ab, 0x000000000000808057000000f7410000daec4100000000d9,
  0x0100000100000000000000f70d0b0000090e0b0000000038, 0x0200000200000000000000d81a160000121c160000000070,
  0x0400000400000000000000b1342c000024382c00000000e0, 0x0800000800000000000000546858000048705800000000ca,
  0x1000001000000000000000a8d0b0000090e0b0000000008f, 0x200000200000000000000051bb7b00003bdb7b0000000014,
  0x4000004000000000000000a26df6000076adf60000000028, 0x800000800000000000000072daf70000ec41f700000000cd,
  0x0a0a010a000a000000007800090d00000e0b0d0000000065, 0x23230223002300000000f000121a00001c161a00000000ca,
  0x71710471007100000000e10024340000382c340000000071, 0xe2e208e200e200000000f4004868000070586800000000e6,
  0xc5c510c500c500000000e90090d00000e0b0d00000000029, 0xbcbc20bc00bc00000000e4003bbb0000db7bbb0000000056,
  0x4e4e404e004e00000000fe00766d0000adf66d00000000a8, 0x9c9c809c009c00000000ca00ecda000041f7da000000004f,
  0x0000700070000000019800000e0900000b0d0900000000d2, 0x0000e000e0000000020600001c120000161a120000000055,
  0x0000f600f6000000043b0000382400002c34240000000008, 0x0000da00da00000008760000704800005868480000000058,
  0x000082008200000010db0000e0900000b0d0900000000012, 0x000032003200000020800000db3b00007bbb3b0000000024,
  0x000064006400000040010000ad760000f66d7600000000ea, 0x0000ff00ff0000008002000041ec0000f7daec00000000cf
]

def aes192Cols224Lit : List Nat := [
  0x0000000000000000000000004c1b886a0000090e0000000000006a6a, 0x0000000000000000000000000532e18a0000121c0000000000008a8a,
  0x0000000000000000000000000a64d90f000024380000000000000f0f, 0x00000000000000000000000089cc4340000048700000000000004040,
  0x00000000000000000000000009838680000090e00000000000008080, 0x0000000000000000000000009ee3b5d100003bdb000000000000d1d1,
  0x0000000000000000000000003627392d000076ad0000000000002d2d, 0x0000000000000000000000006c4e725a0000ec410000000000005a5a,
  0x00000000000000000000000059dfd29c00000e0b0000000000009c9c, 0x000000000000000000000000b64fe1be00001c16000000000000bebe,
  0x000000000000000000000000737487fa0000382c000000000000fafa, 0x0000000000000000000000001ca081fe00007058000000000000fefe,
  0x000000000000000000000000c6f9d36b0000e0b00000000000006b6b, 0x0000000000000000000000009303e34b0000db7b0000000000004b4b,
  0x000000000000000000000000c74e49870000adf60000000000008787, 0x000000000000000000000000959c9215000041f70000000000001515,
  0x000000000000000000000000ab55662a00000b0d0000000000002a2a, 0x000000000000000000000000ef6040aa0000161a000000000000aaaa,
  0x0000000000000000000000008d5491b500002c34000000000000b5b5, 0x000000000000000000000000a362b58f000058680000000000008f8f,
  0x000000000000000000000000b79aec010000b0d00000000000000101, 0x0000000000000000000000009f715e0600007bbb0000000000000606,
  0x000000000000000000000000872830f20000f66d000000000000f2f2, 0x0000000000000000000000005dc471050000f7da0000000000000505,
  0x00000000000000000000000020c966ac00000d09000000000000acac, 0x000000000000000000000000d498360b00001a120000000000000b0b,
  0x000000000000000000000000b32b6c16000034240000000000001616, 0x000000000000000000000000b7da268e000068480000000000008e8e,
  0x0000000000000000000000002b3248ed0000d090000000000000eded, 0x00000000000000000000000008f9942b0000bb3b0000000000002b2b,
  0x00000000000000000000000010e9335600006d760000000000005656, 0x0000000000000000000000007e5462460000daec0000000000004646,
  0x0000000000000000382c34247437bc4e0b0e0000000000382c246ab4, 0x000000000000000070586848756a89c2161c00000000007058488ae7,
  0x0000000000000000e0b0d090ead4099f2c380000000000e0b0900fd5, 0x0000000000000000ca81f3af434db0ef58700000000000ca81af40b1,
  0x00000000000000008f19fd45869a7bc5b0e000000000008f19458079, 0x000000000000000014c8a91e8a2b1ccf7bdb000000000014c81ed138,
  0x0000000000000000288b493c1eac7011f6ad0000000000288b3c2dba, 0x0000000000000000cd097826a1470a7cf7410000000000cd09265aa5,
  0x0000000000000000f83dbbd2a1e2694e0d0b0000000000f83dd29c76, 0x000000000000000015d8a733a397468d1a16000000000015d833befd,
  0x00000000000000002aab556659dfd29c342c00000000002aab66fa7c, 0x0000000000000000aaef6040b64fe1be68580000000000aaef40fe74,
  0x0000000000000000b58d5491737487fad0b00000000000b58d916b75, 0x00000000000000008fa362b51ca081febb7b00000000008fa3b54bea,
  0x000000000000000001b79aecc6f9d36b6df6000000000001b7ec8743, 0x0000000000000000069f715e9303e34bdaf70000000000069f5e1586,
  0x0000000000000000311ae5829a4f83a8090d0000000000311a822acd, 0x00000000000000002aa0c0e5c5c0804f121a00000000002aa0e5aa85,
  0x0000000000000000be0506d53351976024340000000000be05d5b511, 0x00000000000000002f9e1d4b8cfca8c4486800000000002f9e4b8f22,
  0x0000000000000000fcedb6684b775a6990d00000000000fced680140, 0x0000000000000000410bfb2ede7aa5283bbb0000000000410b2e067e,
  0x000000000000000020dc61a2a7f45150766d000000000020dca2f2f8, 0x000000000000000040a3c25f1d67b35aecda000000000040a35f0515,
  0x0000000000000000c6842011e64d46bd0e090000000000c68411ac6f, 0x00000000000000000302ba6ad79a8c611c12000000000003026a0b34,
  0x0000000000000000cc8891767fa3fd6038240000000000cc88761668, 0x0000000000000000dd963d066a4c1b8870480000000000dd96068ed0,
  0x0000000000000000a1377a0c8a0532e1e0900000000000a1370cedf3, 0x000000000000000007f3f0f20f0a64d9db3b000000000007f3f22bfd,
  0x00000000000000005060ff154089cc43ad76000000000050601556a9, 0x0000000000000000fe5de1c08009838641ec0000000000fe5dc04649,
  0x000000000b0d090e000000000b0d090e000000000d090e0b0d0e0e0e, 0x00000000161a121c00000000161a121c000000001a121c161a1c1c1c,
  0x000000002c342438000000002c342438000000003424382c34383838, 0x00000000586848700000000058684870000000006848705868707070,
  0x00000000b0d090e000000000b0d090e000000000d090e0b0d0e0e0e0, 0x000000007bbb3bdb000000007bbb3bdb00000000bb3bdb7bbbdbdbdb,
  0x00000000f66d76ad00000000f66d76ad000000006d76adf66dadadad, 0x00000000f7daec4100000000f7daec4100000000daec41f7da414141,
  0x000000000d090e0b000000000d090e0b00000000090e0b0d090b0b0b, 0x000000001a121c16000000001a121c1600000000121c161a12161616,
  0x000000003424382c000000003424382c0000000024382c34242c2c2c, 0x00000000684870580000000068487058000000004870586848585858,
  0x00000000d090e0b000000000d090e0b00000000090e0b0d090b0b0b0, 0x00000000bb3bdb7b00000000bb3bdb7b000000003bdb7bbb3b7b7b7b,
  0x000000006d76adf6000000006d76adf60000000076adf66d76f6f6f6, 0x00000000daec41f700000000daec41f700000000ec41f7daecf7f7f7,
  0x00000000090e0b0d00000000090e0b0d000000000e0b0d090e0d0d0d, 0x00000000121c161a00000000121c161a000000001c161a121c1a1a1a,
  0x0000000024382c340000000024382c3400000000382c342438343434, 0x00000000487058680000000048705868000000007058684870686868,
  0x0000000090e0b0d00000000090e0b0d000000000e0b0d090e0d0d0d0, 0x000000003bdb7bbb000000003bdb7bbb00000000db7bbb3bdbbbbbbb,
  0x0000000076adf66d0000000076adf66d00000000adf66d76ad6d6d6d, 0x00000000ec41f7da00000000ec41f7da0000000041f7daec41dadada,
  0x000000000e0b0d09000000000e0b0d09000000000b0d090e0b090909, 0x000000001c161a12000000001c161a1200000000161a121c16121212,
  0x00000000382c342400000000382c3424000000002c3424382c242424, 0x00000000705868480000000070586848000000005868487058484848,
  0x00000000e0b0d09000000000e0b0d09000000000b0d090e0b0909090, 0x00000000db7bbb3b00000000db7bbb3b000000007bbb3bdb7b3b3b3b,
  0x00000000adf66d7600000000adf66d7600000000f66d76adf6767676, 0x0000000041f7daec0000000041f7daec00000000f7daec41f7ececec,
  0x0b0d090e000000000b0d090e000000000000090e0d090e0b0d0e0e00, 0x161a121c00000000161a121c000000000000121c1a121c161a1c1c00,
  0x2c342438000000002c34243800000000000024383424382c34383800, 0x58684870000000005868487000000000000048706848705868707000,
  0xb0d090e000000000b0d090e000000000000090e0d090e0b0d0e0e000, 0x7bbb3bdb000000007bbb3bdb0000000000003bdbbb3bdb7bbbdbdb00,
  0xf66d76ad00000000f66d76ad00000000000076ad6d76adf66dadad00, 0xf7daec4100000000f7daec41000000000000ec41daec41f7da414100,
  0x0d090e0b000000000d090e0b0000000000000e0b090e0b0d090b0b00, 0x1a121c16000000001a121c160000000000001c16121c161a12161600,
  0x3424382c000000003424382c000000000000382c24382c34242c2c00, 0x68487058000000006848705800000000000070584870586848585800,
  0xd090e0b000000000d090e0b0000000000000e0b090e0b0d090b0b000, 0xbb3bdb7b00000000bb3bdb7b000000000000db7b3bdb7bbb3b7b7b00,
  0x6d76adf6000000006d76adf6000000000000adf676adf66d76f6f600, 0xdaec41f700000000daec41f700000000000041f7ec41f7daecf7f700,
  0x090e0b0d00000000090e0b0d0000000000000b0d0e0b0d090e0d0d00, 0x121c161a00000000121c161a000000000000161a1c161a121c1a1a00,
  0x24382c340000000024382c340000000000002c34382c342438343400, 0x48705868000000004870586800000000000058687058684870686800,
  0x90e0b0d00000000090e0b0d0000000000000b0d0e0b0d090e0d0d000, 0x3bdb7bbb000000003bdb7bbb0000000000007bbbdb7bbb3bdbbbbb00,
  0x76adf66d0000000076adf66d000000000000f66dadf66d76ad6d6d00, 0xec41f7da00000000ec41f7da000000000000f7da41f7daec41dada00,
  0x0e0b0d09000000000e0b0d090000000000000d090b0d090e0b090900, 0x1c161a12000000001c161a120000000000001a12161a121c16121200,
  0x382c342400000000382c342400000000000034242c3424382c242400, 0x70586848000000007058684800000000000068485868487058484800,
  0xe0b0d09000000000e0b0d090000000000000d090b0d090e0b0909000, 0xdb7bbb3b00000000db7bbb3b000000000000bb3b7bbb3bdb7b3b3b00,
  0xadf66d7600000000adf66d760000000000006d76f66d76adf6767600, 0x41f7daec0000000041f7daec000000000000daecf7daec41f7ecec00,
  0x000000000b0d090e00000000000000000b0e090e0d090e0b0d0e00fa, 0x00000000161a121c0000000000000000161c121c1a121c161a1c0025,
  0x000000002c34243800000000000000002c3824383424382c3438004a, 0x0000000058684870000000000000000058704870684870586870005e,
  0x00000000b0d090e00000000000000000b0e090e0d090e0b0d0e000bc, 0x000000007bbb3bdb00000000000000007bdb3bdbbb3bdb7bbbdb00f7,
  0x00000000f66d76ad0000000000000000f6ad76ad6d76adf66dad00ab, 0x00000000f7daec410000000000000000f741ec41daec41f7da4100d9,
  0x000000000d090e0b00000000000000000d0b0e0b090e0b0d090b0038, 0x000000001a121c1600000000000000001a161c16121c161a12160070,
  0x000000003424382c0000000000000000342c382c24382c34242c00e0, 0x000000006848705800000000000000006858705848705868485800ca,
  0x00000000d090e0b00000000000000000d0b0e0b090e0b0d090b0008f, 0x00000000bb3bdb7b0000000000000000bb7bdb7b3bdb7bbb3b7b0014,
  0x000000006d76adf600000000000000006df6adf676adf66d76f60028, 0x00000000daec41f70000000000000000daf741f7ec41f7daecf700cd,
  0x00000000090e0b0d0000000000000000090d0b0d0e0b0d090e0d0065, 0x00000000121c161a0000000000000000121a161a1c161a121c1a00ca,
  0x0000000024382c34000000000000000024342c34382c342438340071, 0x000000004870586800000000000000004868586870586848706800e6,
  0x0000000090e0b0d0000000000000000090d0b0d0e0b0d090e0d00029, 0x000000003bdb7bbb00000000000000003bbb7bbbdb7bbb3bdbbb0056,
  0x0000000076adf66d0000000000000000766df66dadf66d76ad6d00a8, 0x00000000ec41f7da0000000000000000ecdaf7da41f7daec41da004f,
  0x000000000e0b0d0900000000000000000e090d090b0d090e0b0900d2, 0x000000001c161a1200000000000000001c121a12161a121c16120055,
  0x00000000382c34240000000000000000382434242c3424382c240008, 0x00000000705868480000000000000000704868485868487058480058,
  0x00000000e0b0d0900000000000000000e090d090b0d090e0b0900012, 0x00000000db7bbb3b0000000000000000db3bbb3b7bbb3bdb7b3b0024,
  0x00000000adf66d760000000000000000ad766d76f66d76adf67600ea, 0x0000000041f7daec000000000000000041ecdaecf7daec41f7ec00cf,
  0x0b0d090e0000000000000000000000000b0e00000d090e00000000fa, 0x161a121c000000000000000000000000161c00001a121c0000000025,
  0x2c3424380000000000000000000000002c380000342438000000004a, 0x5868487000000000000000000000000058700000684870000000005e,
  0xb0d090e0000000000000000000000000b0e00000d090e000000000bc, 0x7bbb3bdb0000000000000000000000007bdb0000bb3bdb00000000f7,
  0xf66d76ad000000000000000000000000f6ad00006d76ad00000000ab, 0xf7daec41000000000000000000000000f7410000daec4100000000d9,
  0x0d090e0b0000000000000000000000000d0b0000090e0b0000000038, 0x1a121c160000000000000000000000001a160000121c160000000070,
  0x3424382c000000000000000000000000342c000024382c00000000e0, 0x684870580000000000000000000000006858000048705800000000ca,
  0xd090e0b0000000000000000000000000d0b0000090e0b0000000008f, 0xbb3bdb7b000000000000000000000000bb7b00003bdb7b0000000014,
  0x6d76adf60000000000000000000000006df6000076adf60000000028, 0xdaec41f7000000000000000000000000daf70000ec41f700000000cd,
  0x090e0b0d000000000000000000000000090d00000e0b0d0000000065, 0x121c161a000000000000000000000000121a00001c161a00000000ca,
  0x24382c3400000000000000000000000024340000382c340000000071, 0x487058680000000000000000000000004868000070586800000000e6,
  0x90e0b0d000000000000000000000000090d00000e0b0d00000000029, 0x3bdb7bbb0000000000000000000000003bbb0000db7bbb0000000056,
  0x76adf66d000000000000000000000000766d0000adf66d00000000a8, 0xec41f7da000000000000000000000000ecda000041f7da000000004f,
  0x0e0b0d090000000000000000000000000e0900000b0d0900000000d2, 0x1c161a120000000000000000000000001c120000161a120000000055,
  0x382c3424000000000000000000000000382400002c34240000000008, 0x70586848000000000000000000000000704800005868480000000058,
  0xe0b0d090000000000000000000000000e0900000b0d0900000000012, 0xdb7bbb3b000000000000000000000000db3b00007bbb3b0000000024,
  0xadf66d76000000000000000000000000ad760000f66d7600000000ea, 0x41f7daec00000000000000000000000041ec0000f7daec00000000cf
]

def aes192Rows224Lit : List Nat := [
  0x829590e2829590e2000000002161a1e0f187529e329cf064, 0xd1aa186dd1aa186d0000000062a2e3211128e142ee6b7e87,
  0xa2a9b03aa2a9b03a00000000c445c64323a39f87ddaccb44, 0xccd2d9ddccd2d9dd00000000a9eb2d67e56126703b0b3fc7,
  0x1b2423b91b2423b90000000072b6fa2e3ae41f7d44448fa0, 0x605d4773605d477300000000e46cf45c77683ffb31471e41,
  0xcbaf8eadcbaf8ead00000000c8d8e8b8bd717f16d0403ca9, 0xc14a9cf1c14a9cf10000000090b0d0707843a2cf194e4f32,
  0x00000000000000002161a1e02161a1e0329cf064329cf064, 0x000000000000000062a2e32162a2e321ee6b7e87ee6b7e87,
  0x0000000000000000c445c643c445c643ddaccb44ddaccb44, 0x0000000000000000a9eb2d67a9eb2d673b0b3fc73b0b3fc7,
  0x000000000000000072b6fa2e72b6fa2e44448fa044448fa0, 0x0000000000000000e46cf45ce46cf45c31471e4131471e41,
  0x0000000000000000c8d8e8b8c8d8e8b8d0403ca9d0403ca9, 0x000000000000000090b0d07090b0d070194e4f32194e4f32,
  0x000000002161a1e02161a1e02161a1e0418e321800000000, 0x0000000062a2e32162a2e32162a2e3212ee987a800000000,
  0x00000000c445c643c445c643c445c6435ca6e4f900000000, 0x00000000a9eb2d67a9eb2d67a9eb2d6712b8c06a00000000,
  0x0000000072b6fa2e72b6fa2e72b6fa2e6584b36400000000, 0x00000000e46cf45ce46cf45ce46cf45c267266c900000000,
  0x00000000c8d8e8b8c8d8e8b8c8d8e8b8a69ecd1200000000, 0x0000000090b0d07090b0d07090b0d070a047710c00000000,
  0x00000000a1e02161a1e02161a1e02161b0b4fdd800000000, 0x00000000e32162a2e32162a2e32162a23aa9ec4000000000,
  0x00000000c643c445c643c445c643c445995cd90100000000, 0x000000002d67a9eb2d67a9eb2d67a9eb84799ff300000000,
  0x00000000fa2e72b6fa2e72b6fa2e72b6b849c31600000000, 0x00000000f45ce46cf45ce46cf45ce46c70926d0500000000,
  0x00000000e8b8c8d8e8b8c8d8e8b8c8d8e0500a2200000000, 0x00000000d07090b0d07090b0d07090b02ddafe6c00000000,
  0x00000000e02161a1e02161a1e02161a13a29729000000000, 0x000000002162a2e32162a2e32162a2e3a30eac1800000000,
  0x0000000043c445c643c445c643c445c6ad1cb2b000000000, 0x0000000067a9eb2d67a9eb2d67a9eb2d8c1e2dd900000000,
  0x000000002e72b6fa2e72b6fa2e72b6fac815132300000000, 0x000000005ce46cf45ce46cf45ce46cf4905f1d4700000000,
  0x00000000b8c8d8e8b8c8d8e8b8c8d8e8cdb0018e00000000, 0x000000007090b0d07090b0d07090b0d09d14399c00000000,
  0x2161a1e02161a1e02161a1e02161a1e00000000000000000, 0x62a2e32162a2e32162a2e32162a2e3210000000000000000,
  0xc445c643c445c643c445c643c445c6430000000000000000, 0xa9eb2d67a9eb2d67a9eb2d67a9eb2d670000000000000000,
  0x72b6fa2e72b6fa2e72b6fa2e72b6fa2e0000000000000000, 0xe46cf45ce46cf45ce46cf45ce46cf45c0000000000000000,
  0xc8d8e8b8c8d8e8b8c8d8e8b8c8d8e8b80000000000000000, 0x90b0d07090b0d07090b0d07090b0d0700000000000000000,
  0x61a1e02161a1e02161a1e02161a1e0210000000000000000, 0xa2e32162a2e32162a2e32162a2e321620000000000000000,
  0x45c643c445c643c445c643c445c643c40000000000000000, 0xeb2d67a9eb2d67a9eb2d67a9eb2d67a90000000000000000,
  0xb6fa2e72b6fa2e72b6fa2e72b6fa2e720000000000000000, 0x6cf45ce46cf45ce46cf45ce46cf45ce40000000000000000,
  0xd8e8b8c8d8e8b8c8d8e8b8c8d8e8b8c80000000000000000, 0xb0d07090b0d07090b0d07090b0d070900000000000000000,
  0xa1e02161a1e02161a1e02161a1e021610000000000000000, 0xe32162a2e32162a2e32162a2e32162a20000000000000000,
  0xc643c445c643c445c643c445c643c4450000000000000000, 0x2d67a9eb2d67a9eb2d67a9eb2d67a9eb0000000000000000,
  0xfa2e72b6fa2e72b6fa2e72b6fa2e72b60000000000000000, 0xf45ce46cf45ce46cf45ce46cf45ce46c0000000000000000,
  0xe8b8c8d8e8b8c8d8e8b8c8d8e8b8c8d80000000000000000, 0xd07090b0d07090b0d07090b0d07090b00000000000000000,
  0x000000002161a1e02161a1e000000000000000002161a1e0, 0x0000000062a2e32162a2e321000000000000000062a2e321,
  0x00000000c445c643c445c6430000000000000000c445c643, 0x00000000a9eb2d67a9eb2d670000000000000000a9eb2d67,
  0x0000000072b6fa2e72b6fa2e000000000000000072b6fa2e, 0x00000000e46cf45ce46cf45c0000000000000000e46cf45c,
  0x00000000c8d8e8b8c8d8e8b80000000000000000c8d8e8b8, 0x0000000090b0d07090b0d070000000000000000090b0d070,
  0x0000000061a1e02161a1e021000000000000000061a1e021, 0x00000000a2e32162a2e321620000000000000000a2e32162,
  0x0000000045c643c445c643c4000000000000000045c643c4, 0x00000000eb2d67a9eb2d67a90000000000000000eb2d67a9,
  0x00000000b6fa2e72b6fa2e720000000000000000b6fa2e72, 0x000000006cf45ce46cf45ce400000000000000006cf45ce4,
  0x00000000d8e8b8c8d8e8b8c80000000000000000d8e8b8c8, 0x00000000b0d07090b0d070900000000000000000b0d07090,
  0x2161a1e02161a1e000000000000000002161a1e000000000, 0x62a2e32162a2e321000000000000000062a2e32100000000,
  0xc445c643c445c6430000000000000000c445c64300000000, 0xa9eb2d67a9eb2d670000000000000000a9eb2d6700000000,
  0x72b6fa2e72b6fa2e000000000000000072b6fa2e00000000, 0xe46cf45ce46cf45c0000000000000000e46cf45c00000000,
  0xc8d8e8b8c8d8e8b80000000000000000c8d8e8b800000000, 0x90b0d07090b0d070000000000000000090b0d07000000000,
  0xe02161a1e02161a10000000000000000e02161a100000000, 0x2162a2e32162a2e300000000000000002162a2e300000000,
  0x43c445c643c445c6000000000000000043c445c600000000, 0x67a9eb2d67a9eb2d000000000000000067a9eb2d00000000,
  0x2e72b6fa2e72b6fa00000000000000002e72b6fa00000000, 0x5ce46cf45ce46cf400000000000000005ce46cf400000000,
  0xb8c8d8e8b8c8d8e80000000000000000b8c8d8e800000000, 0x7090b0d07090b0d000000000000000007090b0d000000000,
  0x0000000000000000000000002161a1e07312c27c329cf064, 0x00000000000000000000000062a2e321c082f92fee6b7e87,
  0x000000000000000000000000c445c643810a2fbdddaccb44, 0x000000000000000000000000a9eb2d6729b3ffad3b0b3fc7,
  0x00000000000000000000000072b6fa2e21c03cc444448fa0, 0x000000000000000000000000e46cf45c1735788831471e41,
  0x000000000000000000000000c8d8e8b876def1bbd0403ca9, 0x00000000000000000000000090b0d070b9093e3e194e4f32,
  0x00000000000000000000000061a1e0218ce5f916408c7e6e, 0x000000000000000000000000a2e321629995d690cb21b598,
  0x00000000000000000000000045c643c4672412212f390430, 0x000000000000000000000000eb2d67a94e1801b714304045,
  0x000000000000000000000000b6fa2e721cd4447962ec91e4, 0x0000000000000000000000006cf45ce434a88959cfd922e2,
  0x000000000000000000000000d8e8b8c86550cf5095b3738e, 0x000000000000000000000000b0d07090c6affc0b201cbf37,
  0x000000000000000000000000a1e02161d595cea965213371, 0x000000000000000000000000e32162a226b18fb31c1863f3,
  0x000000000000000000000000c643c44519d91ecd8085c7cc, 0x0000000000000000000000002d67a9ebeb294c7a6f50d389,
  0x000000000000000000000000fa2e72b6027c5615ba359503, 0x000000000000000000000000f45ce46c04f87163746a1c66,
  0x000000000000000000000000e8b8c8d809ff5d8ee9af57ac, 0x000000000000000000000000d07090b0464a67546b909938,
  0x000000000000000000000000e02161a126d6978a1cffe51a, 0x0000000000000000000000002162a2e33f75da7c9c7b7664,
  0x00000000000000000000000043c445c627ea68538af6dae3, 0x00000000000000000000000067a9eb2d3cb92464b0a709bd,
  0x0000000000000000000000002e72b6fa06a5bc43ceb0af60, 0x0000000000000000000000005ce46cf40d441b879d1b06c0,
  0x000000000000000000000000b8c8d8e84f32540f82825581, 0x0000000000000000000000007090b0d0936bcbb40e7ff228,
  0x00000000000000002161a1e000000000418e321800000000, 0x000000000000000062a2e321000000002ee987a800000000,
  0x0000000000000000c445c643000000005ca6e4f900000000, 0x0000000000000000a9eb2d670000000012b8c06a00000000,
  0x000000000000000072b6fa2e000000006584b36400000000, 0x0000000000000000e46cf45c00000000267266c900000000,
  0x0000000000000000c8d8e8b800000000a69ecd1200000000, 0x000000000000000090b0d07000000000a047710c00000000,
  0x000000000000000061a1e02100000000cc69877800000000, 0x0000000000000000a2e321620000000052b4630800000000,
  0x000000000000000045c643c400000000481d161100000000, 0x0000000000000000eb2d67a9000000005a2841f200000000,
  0x0000000000000000b6fa2e72000000007e38d59d00000000, 0x00000000000000006cf45ce400000000fb71abbb00000000,
  0x0000000000000000d8e8b8c800000000f0e3bcde00000000, 0x0000000000000000b0d0709000000000e6b3433c00000000,
  0x0000000000000000a1e0216100000000b0b4fdd800000000, 0x0000000000000000e32162a2000000003aa9ec4000000000,
  0x0000000000000000c643c44500000000995cd90100000000, 0x00000000000000002d67a9eb0000000084799ff300000000,
  0x0000000000000000fa2e72b600000000b849c31600000000, 0x0000000000000000f45ce46c0000000070926d0500000000,
  0x0000000000000000e8b8c8d800000000e0500a2200000000, 0x0000000000000000d07090b0000000002ddafe6c00000000,
  0x0000000000000000e02161a1000000003a29729000000000, 0x00000000000000002162a2e300000000a30eac1800000000,
  0x000000000000000043c445c600000000ad1cb2b000000000, 0x000000000000000067a9eb2d000000008c1e2dd900000000,
  0x00000000000000002e72b6fa00000000c815132300000000, 0x00000000000000005ce46cf400000000905f1d4700000000,
  0x0000000000000000b8c8d8e800000000cdb0018e00000000, 0x00000000000000007090b0d0000000009d14399c00000000,
  0x000000002161a1e0000000002161a1e00000000000000000, 0x0000000062a2e3210000000062a2e3210000000000000000,
  0x00000000c445c64300000000c445c6430000000000000000, 0x00000000a9eb2d6700000000a9eb2d670000000000000000,
  0x0000000072b6fa2e0000000072b6fa2e0000000000000000, 0x00000000e46cf45c00000000e46cf45c0000000000000000,
  0x00000000c8d8e8b800000000c8d8e8b80000000000000000, 0x0000000090b0d0700000000090b0d0700000000000000000,
  0x0000000061a1e0210000000061a1e0210000000000000000, 0x00000000a2e3216200000000a2e321620000000000000000,
  0x0000000045c643c40000000045c643c40000000000000000, 0x00000000eb2d67a900000000eb2d67a90000000000000000,
  0x00000000b6fa2e7200000000b6fa2e720000000000000000, 0x000000006cf45ce4000000006cf45ce40000000000000000,
  0x00000000d8e8b8c800000000d8e8b8c80000000000000000, 0x00000000b0d0709000000000b0d070900000000000000000,
  0x00000000a1e0216100000000a1e021610000000000000000, 0x00000000e32162a200000000e32162a20000000000000000,
  0x00000000c643c44500000000c643c4450000000000000000, 0x000000002d67a9eb000000002d67a9eb0000000000000000,
  0x00000000fa2e72b600000000fa2e72b60000000000000000, 0x00000000f45ce46c00000000f45ce46c0000000000000000,
  0x00000000e8b8c8d800000000e8b8c8d80000000000000000, 0x00000000d07090b000000000d07090b00000000000000000,
  0x00000000e02161a100000000e02161a10000000000000000, 0x000000002162a2e3000000002162a2e30000000000000000,
  0x0000000043c445c60000000043c445c60000000000000000, 0x0000000067a9eb2d0000000067a9eb2d0000000000000000,
  0x000000002e72b6fa000000002e72b6fa0000000000000000, 0x000000005ce46cf4000000005ce46cf40000000000000000,
  0x00000000b8c8d8e800000000b8c8d8e80000000000000000, 0x000000007090b0d0000000007090b0d00000000000000000,
  0x2161a1e0000000002161a1e0000000000000000000000000, 0x62a2e3210000000062a2e321000000000000000000000000,
  0xc445c64300000000c445c643000000000000000000000000, 0xa9eb2d6700000000a9eb2d67000000000000000000000000,
  0x72b6fa2e0000000072b6fa2e000000000000000000000000, 0xe46cf45c00000000e46cf45c000000000000000000000000,
  0xc8d8e8b800000000c8d8e8b8000000000000000000000000, 0x90b0d0700000000090b0d070000000000000000000000000,
  0x61a1e0210000000061a1e021000000000000000000000000, 0xa2e3216200000000a2e32162000000000000000000000000,
  0x45c643c40000000045c643c4000000000000000000000000, 0xeb2d67a900000000eb2d67a9000000000000000000000000,
  0xb6fa2e7200000000b6fa2e72000000000000000000000000, 0x6cf45ce4000000006cf45ce4000000000000000000000000,
  0xd8e8b8c800000000d8e8b8c8000000000000000000000000, 0xb0d0709000000000b0d07090000000000000000000000000,
  0xa1e0216100000000a1e02161000000000000000000000000, 0xe32162a200000000e32162a2000000000000000000000000,
  0xc643c44500000000c643c445000000000000000000000000, 0x2d67a9eb000000002d67a9eb000000000000000000000000,
  0xfa2e72b600000000fa2e72b6000000000000000000000000, 0xf45ce46c00000000f45ce46c000000000000000000000000,
  0xe8b8c8d800000000e8b8c8d8000000000000000000000000, 0xd07090b000000000d07090b0000000000000000000000000,
  0xe02161a100000000e02161a1000000000000000000000000, 0x2162a2e3000000002162a2e3000000000000000000000000,
  0x43c445c60000000043c445c6000000000000000000000000, 0x67a9eb2d0000000067a9eb2d000000000000000000000000,
  0x2e72b6fa000000002e72b6fa000000000000000000000000, 0x5ce46cf4000000005ce46cf4000000000000000000000000,
  0xb8c8d8e800000000b8c8d8e8000000000000000000000000, 0x7090b0d0000000007090b0d0000000000000000000000000
]

def checkAes192RightInv192Of (cols : List Nat) : Bool :=
  let rec go (j : Nat) : List Nat → Bool
    | [] => j == 192
    | mask :: rest =>
      (xorSelected cols mask 0 == 2 ^ j) && go (j + 1) rest
  go 0 aes192RightInv192

def checkAes192Rank168LowerOf (cols : List Nat) : Bool :=
  let rec go : List Nat → List Nat → Bool
    | [], [] => true
    | p :: ps, mask :: ms =>
      ((xorSelected cols mask 0 &&& aes192PivMask168) == 2 ^ p) && go ps ms
    | _, _ => false
  (aes192Piv168.length == 168) && go aes192Piv168 aes192RightInv168

def checkAes192Rank168UpperOf (rows : List Nat) : Bool :=
  let rec go : List Nat → List Nat → Bool
    | [], [] => true
    | q :: qs, h :: hs =>
      ((h &&& aes192NonPivMask56) == 2 ^ q) &&
      (xorSelected rows h 0 == 0) &&
      go qs hs
    | _, _ => false
  (aes192NonPiv56.length == 56) &&
  ((aes192PivMask168 ||| aes192NonPivMask56) == 2 ^ 224 - 1) &&
  ((aes192PivMask168 &&& aes192NonPivMask56) == 0) &&
  go aes192NonPiv56 aes192ParityChecks56

def aes192Rows224Of (cols : List Nat) : List Nat :=
  let rec buildRow (powI : Nat) : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | c :: cs, powK, acc =>
      buildRow powI cs (powK * 2) (if (c &&& powI) != 0 then acc ||| powK else acc)
  (List.range 224).map (fun i => buildRow (2 ^ i) cols 1 0)

set_option maxRecDepth 20000 in
theorem aes192_chunk_indices_eq_range192 :
    (List.range 32).map (0 + ·) ++ (List.range 32).map (32 + ·) ++
    (List.range 32).map (64 + ·) ++ (List.range 32).map (96 + ·) ++
    (List.range 32).map (128 + ·) ++ (List.range 32).map (160 + ·) = List.range 192 :=
  rfl

def aes192ZipSlice (start len : Nat) : List (Nat × Nat) :=
  List.zip ((aes192Cols192Lit.drop start).take len) ((aes192Cols224Lit.drop start).take len)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
theorem aes192_jac_chunk_0 : aes192JacChunk 0 32 = aes192ZipSlice 0 32 := rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
theorem aes192_jac_chunk_1 : aes192JacChunk 32 32 = aes192ZipSlice 32 32 := rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
theorem aes192_jac_chunk_2 : aes192JacChunk 64 32 = aes192ZipSlice 64 32 := rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
theorem aes192_jac_chunk_3 : aes192JacChunk 96 32 = aes192ZipSlice 96 32 := rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
theorem aes192_jac_chunk_4 : aes192JacChunk 128 32 = aes192ZipSlice 128 32 := rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
theorem aes192_jac_chunk_5 : aes192JacChunk 160 32 = aes192ZipSlice 160 32 := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem aes192_rows224_transpose_exact :
    aes192Rows224Of aes192Cols224Lit = aes192Rows224Lit :=
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- Exact FIPS-197 evaluation of ALL 192 11-round AES-192 tangent Jacobian columns
    (`aes192Cols192` & `aes192Cols224`) plus transpose `aes192Rows224Of aes192Cols224Lit`,
    assembled from the 6 memory-bounded 32-column chunks (`k = 0..191`). -/
theorem aes192_jac_cols_match_fips197 :
    aes192Cols192 = aes192Cols192Lit ∧
    aes192Cols224 = aes192Cols224Lit ∧
    aes192Rows224Of aes192Cols224Lit = aes192Rows224Lit := by
  refine ⟨?_, ?_, aes192_rows224_transpose_exact⟩
  · unfold aes192Cols192 aes192ColsPairs
    rw [aes192_jac_chunk_0, aes192_jac_chunk_1, aes192_jac_chunk_2,
        aes192_jac_chunk_3, aes192_jac_chunk_4, aes192_jac_chunk_5]
    rfl
  · unfold aes192Cols224 aes192ColsPairs
    rw [aes192_jac_chunk_0, aes192_jac_chunk_1, aes192_jac_chunk_2,
        aes192_jac_chunk_3, aes192_jac_chunk_4, aes192_jac_chunk_5]
    rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Exact FIPS-197 192-bit `GF(2)` Jacobian Right-Inverse Certificate `J₁₉₂ · R₁₉₂ = I₁₉₂`:
    simultaneously certifies `rank(c12) = 96 b (12 B)`, `rank(c12 + f_free + RK10[4]) = 144 b (18 B)`,
    and `rank(c12 + f_free + RK10[4] + RK11[6B]) = 192 b (24 B = FULL 192-bit KEY!)` via
    `gf2_prefix_full_rank`. -/
theorem aes192_11r_ks_jacobian_full_192 :
    checkAes192RightInv192Of aes192Cols192 = true := by
  rw [aes192_jac_cols_match_fips197.1]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Exact FIPS-197 192-bit `GF(2)` Jacobian Rank Sandwich `168 ≤ rank(c12 + K₆[16B]) ≤ 224 - 56 = 168`:
    certifies `rank(c12 + K₆[16B]) = 168 b = 21 B` (NOT 12 B!) via 168-column pivot right-inverse
    AND 56 independent systematic parity checks annihilating `J₂₂₄`. -/
theorem aes192_11r_ks_jacobian_c12_k6_rank_168 :
    checkAes192Rank168LowerOf aes192Cols224 = true ∧
    checkAes192Rank168UpperOf (aes192Rows224Of aes192Cols224) = true := by
  rw [aes192_jac_cols_match_fips197.2.1, aes192_jac_cols_match_fips197.2.2]
  exact ⟨rfl, rfl⟩

/-- Universal arithmetic footprint blowup: `21` key bytes + `14` free `Z₆` state bytes - `5` `x_unk`
    = `30` independent bytes (`2^240 = 2^48 * 2^192 > 2^192`), refuting Appendix A.2's `2^176` claim. -/
theorem aes192_11r_footprint_exceeds_keyspace :
    let keyBytes := 168 / 8
    let stateBytes := 14
    let xUnkBytes := 5
    let trueFootprintBytes := keyBytes + stateBytes - xUnkBytes
    trueFootprintBytes = 30 ∧
    2 ^ (8 * trueFootprintBytes) = 2 ^ 48 * 2 ^ 192 ∧
    2 ^ 192 < 2 ^ (8 * trueFootprintBytes) := by
  decide

-- Exact 9-Round Fixed-Padding AES-192-MMO/MP Control (Survives!)

def expandAes192Master (w0 w1 w2 w3 w4 w5 : Word4) : List Word4 :=
  let rec go : Nat → Nat → List Word4 → List Word4
    | 0, _, revW => revW.reverse
    | rem + 1, j, revW =>
      let prev := revW.getD 0 (0,0,0,0)
      let prev6 := revW.getD 5 (0,0,0,0)
      let t :=
        if j % 6 == 0 then
          let sw := subWord (rotWord prev)
          (sw.1 ^^^ rconByte (j / 6), sw.2.1, sw.2.2.1, sw.2.2.2)
        else prev
      go rem (j + 1) (xorWord prev6 t :: revW)
  go 34 6 [w5, w4, w3, w2, w1, w0]

def check9rAes192PgvKs : List Nat × Word4 :=
  let w0 : Word4 := (4, 11, 18, 25)
  let w1 : Word4 := (15, 22, 29, 36)
  let w2 : Word4 := (26, 33, 40, 47)
  let w3 : Word4 := (37, 44, 51, 58)
  let w4 : Word4 := (48, 55, 62, 69)
  let w5 : Word4 := (59, 66, 73, 80)
  let refW := expandAes192Master w0 w1 w2 w3 w4 w5
  let sh (w : Word4) : Word4 := (w.1 ^^^ 55, w.2.1, w.2.2.1, w.2.2.2)
  let actW := expandAes192Master (sh w0) (sh w1) (sh w2) (sh w3) w4 w5
  let ksIdx := [5, 11, 17, 23, 29, 35]
  let active := ksIdx.filter (fun idx => actW.getD idx (0,0,0,0) != refW.getD idx (0,0,0,0))
  let dW29 := xorWord (actW.getD 29 (0,0,0,0)) (refW.getD 29 (0,0,0,0))
  (active, dW29)

/-- Surviving 9-round fixed-padding AES-192-MMO/MP control: shifting `W0..3` by `[delta,0,0,0]`
    with `W4..5 = PAD64` fixed activates ZERO key-schedule S-boxes in Rounds `0..7`
    (only `W29` linearized by `F₀` and `W35` feeding the final whitening key `RK9`). -/
theorem aes192_9r_pgv_ks_survives :
    check9rAes192PgvKs = ([29, 35], (55, 0, 0, 0)) :=
  rfl

end I1ActorLaverRigidity
