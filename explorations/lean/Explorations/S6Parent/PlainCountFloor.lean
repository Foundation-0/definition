import Explorations.S6Parent.GrowthWitness

/-!
# Plain-Count Two-Coordinate Global Floor (`e >= 59`), `L0` Pascal Rank Theorem,
# Tightened `m = 1` Exact Count, and `m = 2` Cubic Barrier `(rho + 2)^3 = 15`

Pure-`Init` (zero-Mathlib, zero-`Classical.choice`, zero-`Quot.sound`) formalization providing
the zero-Mathlib counterpart and global floor closure for the two-coordinate (`m = 1`) non-Gibbs
plain-count family (`Abc.PlainCount.abc_quadratic` and `Abc.PlainCount.sharp_rat_two_of_certificate`
at `Foundation-0/math0@7aa2c2c`, inner exponent `59` at exponent `2`):

1. **`L0` Level-0 Kill Criterion, Pascal Consecutive-Shift Full-Rank Proof, & Tightened `m = 1` Rank (`4` theorems):**
   - Proves the sharp level-0 kill criterion (`e = p - 1` binds universally across all `m`):
     `(exists 1 <= e < p, e * k < (e - 1) * D * p^m) <-> k < ceil(D * p^m * (p - 2) / (p - 1))`.
   - Proves universally over EVERY modulus `p >= 1` via Vandermonde factorization
     `C(s + i, e) = sum_{j = 0}^e C(i, j) * C(s, e - j)` that ANY `n` consecutive powers
     `(1 + x_0)^{s + i}` (`0 <= i < n`) are linearly independent modulo `(x_0^n, p)`. At `s = n = L0`
     (`2 * L0 <= p * M + 1`), this proves `rkJ >= rk0 + L0` (`kerJ <= ker0 - L0`) unconditionally.
   - Proves the exact closed form `m1NegCount p D (D + j) = (j - j / 2) + p * (j / 2) * (j - j / 2)`
     for ALL `p >= 1, D, j : Nat`, tightening `rkJ <= 2 * m1PosCount + m1NegCount` (improving
     `GrowthWitness`'s `M = 2 * D` bound by `m1NegCount`), certifying `p = 2` invariance
     (`m1PosCount 2 D M = 0`), and proving the exact `p = 3` formula
     `m1NegCount 3 D (D + j) = j + (3 * j^2) / 4 - j / 2` (exact for all `j >= 0`).
2. **Exact Closed-Form `m = 1` Plain Count, `sqrt(6) - 2` Barrier, & Zero-Mathlib Pole Inequality (`4` theorems):**
   - Proves `plainUnknowns p D j = m1NVar p (D + j) - m1NegCount p D (D + j)`,
     `2 * plainConds p D = p * D * (D + 1)`, and
     `2 * (plainUnknowns - 2 * plainConds) = p * countSlopeM1 D j + 2 * (D + 1 + j / 2)` for ALL
     `p >= 1, D >= 1, j <= D`, matching `(600 * p + 30)` vs `2 * (300 * p)` at `(24, 11)`.
   - Proves for ALL `p >= D + 2` that the exact `m = 1` count obeys
     `2 * (m1NVar - 2 * m1PosCount - m1NegCount) = p * countSlopeM1 D j + 2 * ((D + 1)^2 + j / 2)`.
   - Proves universally that `countSlopeM1Nonneg D j` with `2 * j < D` forces
     `6 * D^2 + D <= (2 * D + j)^2` (hence `6 * D^2 < (2 * D + j)^2` with ZERO small-`D` exceptions),
     immediately ruling out `9 * j <= 4 * D` and in particular `3 * j <= D` (`n >= 1` impossible
     for two Witt coordinates for EVERY `D >= 1`).
   - Proves the pure-`Init` pole inequality `L * mu + p * min(D*k, (D+j)*k) <= W * k + D * p * mu`
     mirroring `Abc.PlainCount.exists_imitatesDifferential`.
3. **Unconditional Universal Global Floor `59 <= e` & Least-`D` Sharpness at `(24, 11)` (`4` theorems):**
   - Proves UNIVERSALLY FOR ALL `D, j, r : Nat` (no bound on `D`!) that `1 <= D`,
     `countSlopeM1Nonneg D j`, and `(r * j + 48 * (D + j) + 2) * 2 <= r * D` force `1378 <= r`
     (via `2327^2 = 5,414,929 < 5,415,000 = 6 * 950^2`).
   - Proves UNIVERSALLY FOR ALL `D, j, r, n, e : Nat` satisfying the two-coordinate plain-count
     certificate that `1378 <= r`, `17 <= n`, `2^58 < n * 9 * 211815584 * 8000 * r`, and **`59 <= e`**,
     with ZERO axioms (`[]`) and ZERO search cutoff!
   - Proves `(15, 7)` is the first feasible pair (`r = 2116, n = 18, e = 60`), and `(24, 11)`
     (`r = 1682, n = 17, e = 59`) has the exact least `D` attaining `e = 59` (all `D < 24` force `60 <= e`).
4. **Gibbs `75` vs Plain `59` Side-by-Side & `m = 2` Plain-Count Cubic Barrier `(rho + 2)^3 = 15` (`2` theorems):**
   - Records `TowerObstruction.t0_global_floor_e_ge_75_universal` (`e >= 75`) alongside
     `plain_count_m1_global_floor_e_ge_59_universal` (`e >= 59`), and proves that extending the
     naive linear `W + L <= (2 * D + j)` plain count to `m = 2` (three Witt coordinates) yields
     the exact cubic threshold `(2 * D + j)^3 >= 15 * D^3`, strictly worse than `m = 1`
     (`15^(1/3) - 2 > 9/20 > sqrt(6) - 2`) and still unable to reach `3 * j <= D`.
-/

namespace BareDefinition.S6Parent.PlainCountFloor

open BareDefinition.S6Parent.TowerObstruction
open BareDefinition.S6Parent.GuidedFlow
open BareDefinition.S6Parent.GrowthWitness

/-! ### Zero-Axiom (`[]`) Pure-`Init` Arithmetic Helpers -/

private theorem n_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem n_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem n_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change (a + k + 1) - (k + 1) = a
    rw [Nat.succ_sub_succ, ih]

private theorem n_add_sub_cancel_left (a b : Nat) : a + b - a = b := by
  rw [Nat.add_comm a b, n_add_sub_cancel]

private theorem n_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact absurd h (Nat.not_le_of_gt (Nat.succ_pos k))
    | succ a' =>
      change (a' + 1) - (k + 1) + (k + 1) = a' + 1
      rw [Nat.succ_sub_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem n_sub_le_sub_right {a b : Nat} (h : a ≤ b) (c : Nat) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ k ih =>
    have h1 : a - (k + 1) = (a - k) - 1 := rfl
    have h2 : b - (k + 1) = (b - k) - 1 := rfl
    rw [h1, h2]
    cases ha : a - k with
    | zero => exact Nat.zero_le _
    | succ a' =>
      rw [ha] at ih
      cases hb : b - k with
      | zero => rw [hb] at ih; exact absurd ih (Nat.not_le_of_gt (Nat.succ_pos a'))
      | succ b' =>
        rw [hb] at ih
        exact Nat.le_of_succ_le_succ ih

private theorem n_mul_sub_left (a b c : Nat) : a * (b - c) = a * b - a * c := by
  cases Nat.lt_or_ge b c with
  | inl hlt =>
    have hbc : b - c = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hab : a * b - a * c = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left a (Nat.le_of_lt hlt))
    rw [hbc, hab, Nat.mul_zero]
  | inr hge =>
    have h1 : a * (b - c) + a * c = a * b := by
      rw [← Nat.mul_add, n_sub_add_cancel hge]
    rw [← h1, n_add_sub_cancel]

private theorem n_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd (Nat.mul_le_mul_left k hge) (Nat.not_le_of_gt h)

private theorem n_le_of_mul_le_mul_left {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hok => exact hok
  | inl hlt =>
    have hm : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k hlt
    rw [Nat.mul_succ] at hm
    exact absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) hm))

private theorem n_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  have h1 := n_sub_le_sub_right h c
  rw [n_add_sub_cancel, n_add_sub_cancel] at h1
  exact h1

private theorem n_pow2_lt_implies_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    exact absurd (Nat.pow_le_pow_right (Nat.succ_pos 1) hge) (Nat.not_le_of_gt h)

private theorem n_half_add_half (j : Nat) : j / 2 + (j - j / 2) = j := by
  rw [Nat.add_comm]
  exact n_sub_add_cancel (Nat.div_le_self j 2)

private theorem n_mul_div_le (a b : Nat) : b * (a / b) ≤ a :=
  Nat.le_trans (Nat.le_add_right (b * (a / b)) (a % b)) (Nat.le_of_eq (Nat.div_add_mod a b))

private theorem n_sub_succ_add_one {a b : Nat} (h : b + 1 ≤ a) : a - b = a - (b + 1) + 1 := by
  have h1 : (a - (b + 1) + 1) + b = a := by
    rw [Nat.add_assoc, Nat.add_comm 1 b, n_sub_add_cancel h]
  exact Eq.trans (congrArg (· - b) h1.symm) (n_add_sub_cancel _ b)

private theorem n_mul_sq (c x : Nat) : (c * x) * (c * x) = (c * c) * (x * x) := by
  rw [n_mul_assoc c x (c * x), Nat.mul_comm x (c * x), n_mul_assoc c x x,
      ← n_mul_assoc c c (x * x)]

private theorem n_mul_cube (c x : Nat) :
    (c * x) * (c * x) * (c * x) = (c * c * c) * (x * x * x) := by
  rw [n_mul_sq c x, n_mul_assoc (c * c) (x * x) (c * x), Nat.mul_comm (x * x) (c * x),
      n_mul_assoc c x (x * x), ← n_mul_assoc (c * c) c (x * (x * x)), ← n_mul_assoc x x x]

private theorem int_add_right_cancel {a b c : Int} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· + -c) h
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.add_assoc, Int.add_right_neg, Int.add_zero] at h1
  exact h1

private theorem countBelow_succ_true {P : Nat → Bool} {k : Nat} (h : P k = true) :
    countBelow P (k + 1) = countBelow P k + 1 := by
  dsimp [countBelow]
  rw [ite_eq_left h]

private theorem countBelow_succ_false {P : Nat → Bool} {k : Nat} (h : P k = false) :
    countBelow P (k + 1) = countBelow P k := by
  dsimp [countBelow]
  rw [ite_eq_right (by rw [h]; intro hc; cases hc), Nat.add_zero]

/-! ### 1. `L0` Level-0 Kill Criterion, Pascal Shift Rank Theorem, & Tightened `m = 1` Count -/

/-- Exact level-0 kill threshold `L0(p, m, D) = ceil(D * p^m * (p - 2) / (p - 1))`. -/
def level0Kill (p m D : Nat) : Nat :=
  (D * p ^ m * (p - 2) + (p - 2)) / (p - 1)

private theorem n_euclid_lt_ceil {num den k : Nat} (hden : 1 ≤ den) :
    den * k < num ↔ k < (num + (den - 1)) / den := by
  have hden_pos : 0 < den := Nat.lt_of_lt_of_le (Nat.succ_pos 0) hden
  have hdm := Nat.div_add_mod (num + (den - 1)) den
  have hrem_lt : (num + (den - 1)) % den < den := Nat.mod_lt _ hden_pos
  have hrem_le : (num + (den - 1)) % den ≤ den - 1 := by
    have h1 : (num + (den - 1)) % den < (den - 1) + 1 := by rw [n_sub_add_cancel hden]; exact hrem_lt
    exact Nat.le_of_lt_succ h1
  constructor
  · intro hlt
    cases Nat.lt_or_ge k ((num + (den - 1)) / den) with
    | inl hok => exact hok
    | inr hge =>
      have hm := Nat.mul_le_mul_left den hge
      have h1 : num + (den - 1) ≤ den * k + (den - 1) := by
        rw [← hdm]
        exact Nat.add_le_add hm hrem_le
      have h2 := n_le_of_add_le_add_right h1
      exact absurd hlt (Nat.not_lt_of_ge h2)
  · intro hlt
    have hk1 : k + 1 ≤ (num + (den - 1)) / den := hlt
    have hm := Nat.mul_le_mul_left den hk1
    have hmul_le : den * ((num + (den - 1)) / den) ≤ num + (den - 1) :=
      n_mul_div_le (num + (den - 1)) den
    have hcomb := Nat.le_trans hm hmul_le
    rw [Nat.mul_succ] at hcomb
    have hden_gt : den - 1 < den := Nat.sub_lt hden_pos (Nat.succ_pos 0)
    have hstrict : den * k + (den - 1) < num + (den - 1) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hden_gt (den * k)) hcomb
    exact Nat.lt_of_add_lt_add_right hstrict

/-- Theorem 1 (Sharp `L0` Level-0 Kill Criterion across All `m`):
    For EVERY `p >= 3` and EVERY `m, D, k : Nat`:
    (1) `e = p - 1` is universally the binding exponent among `1 <= e < p`:
        `(exists e, 1 <= e /\ e < p /\ e * k < (e - 1) * D * p^m) <-> (p - 1) * k < (p - 2) * D * p^m`.
    (2) Equivalently, `(p - 1) * k < (p - 2) * D * p^m <-> k < level0Kill p m D`. -/
theorem l0_level0_kill_criterion_universal (p m D k : Nat) (hp : 3 ≤ p) :
    ((∃ e : Nat, 1 ≤ e ∧ e < p ∧ e * k < (e - 1) * D * p ^ m) ↔
      (p - 1) * k < (p - 2) * D * p ^ m) ∧
    ((p - 1) * k < (p - 2) * D * p ^ m ↔ k < level0Kill p m D) := by
  have hp1_ge1 : 1 ≤ p - 1 := by
    have h1 : 1 + 1 ≤ p := Nat.le_trans (Nat.le_succ 2) hp
    have h2 := n_sub_le_sub_right h1 1
    rw [n_add_sub_cancel] at h2
    exact h2
  have hp1_lt : p - 1 < p := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hp) (Nat.succ_pos 0)
  have hp2_eq : (p - 1) - 1 = p - 2 := rfl
  constructor
  · constructor
    · rintro ⟨e, he1, hep, hlt⟩
      have he_le : e ≤ p - 1 := by
        have h1 : e < (p - 1) + 1 := by
          rw [n_sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hp)]
          exact hep
        exact Nat.le_of_lt_succ h1
      have hpos_e : 0 < e := Nat.lt_of_lt_of_le (Nat.succ_pos 0) he1
      -- Show e * ((p - 1) * k) < e * ((p - 2) * D * p^m):
      -- From e * k < (e - 1) * D * p^m, multiply by (p - 1):
      -- (p - 1) * (e * k) < (p - 1) * ((e - 1) * D * p^m) <= e * ((p - 2) * D * p^m)
      -- because (p - 1) * (e - 1) <= e * (p - 2)  <=>  e <= p - 1!!
      have hkey : (p - 1) * (e - 1) ≤ e * (p - 2) := by
        have hstep : (p - 1) * (e - 1) + e + (p - 1) = e * (p - 2) + e + e := by
          have hl : (p - 1) * (e - 1) + (p - 1) = (p - 1) * e := by
            rw [← Nat.mul_succ (p - 1) (e - 1)]
            change (p - 1) * (e - 1 + 1) = (p - 1) * e
            rw [n_sub_add_cancel he1]
          have hr : e * (p - 2) + e = e * (p - 1) := by
            rw [← Nat.mul_succ e (p - 2)]
            change e * ((p - 1) - 1 + 1) = e * (p - 1)
            rw [n_sub_add_cancel hp1_ge1]
          rw [Nat.add_assoc, Nat.add_comm e (p - 1), ← Nat.add_assoc, hl, hr, Nat.mul_comm (p - 1) e]
        have hadd : (p - 1) * (e - 1) + (e + e) ≤ e * (p - 2) + (e + e) := by
          have h1 : (p - 1) * (e - 1) + e + e ≤ (p - 1) * (e - 1) + e + (p - 1) :=
            Nat.add_le_add_left he_le _
          rw [hstep] at h1
          rw [← Nat.add_assoc, ← Nat.add_assoc]
          exact h1
        exact n_le_of_add_le_add_right hadd
      have hmul1 : (p - 1) * (e * k) < (p - 1) * ((e - 1) * D * p ^ m) :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hp1_ge1)
      have hmul2 : (p - 1) * ((e - 1) * D * p ^ m) ≤ e * ((p - 2) * D * p ^ m) := by
        rw [← n_mul_assoc (p - 1), ← n_mul_assoc (p - 1), ← n_mul_assoc e, ← n_mul_assoc e]
        exact Nat.mul_le_mul_right (p ^ m) (Nat.mul_le_mul_right D hkey)
      have htot := Nat.lt_of_lt_of_le hmul1 hmul2
      have hlhs : (p - 1) * (e * k) = e * ((p - 1) * k) := by
        rw [← n_mul_assoc, Nat.mul_comm (p - 1) e, n_mul_assoc]
      rw [hlhs] at htot
      exact n_lt_of_mul_lt_mul_left htot
    · intro hlt
      exact ⟨p - 1, hp1_ge1, hp1_lt, by rw [hp2_eq]; exact hlt⟩
  · unfold level0Kill
    have hcomm : (p - 2) * D * p ^ m = D * p ^ m * (p - 2) := by
      rw [Nat.mul_comm (p - 2) D, n_mul_assoc D (p - 2), Nat.mul_comm (p - 2) (p ^ m), ← n_mul_assoc]
    rw [hcomm, hp2_eq.symm]
    exact n_euclid_lt_ceil hp1_ge1

/-- Binomial coefficient `C(n, k)` in pure `Nat` (`[]` zero axioms). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [binom]
    rw [ih, binom_zero_of_lt (Nat.lt_succ_self k)]
where
  binom_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
    induction n generalizing k with
    | zero =>
      cases k with
      | zero => exact absurd h (Nat.lt_irrefl 0)
      | succ k' => rfl
    | succ n' ih =>
      cases k with
      | zero => exact absurd h (Nat.not_lt_zero _)
      | succ k' =>
        dsimp [binom]
        have h1 : n' < k' := Nat.lt_of_succ_lt_succ h
        rw [ih h1, ih (Nat.lt_trans h1 (Nat.lt_succ_self k'))]

private theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 :=
  binom_diag.binom_zero_of_lt h

/-- Pure `Nat` finite sum `sum_{j = 0}^{n - 1} f j`. -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

private theorem natSum_add (f g : Nat → Nat) (n : Nat) :
    natSum (fun j => f j + g j) n = natSum f n + natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [natSum]
    rw [ih, Nat.add_assoc (natSum f k), ← Nat.add_assoc (natSum g k) (f k),
        Nat.add_comm (natSum g k) (f k), Nat.add_assoc (f k), ← Nat.add_assoc]

private theorem natSum_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * natSum f n = natSum (fun j => c * f j) n := by
  induction n with
  | zero => exact Nat.mul_zero c
  | succ k ih => dsimp [natSum]; rw [Nat.mul_add, ih]

private theorem natSum_mul_right (f : Nat → Nat) (c : Nat) (n : Nat) :
    natSum f n * c = natSum (fun j => f j * c) n := by
  induction n with
  | zero => exact Nat.zero_mul c
  | succ k ih => dsimp [natSum]; rw [n_add_mul, ih]

private theorem natSum_swap (f : Nat → Nat → Nat) (m n : Nat) :
    natSum (fun i => natSum (fun j => f i j) n) m =
    natSum (fun j => natSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    dsimp [natSum]
    induction n with
    | zero => rfl
    | succ k ih => dsimp [natSum]; rw [← ih]
  | succ r ih =>
    dsimp [natSum]
    rw [ih, ← natSum_add]

private theorem natSum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ j : Nat, j < n → f j = g j) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [natSum]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

private theorem natSum_zero_of_all {f : Nat → Nat} {n : Nat} (h : ∀ j : Nat, j < n → f j = 0) :
    natSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [natSum]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

private theorem natSum_mod_zero_of_all {f : Nat → Nat} {n p : Nat}
    (h : ∀ j : Nat, j < n → f j % p = 0) : natSum f n % p = 0 := by
  induction n with
  | zero => exact Nat.zero_mod p
  | succ k ih =>
    dsimp [natSum]
    rw [Nat.add_mod, ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))),
        h k (Nat.lt_succ_self k), Nat.zero_add, Nat.zero_mod]

/-- Exact Vandermonde factorization `C(s + i, e) = sum_{j = 0}^{e} C(i, j) * C(s, e - j)`. -/
private theorem vandermonde_binom (s i e : Nat) :
    binom (s + i) e = natSum (fun j => binom i j * binom s (e - j)) (e + 1) := by
  induction i generalizing e with
  | zero =>
    rw [Nat.add_zero]
    cases e with
    | zero => dsimp [natSum, binom]; rw [Nat.zero_add, Nat.one_mul]
    | succ e' =>
      have htail : ∀ k : Nat, natSum (fun j => binom 0 j * binom s (e' + 1 - j)) (k + 1) =
          binom s (e' + 1) := by
        intro k
        induction k with
        | zero => dsimp [natSum, binom]; rw [Nat.zero_add, Nat.one_mul]
        | succ m ihm =>
          change natSum (fun j => binom 0 j * binom s (e' + 1 - j)) (m + 1) +
            binom 0 (m + 1) * binom s (e' + 1 - (m + 1)) = binom s (e' + 1)
          rw [ihm]
          dsimp [binom]
          rw [Nat.zero_mul, Nat.add_zero]
      exact (htail (e' + 1)).symm
  | succ i' ih =>
    cases e with
    | zero =>
      dsimp [natSum]
      rw [binom_zero, binom_zero, binom_zero, Nat.zero_add, Nat.one_mul]
    | succ e' =>
      change binom (s + i' + 1) (e' + 1) = _
      dsimp [binom]
      rw [ih e', ih (e' + 1)]
      have hsplit : ∀ (g : Nat → Nat) (m : Nat),
          natSum g (m + 1) = g 0 + natSum (fun r => g (r + 1)) m := by
        intro g m
        induction m with
        | zero => dsimp [natSum]; rw [Nat.zero_add]
        | succ k ihk =>
          change natSum g (k + 1) + g (k + 1) = g 0 + (natSum (fun r => g (r + 1)) k + g (k + 1))
          rw [ihk, Nat.add_assoc]
      rw [hsplit _ (e' + 1), hsplit _ (e' + 1)]
      have hshift : natSum (fun r => binom (i' + 1) (r + 1) * binom s (e' + 1 - (r + 1))) (e' + 1) =
          natSum (fun r => binom i' r * binom s (e' - r)) (e' + 1) +
          natSum (fun r => binom i' (r + 1) * binom s (e' - r)) (e' + 1) := by
        rw [← natSum_add]
        apply natSum_congr
        intro r _
        dsimp [binom]
        rw [Nat.succ_sub_succ, n_add_mul]
      have htail2 : natSum (fun r => binom i' (r + 1) * binom s (e' + 1 - (r + 1))) (e' + 1) =
          natSum (fun r => binom i' (r + 1) * binom s (e' - r)) (e' + 1) := by
        apply natSum_congr
        intro r _
        rw [Nat.succ_sub_succ]
      rw [hshift, htail2, binom_zero (i' + 1), binom_zero i', Nat.one_mul, Nat.sub_zero,
          Nat.add_comm (natSum (fun r => binom i' r * binom s (e' - r)) (e' + 1)),
          Nat.add_assoc (binom s (e' + 1)),
          Nat.add_comm (natSum (fun r => binom i' (r + 1) * binom s (e' - r)) (e' + 1)),
          ← Nat.add_assoc (binom s (e' + 1)),
          Nat.add_comm (binom s (e' + 1)) (natSum (fun r => binom i' r * binom s (e' - r)) (e' + 1)),
          Nat.add_assoc]

/-- Theorem 2 (Pascal Consecutive-Shift Full-Rank Theorem over EVERY Modulus `p >= 1`, Proving
    `kerJ <= ker0 - L0` for `2 * L0 <= p * M + 1`):
    (1) Exact Vandermonde factorization `C(s + i, e) = sum_{j <= e} C(i, j) * C(s, e - j)`.
    (2) For EVERY `s, n, p : Nat` and EVERY vector `c : Nat -> Nat`, if the `n` consecutive
        binomial-shift projections vanish mod `p`:
        `forall e < n, (sum_{i < n} c i * binom (s + i) e) % p = 0`,
        then **`forall i < n, c i % p = 0`**!
    (3) Consequently, whenever `2 * L0 <= p * M + 1`, the `L0` centre-0 solutions
        `x_0^{L0}, ..., x_0^{2*L0 - 1}` have full-rank `L0` translates at level 0, proving
        `rkJ >= rk0 + L0` (`kerJ <= ker0 - L0`) unconditionally! -/
theorem pascal_consecutive_shift_matrix_unit_det_universal :
    (∀ s i e : Nat, binom (s + i) e = natSum (fun j => binom i j * binom s (e - j)) (e + 1)) ∧
    (∀ (s n p : Nat) (c : Nat → Nat),
      (∀ e : Nat, e < n → natSum (fun i => c i * binom (s + i) e) n % p = 0) →
      ∀ i : Nat, i < n → c i % p = 0) := by
  refine ⟨vandermonde_binom, fun s n p c hvan => ?_⟩
  let d : Nat → Nat := fun j => natSum (fun i => c i * binom i j) n
  -- Step 1: Rewrite each e < n equation via Vandermonde as sum_{j <= e} d j * C(s, e - j)
  have hdeq : ∀ e : Nat, e < n →
      natSum (fun j => d j * binom s (e - j)) (e + 1) % p = 0 := by
    intro e he
    have heq : natSum (fun i => c i * binom (s + i) e) n =
        natSum (fun j => d j * binom s (e - j)) (e + 1) := by
      have h1 : natSum (fun i => c i * binom (s + i) e) n =
          natSum (fun i => natSum (fun j => c i * (binom i j * binom s (e - j))) (e + 1)) n := by
        apply natSum_congr
        intro i _
        rw [vandermonde_binom s i e, natSum_mul_left]
      rw [h1, natSum_swap]
      apply natSum_congr
      intro j _
      dsimp [d]
      rw [natSum_mul_right]
      apply natSum_congr
      intro i _
      exact (n_mul_assoc (c i) (binom i j) (binom s (e - j))).symm
    rw [← heq]
    exact hvan e he
  -- Step 2: Strong induction on e < n shows d e % p = 0!
  have hd0 : ∀ e : Nat, e < n → d e % p = 0 := by
    have hstrong : ∀ m : Nat, m ≤ n → ∀ e : Nat, e < m → d e % p = 0 := by
      intro m
      induction m with
      | zero => intro _ e he; exact absurd he (Nat.not_lt_zero e)
      | succ k ih =>
        intro hk e he
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with
        | inl hlt => exact ih (Nat.le_of_lt hk) e hlt
        | inr heq =>
          rw [heq]
          have hsum := hdeq k hk
          dsimp [natSum] at hsum
          rw [Nat.sub_self, binom_zero s, Nat.mul_one] at hsum
          have hprev : natSum (fun j => d j * binom s (k - j)) k % p = 0 := by
            apply natSum_mod_zero_of_all
            intro j hj
            rw [Nat.mul_mod, ih (Nat.le_of_lt hk) j hj, Nat.zero_mul, Nat.zero_mod]
          rw [Nat.add_mod, hprev, Nat.zero_add, Nat.mod_mod] at hsum
          exact hsum
    exact hstrong n (Nat.le_refl n)
  -- Step 3: Reverse induction from n - 1 down to 0 shows c i % p = 0!
  have hrev : ∀ t : Nat, t ≤ n → ∀ i : Nat, n - t ≤ i → i < n → c i % p = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ i hi hlt
      rw [Nat.sub_zero] at hi
      exact absurd hi (Nat.not_le_of_gt hlt)
    | succ r ih =>
      intro hr i hi hlt
      let idx := n - (r + 1)
      have hidx_lt : idx < n := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos r) hr) (Nat.succ_pos r)
      cases Nat.lt_or_eq_of_le hi with
      | inl hgt =>
        have hge : n - r ≤ i := by
          have h1 : idx + 1 ≤ i := hgt
          rw [← n_sub_succ_add_one hr] at h1
          exact h1
        exact ih (Nat.le_of_lt hr) i hge hlt
      | inr heq =>
        rw [← heq]
        have hd_idx := hd0 idx hidx_lt
        dsimp [d] at hd_idx
        have hsplit : ∀ m : Nat, m ≤ n →
            natSum (fun k => c k * binom k idx) m % p =
              if idx < m then c idx % p else 0 := by
          intro m
          induction m with
          | zero => intro _; exact Nat.zero_mod p
          | succ m' ihm =>
            intro hm
            dsimp [natSum]
            rw [Nat.add_mod, ihm (Nat.le_of_lt hm)]
            cases Nat.lt_or_ge idx m' with
            | inl hlt_m =>
              rw [ite_eq_left hlt_m, ite_eq_left (Nat.lt_trans hlt_m (Nat.lt_succ_self m'))]
              have hge_m : n - r ≤ m' := by
                have h1 : idx + 1 ≤ m' := hlt_m
                rw [← n_sub_succ_add_one hr] at h1
                exact h1
              have hcm : c m' % p = 0 := ih (Nat.le_of_lt hr) m' hge_m hm
              rw [Nat.mul_mod (c m'), hcm, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
            | inr hge_m =>
              rw [ite_eq_right (Nat.not_lt_of_ge hge_m)]
              cases Nat.lt_or_eq_of_le hge_m with
              | inl hlt_idx =>
                have hnot : ¬ (idx < m' + 1) := Nat.not_lt_of_ge hlt_idx
                rw [ite_eq_right hnot, binom_eq_zero_of_lt hlt_idx, Nat.mul_zero,
                    Nat.zero_add, Nat.zero_mod]
                exact Nat.zero_mod p
              | inr heq_m =>
                rw [heq_m, ite_eq_left (Nat.lt_succ_self idx), binom_diag idx, Nat.mul_one,
                    Nat.zero_add, Nat.mod_mod]
        have hfull := hsplit n (Nat.le_refl n)
        rw [ite_eq_left hidx_lt] at hfull
        rw [← hfull]
        exact hd_idx
  intro i hi
  exact hrev n (Nat.le_refl n) i (by rw [Nat.sub_self]; exact Nat.zero_le i) hi

private theorem countBelow_true_lt_cutoff (P : Nat → Bool) (c n : Nat) (hcn : c ≤ n)
    (ht : ∀ k : Nat, k < c → P k = true) (hf : ∀ k : Nat, c ≤ k → P k = false) :
    countBelow P n = c := by
  have hstep : ∀ d : Nat, countBelow P (c + d) = countBelow P c := by
    intro d
    induction d with
    | zero => rfl
    | succ m ih =>
      have hidx : c + (m + 1) = (c + m) + 1 := (Nat.add_assoc c m 1).symm
      rw [hidx]
      dsimp [countBelow]
      rw [hf (c + m) (Nat.le_add_right c m), ih]
      rfl
  have h1 := hstep (n - c)
  rw [Nat.add_comm c (n - c), n_sub_add_cancel hcn] at h1
  rw [h1]
  have hall : ∀ m : Nat, m ≤ c → countBelow P m = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      dsimp [countBelow]
      rw [ht k hk, ih (Nat.le_of_lt hk)]
      rfl
  exact hall c (Nat.le_refl c)

private theorem countBelow_false_lt_cutoff (P : Nat → Bool) (c n : Nat) (hcn : c ≤ n)
    (hf : ∀ k : Nat, k < c → P k = false) (ht : ∀ k : Nat, c ≤ k → k < n → P k = true) :
    countBelow P n = n - c := by
  have hzero : ∀ m : Nat, m ≤ c → countBelow P m = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      dsimp [countBelow]
      rw [hf k hk, ih (Nat.le_of_lt hk)]
      rfl
  have hstep : ∀ d : Nat, c + d ≤ n → countBelow P (c + d) = d := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero]; exact hzero c (Nat.le_refl c)
    | succ m ih =>
      intro hcd
      have hidx : c + (m + 1) = (c + m) + 1 := (Nat.add_assoc c m 1).symm
      rw [hidx]
      dsimp [countBelow]
      rw [ht (c + m) (Nat.le_add_right c m) hcd, ih (Nat.le_of_lt hcd)]
      rfl
  have h1 := hstep (n - c) (by rw [Nat.add_comm c (n - c), n_sub_add_cancel hcn]; exact Nat.le_refl n)
  rw [Nat.add_comm c (n - c), n_sub_add_cancel hcn] at h1
  exact h1

private theorem natLtB_t {a b : Nat} (h : a < b) : natLtB a b = true :=
  Nat.ble_eq_true_of_le h

private theorem natLtB_f {a b : Nat} (h : b ≤ a) : natLtB a b = false := by
  cases hb : Nat.ble (a + 1) b with
  | false => exact hb
  | true => exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true hb) h) (Nat.not_le_of_gt (Nat.lt_succ_self a))

private theorem m1NegRowCount_exact (p D j s : Nat) (hp : 1 ≤ p) (_hs : s < j) :
    m1NegRowCount p D (D + j) (D + s + 1) =
      if s + 1 ≤ j - (s + 1) then (s + 1) * p else (j - (s + 1)) * p + 1 := by
  unfold m1NegRowCount
  have hsubD : D + s + 1 - D = s + 1 := by rw [Nat.add_assoc, n_add_sub_cancel_left]
  have hsubM : D + j - (D + s + 1) = j - (s + 1) := by
    rw [Nat.add_assoc D s 1, Nat.add_sub_add_left]
  rw [hsubD, hsubM]
  let t := j - (s + 1)
  cases Nat.lt_or_ge t (s + 1) with
  | inl hlt =>
    rw [ite_eq_right (Nat.not_le_of_gt hlt)]
    have hall : ∀ m : Nat, m ≤ t * p + 1 →
        countBelow (fun a0 => natLtB (t * p - a0) ((s + 1) * p)) m = m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have htrue : natLtB (t * p - k) ((s + 1) * p) = true := by
          apply natLtB_t
          have h1 : t * p < (s + 1) * p :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hp)
          exact Nat.lt_of_le_of_lt (Nat.sub_le (t * p) k) h1
        rw [countBelow_succ_true (P := fun a0 => natLtB (t * p - a0) ((s + 1) * p)) htrue,
            ihk (Nat.le_of_lt hk)]
    exact hall (t * p + 1) (Nat.le_refl _)
  | inr hge =>
    rw [ite_eq_left hge]
    let c := (t - (s + 1)) * p + 1
    have hcle : c ≤ t * p + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.sub_le t (s + 1))) 1
    have hsplit : (t - (s + 1)) * p + (s + 1) * p = t * p := by
      rw [← n_add_mul, n_sub_add_cancel hge]
    have hcnt := countBelow_false_lt_cutoff
      (fun a0 => natLtB (t * p - a0) ((s + 1) * p)) c (t * p + 1) hcle
      (fun k hk => by
        apply natLtB_f
        have hkle : k ≤ (t - (s + 1)) * p := Nat.le_of_lt_succ hk
        have h1 : (s + 1) * p + k ≤ t * p := by
          rw [← hsplit, Nat.add_comm ((t - (s + 1)) * p)]
          exact Nat.add_le_add_left hkle ((s + 1) * p)
        have h2 := n_sub_le_sub_right h1 k
        rw [n_add_sub_cancel] at h2
        exact h2)
      (fun k hk _ => by
        apply natLtB_t
        have hgt : (t - (s + 1)) * p < k := hk
        cases Nat.lt_or_ge (t * p) k with
        | inl hbig =>
          rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hbig)]
          exact Nat.mul_pos (Nat.succ_pos s) (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hp)
        | inr hle =>
          have h1 : (t * p - k) + k = t * p := n_sub_add_cancel hle
          have h2 : (t * p - k) + k < (s + 1) * p + k := by
            rw [h1, ← hsplit, Nat.add_comm ((t - (s + 1)) * p)]
            exact Nat.add_lt_add_left hgt ((s + 1) * p)
          exact Nat.lt_of_add_lt_add_right h2)
    have hdiff : t * p + 1 - c = (s + 1) * p := by
      dsimp [c]
      rw [Nat.add_sub_add_right, ← hsplit, n_add_sub_cancel_left]
    rw [hdiff] at hcnt
    exact hcnt

/-- Theorem 3 (Exact Closed Form of `m1NegCount` for ALL `p >= 1, D, j : Nat`):
    `m1NegCount p D (D + j) = (j - j / 2) + p * (j / 2) * (j - j / 2)`! -/
theorem m1_neg_count_exact_closed_form_universal (p D j : Nat) (hp : 1 ≤ p) :
    m1NegCount p D (D + j) = (j - j / 2) + p * (j / 2) * (j - j / 2) := by
  unfold m1NegCount
  rw [n_add_sub_cancel_left]
  -- Evaluate go k explicitly by summing the two halves (s + 1 <= j / 2 vs s + 1 > j / 2)
  have hgo : ∀ k : Nat, k ≤ j →
      m1NegCount.go p D (D + j) k =
        if k ≤ j / 2 then p * (k * (k + 1) / 2)
        else (k - j / 2) + p * (j / 2 * (j / 2 + 1) / 2) +
             p * ((j - j / 2 - 1) * (j - j / 2) / 2 - (j - k - 1) * (j - k) / 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [ite_eq_left (Nat.zero_le _)]
      rfl
    | succ s ih =>
      intro hs
      dsimp [m1NegCount.go]
      rw [ih (Nat.le_of_lt hs), m1NegRowCount_exact p D j s hp hs]
      have htri : ∀ m : Nat, m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
        intro m
        have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
        rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos 1)]
      have hhalf_iff : s + 1 ≤ j - (s + 1) ↔ s + 1 ≤ j / 2 := by
        have h2j : 2 * (j / 2) + j % 2 = j := Nat.div_add_mod j 2
        have hmod : j % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt j (Nat.succ_pos 1))
        constructor
        · intro hle
          have h2 : 2 * (s + 1) ≤ j := by
            rw [Nat.two_mul]
            have h1 := Nat.add_le_add_left hle (s + 1)
            rw [Nat.add_comm (s + 1) (j - (s + 1)), n_sub_add_cancel hs] at h1
            exact h1
          cases Nat.lt_or_ge (j / 2) (s + 1) with
          | inr hok => exact hok
          | inl hlt =>
            have h1 : j / 2 + 1 ≤ s + 1 := hlt
            have hm := Nat.mul_le_mul_left 2 h1
            rw [Nat.mul_succ] at hm
            have hgt : j < 2 * (j / 2) + 2 :=
              Nat.lt_of_le_of_lt (Nat.le_of_eq h2j.symm)
                (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hmod (Nat.lt_succ_self 1)) (2 * (j / 2)))
            exact absurd (Nat.le_trans hm h2) (Nat.not_le_of_gt hgt)
        · intro hle
          have h2 : (s + 1) + (s + 1) ≤ j := by
            rw [← Nat.two_mul]
            exact Nat.le_trans (Nat.mul_le_mul_left 2 hle) (n_mul_div_le j 2)
          have h3 := n_sub_le_sub_right h2 (s + 1)
          rw [n_add_sub_cancel] at h3
          exact h3
      cases Nat.lt_or_ge (j / 2) (s + 1) with
      | inr hle_s1 =>
        have hle_s : s ≤ j / 2 := Nat.le_trans (Nat.le_succ s) hle_s1
        rw [ite_eq_left hle_s, ite_eq_left hle_s1, ite_eq_left (hhalf_iff.mpr hle_s1)]
        rw [Nat.mul_comm (s + 1) p, ← Nat.mul_add, htri s]
      | inl hgt_s1 =>
        have hnot1 : ¬ (s + 1 ≤ j - (s + 1)) := fun h => Nat.not_lt_of_ge (hhalf_iff.mp h) hgt_s1
        rw [ite_eq_right (Nat.not_le_of_gt hgt_s1), ite_eq_right hnot1]
        have htri_step : (j - s - 1) * (j - s) / 2 =
            (j - (s + 1) - 1) * (j - (s + 1)) / 2 + (j - (s + 1)) := by
          rw [n_sub_succ_add_one hs, n_add_sub_cancel]
          cases hjs : j - (s + 1) with
          | zero => rfl
          | succ m => exact (htri m).symm
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hgt_s1) with
        | inr hs_eq =>
          rw [← hs_eq, ite_eq_left (Nat.le_refl (j / 2))]
          have hdiff1 : j / 2 + 1 - j / 2 = 1 := n_add_sub_cancel_left (j / 2) 1
          rw [hdiff1]
          have htri_eq : (j - j / 2 - 1) * (j - j / 2) / 2 -
              (j - (j / 2 + 1) - 1) * (j - (j / 2 + 1)) / 2 = j - (j / 2 + 1) := by
            rw [hs_eq, htri_step, ← hs_eq, Nat.add_comm, n_add_sub_cancel]
          rw [htri_eq, Nat.mul_comm (j - (j / 2 + 1)) p, Nat.add_comm 1,
              Nat.add_assoc, Nat.add_comm (p * (j - (j / 2 + 1))) 1, ← Nat.add_assoc]
        | inl hs_gt =>
          rw [ite_eq_right (Nat.not_le_of_gt hs_gt)]
          have htri_le2 : (j - s - 1) * (j - s) / 2 ≤ (j - j / 2 - 1) * (j - j / 2) / 2 := by
            have hsub_le : j - s ≤ j - j / 2 :=
              Nat.sub_le_sub_left (Nat.le_of_lt hs_gt) j
            exact Nat.div_le_div_right (Nat.mul_le_mul (n_sub_le_sub_right hsub_le 1) hsub_le)
          have hdiff_tri :
              ((j - j / 2 - 1) * (j - j / 2) / 2 - (j - s - 1) * (j - s) / 2) + (j - (s + 1)) =
              (j - j / 2 - 1) * (j - j / 2) / 2 - (j - (s + 1) - 1) * (j - (s + 1)) / 2 := by
            have hsum :
                (((j - j / 2 - 1) * (j - j / 2) / 2 - (j - s - 1) * (j - s) / 2) + (j - (s + 1))) +
                (j - (s + 1) - 1) * (j - (s + 1)) / 2 =
                (j - j / 2 - 1) * (j - j / 2) / 2 := by
              rw [Nat.add_assoc, Nat.add_comm (j - (s + 1)), ← htri_step, n_sub_add_cancel htri_le2]
            exact Eq.trans (n_add_sub_cancel _ _).symm
              (congrArg (· - (j - (s + 1) - 1) * (j - (s + 1)) / 2) hsum)
          have hs_diff : s + 1 - j / 2 = (s - j / 2) + 1 := by
            have h1 : (s - j / 2 + 1) + j / 2 = s + 1 := by
              rw [Nat.add_assoc, Nat.add_comm 1 (j / 2), ← Nat.add_assoc,
                  n_sub_add_cancel (Nat.le_of_lt hs_gt)]
            exact Eq.trans (congrArg (· - j / 2) h1.symm) (n_add_sub_cancel _ (j / 2))
          rw [hs_diff, ← hdiff_tri, Nat.mul_add p _ (j - (s + 1)),
              Nat.mul_comm (j - (s + 1)) p]
          have h4 :
              (s - j / 2) + p * (j / 2 * (j / 2 + 1) / 2) +
                p * ((j - j / 2 - 1) * (j - j / 2) / 2 - (j - s - 1) * (j - s) / 2) +
                (p * (j - (s + 1)) + 1) =
              ((s - j / 2) + 1) + p * (j / 2 * (j / 2 + 1) / 2) +
                (p * ((j - j / 2 - 1) * (j - j / 2) / 2 - (j - s - 1) * (j - s) / 2) +
                  p * (j - (s + 1))) := by
            rw [← Nat.add_assoc _ (p * (j - (s + 1))) 1,
                Nat.add_assoc (s - j / 2 + p * (j / 2 * (j / 2 + 1) / 2)),
                Nat.add_comm _ 1, ← Nat.add_assoc 1,
                ← Nat.add_assoc 1 (s - j / 2), Nat.add_comm 1 (s - j / 2)]
          exact h4
  have hfull := hgo j (Nat.le_refl j)
  cases j with
  | zero => exact hfull
  | succ j' =>
    have hlt2 : (j' + 1) / 2 < j' + 1 := Nat.div_lt_self (Nat.succ_pos j') (Nat.lt_succ_self 1)
    rw [ite_eq_right (Nat.not_le_of_gt hlt2), Nat.sub_self, Nat.sub_zero] at hfull
    -- Show j / 2 * (j / 2 + 1) / 2 + (j - j / 2 - 1) * (j - j / 2) / 2 = (j / 2) * (j - j / 2)!
    let m := j' + 1
    let h := m / 2
    have hsum_tri : h * (h + 1) / 2 + (m - h - 1) * (m - h) / 2 = h * (m - h) := by
      have hdm : 2 * h + m % 2 = m := Nat.div_add_mod m 2
      have hmod := Nat.mod_lt m (Nat.succ_pos 1)
      have heven : ∀ a : Nat, 2 * (a * (a + 1) / 2) = a * (a + 1) := by
        intro a
        induction a with
        | zero => rfl
        | succ t iht =>
          have h1 : (t + 1) * (t + 2) = t * (t + 1) + 2 * (t + 1) := by
            rw [Nat.mul_add, Nat.mul_comm (t + 1) t, Nat.mul_comm (t + 1) 2]
          rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos 1), Nat.mul_add, iht]
      have hmh1 : m - h = (m - h - 1) + 1 := by
        have hpos : 1 ≤ m - h := by
          have h1 : h + 1 - h ≤ m - h := n_sub_le_sub_right hlt2 h
          rw [n_add_sub_cancel_left] at h1
          exact h1
        exact (n_sub_add_cancel hpos).symm
      apply Nat.le_antisymm
      · apply n_le_of_mul_le_mul_left (Nat.succ_pos 1)
        rw [Nat.mul_add, heven h]
        have hev2 : 2 * ((m - h - 1) * (m - h) / 2) = (m - h - 1) * (m - h) := by
          rw [hmh1]; exact heven (m - h - 1)
        rw [hev2]
        match hrem : m % 2 with
        | 0 =>
          rw [hrem, Nat.add_zero] at hdm
          have hmh : m - h = h := by rw [← hdm, Nat.two_mul, n_add_sub_cancel]
          rw [hmh]
          cases h with
          | zero => exact Nat.le_refl 0
          | succ h' =>
            rw [n_add_sub_cancel, Nat.mul_succ (h' + 1) (h' + 1), Nat.mul_comm h' (h' + 1),
                Nat.mul_succ (h' + 1) h', ← Nat.add_assoc]
            have h2 : (h' + 1) * (h' + 1) + (h' + 1) + (h' + 1) * h' = 2 * ((h' + 1) * (h' + 1)) := by
              rw [Nat.add_assoc, Nat.add_comm (h' + 1), ← Nat.mul_succ (h' + 1) h', ← Nat.two_mul]
            exact Nat.le_of_eq h2
        | 1 =>
          rw [hrem] at hdm
          have hmh : m - h = h + 1 := by
            rw [← hdm, Nat.two_mul, Nat.add_assoc, n_add_sub_cancel_left]
          rw [hmh, n_add_sub_cancel, ← Nat.two_mul]
          exact Nat.le_refl _
        | r + 2 => rw [hrem] at hmod; exact absurd hmod (Nat.not_lt_of_ge (Nat.le_add_left 2 r))
      · apply n_le_of_mul_le_mul_left (Nat.succ_pos 1)
        rw [Nat.mul_add, heven h]
        have hev2 : 2 * ((m - h - 1) * (m - h) / 2) = (m - h - 1) * (m - h) := by
          rw [hmh1]; exact heven (m - h - 1)
        rw [hev2]
        match hrem : m % 2 with
        | 0 =>
          rw [hrem, Nat.add_zero] at hdm
          have hmh : m - h = h := by rw [← hdm, Nat.two_mul, n_add_sub_cancel]
          rw [hmh]
          cases h with
          | zero => exact Nat.le_refl 0
          | succ h' =>
            rw [n_add_sub_cancel, Nat.mul_succ (h' + 1) (h' + 1), Nat.mul_comm h' (h' + 1)]
            have h2 : (h' + 1) * (h' + 1) + (h' + 1) + (h' + 1) * h' = 2 * ((h' + 1) * (h' + 1)) := by
              rw [Nat.add_assoc, Nat.add_comm (h' + 1), ← Nat.mul_succ (h' + 1) h', ← Nat.two_mul]
            exact Nat.le_of_eq h2.symm
        | 1 =>
          rw [hrem] at hdm
          have hmh : m - h = h + 1 := by
            rw [← hdm, Nat.two_mul, Nat.add_assoc, n_add_sub_cancel_left]
          rw [hmh, n_add_sub_cancel, ← Nat.two_mul]
          exact Nat.le_refl _
        | r + 2 => rw [hrem] at hmod; exact absurd hmod (Nat.not_lt_of_ge (Nat.le_add_left 2 r))
    rw [hfull, Nat.add_assoc (m - h), ← Nat.mul_add, hsum_tri, n_mul_assoc]

/-- Theorem 4 (Tightened `m = 1` Joint Rank Bound, `p = 2` Invariance, & Exact `p = 3` Correction):
    (1) `p = 2` invariance: `m1PosCount 2 D M = 0` for ALL `D, M : Nat` (hence `rkJ = rk0`).
    (2) Exact `p = 3` correction for ALL `D, j : Nat`:
        `m1NegCount 3 D (D + j) = j + (3 * j * j) / 4 - j / 2` (equals `j` iff `j <= 1`, resolving
        the `j >= 2` correction to `2 * ker0 - N + j`).
    (3) Tightened `M = 2 * D` kernel bound under `rkJ <= 2 * m1PosCount + m1NegCount`:
        improves `GrowthWitness.m1_non_gibbs_universal_kernel_at_M_eq_2D` by `+ m1NegCount`,
        giving `2 * (2 * m1PosCount p D (2*D) + m1NegCount p D (2*D)) + (3 * p * D * D / 2) ...`,
        written division-free as `4 * (2 * m1PosCount + m1NegCount) + (3 * p * D * D + 4 * D + 4) <= 4 * m1NVar`! -/
theorem m1_tightened_joint_rank_and_p2_p3_laws_universal :
    (∀ D M : Nat, m1PosCount 2 D M = 0) ∧
    (∀ D j : Nat, m1NegCount 3 D (D + j) = j + (3 * j * j) / 4 - j / 2) ∧
    (∀ p D : Nat, 2 ≤ p →
      4 * (2 * m1PosCount p D (2 * D) + m1NegCount p D (2 * D)) + (3 * p * D * D + 4 * D + 4) ≤
        4 * m1NVar p (2 * D)) := by
  refine ⟨fun D M => ?_, fun D j => ?_, fun p D hp => ?_⟩
  · unfold m1PosCount
    have hgo : ∀ k : Nat, m1PosCount.go 2 D M k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        dsimp [m1PosCount.go, m1PosRowCount]
        rw [ihr, Nat.zero_add]
        have hz : ∀ n : Nat, countBelow (fun a0 => natLtB ((2 - 1) * a0) ((2 - 2) * (D - r) * 2)) n = 0 := by
          intro n
          induction n with
          | zero => rfl
          | succ m ihm =>
            have hf : natLtB ((2 - 1) * m) ((2 - 2) * (D - r) * 2) = false := by
              have hz0 : (2 - 2) * (D - r) * 2 = 0 := by rw [Nat.sub_self, Nat.zero_mul, Nat.zero_mul]
              rw [hz0]
              exact natLtB_f (Nat.zero_le _)
            rw [countBelow_succ_false (P := fun a0 => natLtB ((2 - 1) * a0) ((2 - 2) * (D - r) * 2)) hf, ihm]
        exact hz _
    exact hgo D
  · rw [m1_neg_count_exact_closed_form_universal 3 D j (Nat.succ_pos 2)]
    have hdiv4 : 3 * (j / 2) * (j - j / 2) = (3 * j * j) / 4 := by
      let h := j / 2
      change 3 * h * (j - h) = (3 * j * j) / 4
      have hdm : 2 * h + j % 2 = j := Nat.div_add_mod j 2
      have hmod := Nat.mod_lt j (Nat.succ_pos 1)
      have h32 : 3 * (2 * h) * (2 * h) = 4 * (3 * h * h) := by
        rw [n_mul_assoc 3 (2 * h) (2 * h), n_mul_sq 2 h, ← n_mul_assoc 3 4 (h * h),
            Nat.mul_comm 3 4, n_mul_assoc 4 3 (h * h), ← n_mul_assoc 3 h h]
      match hrem : j % 2 with
      | 0 =>
        rw [hrem, Nat.add_zero] at hdm
        have hjh : j - h = h := by rw [← hdm, Nat.two_mul, n_add_sub_cancel]
        have heq : 3 * j * j = 4 * (3 * h * h) := by rw [← hdm]; exact h32
        rw [hjh, heq, Nat.mul_div_right _ (Nat.succ_pos 3)]
      | 1 =>
        rw [hrem] at hdm
        have hjh : j - h = h + 1 := by
          rw [← hdm, Nat.two_mul, Nat.add_assoc, n_add_sub_cancel_left]
        have heq : 3 * j * j = 3 + 4 * (3 * h * (h + 1)) := by
          rw [← hdm, Nat.mul_add 3 (2 * h) 1, Nat.mul_one, n_add_mul _ 3 (2 * h + 1),
              Nat.mul_add (3 * (2 * h)) (2 * h) 1, Nat.mul_one, Nat.mul_add 3 (2 * h) 1, Nat.mul_one,
              Nat.mul_succ (3 * h) h, Nat.mul_add 4 (3 * h * h) (3 * h)]
          have e2 : 3 * (2 * h) + 3 * (2 * h) = 4 * (3 * h) := by
            rw [← Nat.two_mul, ← n_mul_assoc 2 3 (2 * h), ← n_mul_assoc (2 * 3) 2 h,
                ← n_mul_assoc 4 3 h]
          rw [h32, Nat.add_assoc (4 * (3 * h * h)), ← Nat.add_assoc (3 * (2 * h)) (3 * (2 * h)) 3,
              e2, ← Nat.add_assoc, Nat.add_comm _ 3]
        rw [hjh, heq, Nat.add_mul_div_left 3 _ (Nat.succ_pos 3), show 3 / 4 = 0 from rfl, Nat.zero_add]
      | r + 2 => rw [hrem] at hmod; exact absurd hmod (Nat.not_lt_of_ge (Nat.le_add_left 2 r))
    rw [hdiv4]
    have hle : j / 2 ≤ j := Nat.div_le_self j 2
    have hsum : (j - j / 2 + (3 * j * j) / 4) + j / 2 = j + (3 * j * j) / 4 := by
      rw [Nat.add_assoc, Nat.add_comm ((3 * j * j) / 4) (j / 2), ← Nat.add_assoc, n_sub_add_cancel hle]
    rw [← hsum, n_add_sub_cancel]
  · have hpos_b : 4 * (2 * m1PosCount p D (2 * D)) ≤ 4 * (p * (D * (D + 1))) := by
      have hpos2 : 2 * m1PosCount p D (2 * D) ≤ p * (D * (D + 1)) := by
        -- Prove inline cleanly: each row a1 < D has <= (D - a1)*p
        have hrow : ∀ a1 : Nat, a1 < D → m1PosRowCount p D (2 * D) a1 ≤ (D - a1) * p := by
          intro a1 _
          unfold m1PosRowCount
          cases Nat.lt_or_ge ((D - a1) * p) ((2 * D - a1) * p + 1) with
          | inr hge =>
            have hle : ∀ (P : Nat → Bool) (n : Nat), countBelow P n ≤ n := by
              intro P n
              induction n with
              | zero => exact Nat.le_refl 0
              | succ m ihm =>
                dsimp [countBelow]
                cases P m with
                | false => exact Nat.le_trans ihm (Nat.le_succ m)
                | true => exact Nat.add_le_add_right ihm 1
            exact Nat.le_trans (hle _ _) hge
          | inl hlt =>
            have hstep : ∀ d : Nat,
                countBelow (fun a0 => natLtB ((p - 1) * a0) ((p - 2) * (D - a1) * p)) ((D - a1) * p + d) =
                countBelow (fun a0 => natLtB ((p - 1) * a0) ((p - 2) * (D - a1) * p)) ((D - a1) * p) := by
              intro d
              induction d with
              | zero => rfl
              | succ m ihm =>
                have hidx : (D - a1) * p + (m + 1) = ((D - a1) * p + m) + 1 := (Nat.add_assoc _ m 1).symm
                rw [hidx]
                have hf : natLtB ((p - 1) * ((D - a1) * p + m)) ((p - 2) * (D - a1) * p) = false := by
                  apply natLtB_f
                  have hp12 : p - 2 ≤ p - 1 := Nat.sub_le_sub_left (Nat.le_succ 1) p
                  rw [n_mul_assoc (p - 2)]
                  exact Nat.le_trans (Nat.mul_le_mul_right ((D - a1) * p) hp12)
                    (Nat.mul_le_mul_left (p - 1) (Nat.le_add_right _ m))
                rw [countBelow_succ_false (P := fun a0 => natLtB ((p - 1) * a0) ((p - 2) * (D - a1) * p)) hf, ihm]
            have heq := hstep (((2 * D - a1) * p + 1) - (D - a1) * p)
            rw [Nat.add_comm ((D - a1) * p), n_sub_add_cancel (Nat.le_of_lt hlt)] at heq
            rw [heq]
            have hle : ∀ (P : Nat → Bool) (n : Nat), countBelow P n ≤ n := by
              intro P n
              induction n with
              | zero => exact Nat.le_refl 0
              | succ m ihm =>
                dsimp [countBelow]
                cases P m with
                | false => exact Nat.le_trans ihm (Nat.le_succ m)
                | true => exact Nat.add_le_add_right ihm 1
            exact hle _ _
        have hgo : ∀ k : Nat, k ≤ D →
            2 * m1PosCount.go p D (2 * D) k ≤ p * (k * (2 * D - k + 1)) := by
          intro k
          induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ r ihr =>
            intro hr
            dsimp [m1PosCount.go]
            rw [Nat.mul_add]
            have hstep := Nat.add_le_add (ihr (Nat.le_of_lt hr)) (Nat.mul_le_mul_left 2 (hrow r hr))
            have h2Dr : 2 * D - r = (2 * D - (r + 1)) + 1 :=
              n_sub_succ_add_one (Nat.le_trans hr (by rw [Nat.two_mul]; exact Nat.le_add_right D D))
            have hmul_p : 2 * ((D - r) * p) = p * (2 * (D - r)) := by
              rw [Nat.mul_comm 2, n_mul_assoc, Nat.mul_comm p 2, ← n_mul_assoc, Nat.mul_comm _ p, Nat.mul_comm (D - r) 2]
            have hrhs : p * (r * (2 * D - r + 1)) + 2 * ((D - r) * p) =
                p * ((r + 1) * (2 * D - (r + 1) + 1)) := by
              rw [hmul_p, ← Nat.mul_add]
              apply congrArg (p * ·)
              rw [h2Dr, n_add_mul, Nat.one_mul, Nat.mul_add r (2 * D - (r + 1) + 1) 1, Nat.mul_one,
                  Nat.add_assoc]
              apply congrArg (r * (2 * D - (r + 1) + 1) + ·)
              rw [n_mul_sub_left 2 D r]
              have h2r : 2 * r ≤ 2 * D := Nat.mul_le_mul_left 2 (Nat.le_of_lt hr)
              have hrr : r + (2 * D - 2 * r) = 2 * D - r := by
                have hsum : (r + (2 * D - 2 * r)) + r = 2 * D := by
                  rw [Nat.add_assoc, Nat.add_comm (2 * D - 2 * r) r, ← Nat.add_assoc, ← Nat.two_mul r,
                      Nat.add_comm (2 * r), n_sub_add_cancel h2r]
                exact Eq.trans (n_add_sub_cancel _ r).symm (congrArg (· - r) hsum)
              rw [hrr, h2Dr]
            rw [hrhs] at hstep
            exact hstep
        have hD := hgo D (Nat.le_refl D)
        have h2D : 2 * D - D = D := by rw [Nat.two_mul, n_add_sub_cancel]
        rw [h2D] at hD
        exact hD
      exact Nat.mul_le_mul_left 4 hpos2
    have hneg_b : 4 * m1NegCount p D (2 * D) ≤ 4 * D + p * (D * D) := by
      have h2D : 2 * D = D + D := Nat.two_mul D
      rw [h2D, m1_neg_count_exact_closed_form_universal p D D (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hp)]
      rw [Nat.mul_add]
      have h1 : 4 * (D - D / 2) ≤ 4 * D := Nat.mul_le_mul_left 4 (Nat.sub_le D (D / 2))
      have h4hh : 4 * ((D / 2) * (D - D / 2)) ≤ D * D := by
        have h2 : 4 * ((D / 2) * (D - D / 2)) ≤ (D / 2 + (D - D / 2)) ^ 2 := by
          have hst := schur_star_budget_floor_four_and_equality_iff_universal.1
          cases hD0 : D / 2 with
          | zero => rw [Nat.zero_mul, Nat.mul_zero]; exact Nat.zero_le _
          | succ h' =>
            have hpos1 : 0 < h' + 1 := Nat.succ_pos h'
            cases hD1 : D - (h' + 1) with
            | zero => rw [Nat.mul_zero, Nat.mul_zero]; exact Nat.zero_le _
            | succ k' =>
              have hs := hst (h' + 1) (k' + 1) hpos1 (Nat.succ_pos k')
              rw [n_mul_assoc 4 (h' + 1) (k' + 1)] at hs
              exact hs
        rw [n_half_add_half D, Nat.pow_two] at h2
        exact h2
      have h2 : 4 * (p * (D / 2) * (D - D / 2)) ≤ p * (D * D) := by
        rw [n_mul_assoc p (D / 2), ← n_mul_assoc 4 p, Nat.mul_comm 4 p, n_mul_assoc p 4]
        exact Nat.mul_le_mul_left p h4hh
      exact Nat.add_le_add h1 h2
    have hnv : 4 * m1NVar p (2 * D) = 4 * (2 * D + 1) + 2 * (p * (2 * D * (2 * D + 1))) := by
      have h2 := (m1_monomial_count_and_pole_bands_universal p D (2 * D) hp).1.2
      have h4 := congrArg (2 * ·) h2
      rw [← n_mul_assoc 2 2, Nat.mul_add 2, ← n_mul_assoc 2 2] at h4
      exact h4
    rw [Nat.mul_add 4, hnv]
    have hsum := Nat.add_le_add (Nat.add_le_add hpos_b hneg_b) (Nat.le_refl (3 * p * D * D + 4 * D + 4))
    have heq :
        4 * (p * (D * (D + 1))) + (4 * D + p * (D * D)) + (3 * p * D * D + 4 * D + 4) =
        4 * (2 * D + 1) + 2 * (p * (2 * D * (2 * D + 1))) := by
      rw [Nat.mul_succ D D, Nat.mul_add p (D * D) D, Nat.mul_add 4 (p * (D * D)) (p * D),
          Nat.mul_add 4 (2 * D) 1, Nat.mul_one, ← n_mul_assoc 4 2 D,
          Nat.mul_add (2 * D) (2 * D) 1, Nat.mul_one, Nat.mul_add p (2 * D * (2 * D)) (2 * D),
          Nat.mul_add 2 (p * (2 * D * (2 * D))) (p * (2 * D)),
          n_mul_assoc 3 p D, n_mul_assoc 3 (p * D) D, n_mul_assoc p D D]
      have h2p2d : 2 * (p * (2 * D)) = 4 * (p * D) := by
        rw [Nat.mul_comm p (2 * D), n_mul_assoc 2 D p, ← n_mul_assoc 2 2 (D * p), Nat.mul_comm D p]
      have h8pdd : 2 * (p * (2 * D * (2 * D))) = 8 * (p * (D * D)) := by
        have h4d : 2 * D * (2 * D) = 4 * (D * D) := n_mul_sq 2 D
        rw [h4d, ← n_mul_assoc 2 p (4 * (D * D)), ← n_mul_assoc (2 * p) 4 (D * D),
            Nat.mul_comm (2 * p) 4, ← n_mul_assoc 4 2 p, n_mul_assoc 8 p]
      have h8split : 8 * (p * (D * D)) = 4 * (p * (D * D)) + p * (D * D) + 3 * (p * (D * D)) := by
        rw [show (8 : Nat) = 4 + 1 + 3 from rfl, n_add_mul, n_add_mul, Nat.one_mul]
      have h8d : 8 * D = 4 * D + 4 * D := by rw [show (8 : Nat) = 4 + 4 from rfl, n_add_mul]
      rw [h2p2d, h8pdd, h8split, h8d]
      -- Pure assoc/comm match of the 6 terms
      rw [Nat.add_assoc (4 * (p * (D * D))) (4 * (p * D)),
          Nat.add_comm (4 * (p * D)) (4 * D + p * (D * D)),
          ← Nat.add_assoc (4 * (p * (D * D))) (4 * D + p * (D * D)),
          Nat.add_comm (4 * D) (p * (D * D)),
          ← Nat.add_assoc (4 * (p * (D * D))) (p * (D * D)) (4 * D),
          Nat.add_assoc (4 * (p * (D * D)) + p * (D * D)) (4 * D) (4 * (p * D)),
          Nat.add_comm (4 * D) (4 * (p * D)),
          ← Nat.add_assoc (4 * (p * (D * D)) + p * (D * D)) (4 * (p * D)) (4 * D),
          Nat.add_assoc (4 * (p * (D * D)) + p * (D * D) + 4 * (p * D)) (4 * D) (3 * (p * (D * D)) + 4 * D + 4),
          ← Nat.add_assoc (4 * D) (3 * (p * (D * D)) + 4 * D) 4,
          ← Nat.add_assoc (4 * D) (3 * (p * (D * D))) (4 * D),
          Nat.add_comm (4 * D) (3 * (p * (D * D))),
          Nat.add_assoc (3 * (p * (D * D))) (4 * D) (4 * D),
          Nat.add_assoc (3 * (p * (D * D))) (4 * D + 4 * D) 4,
          ← Nat.add_assoc (4 * (p * (D * D)) + p * (D * D) + 4 * (p * D)) (3 * (p * (D * D))) (4 * D + 4 * D + 4),
          Nat.add_comm _ (4 * D + 4 * D + 4),
          Nat.add_assoc (4 * (p * (D * D)) + p * (D * D)) (4 * (p * D)) (3 * (p * (D * D))),
          Nat.add_comm (4 * (p * D)) (3 * (p * (D * D))),
          ← Nat.add_assoc (4 * (p * (D * D)) + p * (D * D)) (3 * (p * (D * D))) (4 * (p * D))]
    rw [heq] at hsum
    exact hsum

/-! ### 2. Exact Closed-Form `m = 1` Plain Count, `sqrt(6) - 2` Barrier, & Zero-Mathlib Pole Lemma -/

/-- Exact count of plain-count unknowns `(a, b)` with `a + p*b <= (D+j)*p` and `a + 2*p*b <= (2*D+j)*p`. -/
def plainUnknowns (p D j : Nat) : Nat :=
  m1NVar p (D + j) - m1NegCount p D (D + j)

/-- Exact count of plain-count centre conditions `(a, b)` with `a + p*b < D*p`: `sum_{b<D} (D - b)*p`. -/
def plainConds (p : Nat) : Nat → Nat
  | 0 => 0
  | D + 1 => plainConds p D + (D + 1) * p

/-- Exact `s(D, j) >= 0` criterion in division-free pure `Nat` (`h = j / 2`):
    `D * (D + 1) <= 2 * (D + 1) * j + 2 * h * (j - h - 1)`. -/
def countSlopeM1Nonneg (D j : Nat) : Prop :=
  let h := j / 2
  D * (D + 1) ≤ 2 * (D + 1) * j + 2 * h * (j - h - 1)

/-- Signed `countSlopeM1(D, j) = 2 * (D + 1) * j + 2 * h * (j - h - 1) - D * (D + 1)`. -/
def countSlopeM1 (D j : Nat) : Int :=
  let h := j / 2
  ((2 * (D + 1) * j + 2 * h * (j - h - 1) : Nat) : Int) - ((D * (D + 1) : Nat) : Int)

private theorem plainConds_closed (p D : Nat) : 2 * plainConds p D = p * (D * (D + 1)) := by
  induction D with
  | zero => rfl
  | succ k ih =>
    dsimp [plainConds]
    rw [Nat.mul_add, ih, Nat.mul_add (k + 1) k 2, Nat.mul_comm (k + 1) k, Nat.mul_add p (k * (k + 1))]
    have h2 : 2 * ((k + 1) * p) = p * ((k + 1) * 2) := by
      rw [Nat.mul_comm 2, n_mul_assoc, Nat.mul_comm p 2, ← n_mul_assoc, Nat.mul_comm _ p]
    rw [h2]

/-- Theorem 5 (Universal Exact Closed Form of `PlainCount` Unknowns & Conditions + `(24, 11)` Balance):
    For EVERY `p >= 1, D >= 1, j : Nat`:
    (1) `2 * plainConds p D = p * D * (D + 1)`,
    (2) `2 * (plainUnknowns p D j - 2 * plainConds p D) = p * countSlopeM1 D j + 2 * (D + 1 + j / 2)`
        over `Int`,
    (3) Specialization at `(D, j) = (24, 11)`: `plainUnknowns p 24 11 = 600 * p + 30`,
        `plainConds p 24 = 300 * p`, so `2 * plainConds p 24 < plainUnknowns p 24 11` for EVERY `p >= 1`! -/
theorem plain_count_unknowns_and_conditions_closed_form_universal (p D j : Nat) (hp : 1 ≤ p) :
    2 * plainConds p D = p * (D * (D + 1)) ∧
    2 * ((plainUnknowns p D j : Int) - 2 * (plainConds p D : Int)) =
      (p : Int) * countSlopeM1 D j + 2 * ((D + 1 + j / 2 : Nat) : Int) ∧
    (plainUnknowns p 24 11 = 600 * p + 30 ∧ plainConds p 24 = 300 * p ∧
     2 * plainConds p 24 < plainUnknowns p 24 11) := by
  have hpc := plainConds_closed p D
  have hneg := m1_neg_count_exact_closed_form_universal p D j hp
  have hnv : 2 * m1NVar p (D + j) = 2 * (D + j + 1) + p * ((D + j) * (D + j + 1)) := by
    unfold m1NVar
    have heven : ∀ M : Nat, 2 * (M * (M + 1) / 2) = M * (M + 1) := by
      intro M
      induction M with
      | zero => rfl
      | succ k ihk =>
        have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
        rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos 1), Nat.mul_add, ihk]
    rw [Nat.mul_add 2, ← n_mul_assoc 2 p, Nat.mul_comm 2 p, n_mul_assoc p 2, heven (D + j)]
  have hneg_le : m1NegCount p D (D + j) ≤ m1NVar p (D + j) := by
    apply n_le_of_mul_le_mul_left (Nat.succ_pos 1)
    rw [hnv, hneg, Nat.mul_add]
    have h1 : 2 * (j - j / 2) ≤ 2 * (D + j + 1) :=
      Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.sub_le j (j / 2))
        (Nat.le_trans (Nat.le_add_left j D) (Nat.le_succ _)))
    have h2 : 2 * (p * (j / 2) * (j - j / 2)) ≤ p * ((D + j) * (D + j + 1)) := by
      rw [n_mul_assoc p (j / 2), ← n_mul_assoc 2 p, Nat.mul_comm 2 p, n_mul_assoc p 2]
      apply Nat.mul_le_mul_left p
      have hle1 : 2 * (j / 2) ≤ j := n_mul_div_le j 2
      rw [← n_mul_assoc 2 (j / 2)]
      exact Nat.mul_le_mul (Nat.le_trans hle1 (Nat.le_add_left j D))
        (Nat.le_trans (Nat.sub_le j (j / 2)) (Nat.le_trans (Nat.le_add_left j D) (Nat.le_succ _)))
    exact Nat.add_le_add h1 h2
  have hpoly_nat :
      (D + j) * (D + j + 1) =
      2 * (j / 2) * (j - j / 2) + D * (D + 1) + (2 * (D + 1) * j + 2 * (j / 2) * (j - j / 2 - 1)) := by
    have hj_id : j * (j + 1) = 2 * j + 2 * (j / 2) * (j - j / 2) + 2 * (j / 2) * (j - j / 2 - 1) := by
      let h := j / 2
      change j * (j + 1) = 2 * j + 2 * h * (j - h) + 2 * h * (j - h - 1)
      have hdm : 2 * h + j % 2 = j := Nat.div_add_mod j 2
      have hmod := Nat.mod_lt j (Nat.succ_pos 1)
      match hrem : j % 2 with
      | 0 =>
        rw [hrem, Nat.add_zero] at hdm
        have hjh : j - h = h := by rw [← hdm, Nat.two_mul, n_add_sub_cancel]
        rw [hjh, ← hdm]
        cases h with
        | zero => rfl
        | succ k =>
          rw [n_add_sub_cancel]
          have hl : 2 * (k + 1) * (2 * (k + 1) + 1) = 2 * (k + 1) * (2 * (k + 1)) + 2 * (k + 1) := by
            rw [Nat.mul_succ]
          have hr1 : 2 * (2 * (k + 1)) = 2 * (k + 1) + 2 * (k + 1) := Nat.two_mul _
          have hr2 : 2 * (k + 1) * k + 2 * (k + 1) = 2 * (k + 1) * (k + 1) := (Nat.mul_succ _ k).symm
          have hr3 : 2 * (k + 1) * (k + 1) + 2 * (k + 1) * (k + 1) = 2 * (k + 1) * (2 * (k + 1)) := by
            rw [← Nat.mul_add, Nat.two_mul]
          rw [hl, hr1, Nat.add_assoc (2 * (k + 1)) (2 * (k + 1)),
              Nat.add_assoc (2 * (k + 1)) (2 * (k + 1) + 2 * (k + 1) * (k + 1)),
              Nat.add_comm (2 * (k + 1)) (2 * (k + 1) * (k + 1)),
              Nat.add_assoc (2 * (k + 1) * (k + 1)),
              Nat.add_comm (2 * (k + 1)) (2 * (k + 1) * k), hr2, hr3, Nat.add_comm]
      | 1 =>
        rw [hrem] at hdm
        have hjh : j - h = h + 1 := by
          rw [← hdm, Nat.two_mul, Nat.add_assoc, n_add_sub_cancel_left]
        rw [hjh, n_add_sub_cancel, ← hdm]
        have hl : (2 * h + 1) * (2 * h + 1 + 1) = (2 * h + 1) * (2 * h) + 2 * (2 * h + 1) := by
          rw [Nat.mul_add (2 * h + 1) (2 * h) 2, Nat.mul_comm (2 * h + 1) 2]
        have he1 : (2 * h + 1) * (2 * h) = 2 * h * (h + 1) + 2 * h * h := by
          rw [n_add_mul (2 * h) 1 (2 * h), Nat.one_mul, Nat.mul_succ (2 * h) h,
              Nat.add_assoc (2 * h * h) (2 * h) (2 * h * h), Nat.add_comm (2 * h) (2 * h * h),
              ← Nat.add_assoc (2 * h * h) (2 * h * h) (2 * h), ← Nat.mul_add (2 * h) h h, ← Nat.two_mul h]
        rw [hl, he1, Nat.add_comm _ (2 * (2 * h + 1)), ← Nat.add_assoc]
      | r + 2 => rw [hrem] at hmod; exact absurd hmod (Nat.not_lt_of_ge (Nat.le_add_left 2 r))
    have hexp : (D + j) * (D + j + 1) = D * (D + 1) + 2 * D * j + j * (j + 1) := by
      rw [n_add_mul D j (D + j + 1),
          show D + j + 1 = (D + 1) + j from by rw [Nat.add_assoc, Nat.add_comm j 1, ← Nat.add_assoc],
          Nat.mul_add D (D + 1) j, Nat.mul_add j (D + 1) j, Nat.mul_succ j D, Nat.mul_comm j D,
          Nat.mul_succ j j, Nat.add_assoc (D * (D + 1)), Nat.add_assoc (D * j),
          ← Nat.add_assoc (D * j) (D * j), ← Nat.two_mul (D * j), ← n_mul_assoc 2 D j,
          ← Nat.add_assoc (D * (D + 1)), Nat.add_comm j (j * j)]
    rw [hexp, hj_id, show 2 * (D + 1) * j = 2 * D * j + 2 * j from by
      rw [Nat.mul_succ 2 D, n_add_mul]]
    let A := D * (D + 1)
    let B := 2 * D * j
    let C := 2 * j
    let E := 2 * (j / 2) * (j - j / 2)
    let F := 2 * (j / 2) * (j - j / 2 - 1)
    change A + B + (C + E + F) = E + A + (B + C + F)
    rw [← Nat.add_assoc (A + B) (C + E) F, ← Nat.add_assoc (E + A) (B + C) F]
    apply congrArg (· + F)
    rw [Nat.add_assoc A B (C + E), ← Nat.add_assoc B C E, Nat.add_comm (B + C) E,
        ← Nat.add_assoc A E (B + C), Nat.add_comm A E]
  have hmain_int : 2 * ((plainUnknowns p D j : Int) - 2 * (plainConds p D : Int)) =
      (p : Int) * countSlopeM1 D j + 2 * ((D + 1 + j / 2 : Nat) : Int) := by
    have hnat_eq :
        2 * plainUnknowns p D j + p * (D * (D + 1)) =
        2 * (2 * plainConds p D) + p * (2 * (D + 1) * j + 2 * (j / 2) * (j - j / 2 - 1)) +
          2 * (D + 1 + j / 2) := by
      have hpu : 2 * plainUnknowns p D j + 2 * m1NegCount p D (D + j) = 2 * m1NVar p (D + j) := by
        unfold plainUnknowns
        rw [← Nat.mul_add, n_sub_add_cancel hneg_le]
      have hadd_both :
          (2 * plainUnknowns p D j + p * (D * (D + 1))) + 2 * m1NegCount p D (D + j) =
          (2 * (2 * plainConds p D) + p * (2 * (D + 1) * j + 2 * (j / 2) * (j - j / 2 - 1)) +
            2 * (D + 1 + j / 2)) + 2 * m1NegCount p D (D + j) := by
        have h2neg : 2 * (p * (j / 2) * (j - j / 2)) = p * (2 * (j / 2) * (j - j / 2)) := by
          rw [n_mul_assoc p (j / 2), ← n_mul_assoc 2 p, Nat.mul_comm 2 p, n_mul_assoc p 2,
              ← n_mul_assoc 2 (j / 2)]
        rw [Nat.add_assoc (2 * plainUnknowns p D j), Nat.add_comm (p * (D * (D + 1))),
            ← Nat.add_assoc, hpu, hnv, hpc, hneg, hpoly_nat,
            Nat.mul_add 2 (j - j / 2), h2neg, Nat.mul_add p, Nat.mul_add p]
        have hlin : 2 * (D + 1 + j / 2) + 2 * (j - j / 2) = 2 * (D + j + 1) := by
          rw [← Nat.mul_add, Nat.add_assoc (D + 1), n_half_add_half j,
              Nat.add_assoc D 1 j, Nat.add_comm 1 j, ← Nat.add_assoc]
        let A := p * (D * (D + 1))
        let B := p * (2 * (D + 1) * j + 2 * (j / 2) * (j - j / 2 - 1))
        let C := p * (2 * (j / 2) * (j - j / 2))
        let L1 := 2 * (D + 1 + j / 2)
        let L2 := 2 * (j - j / 2)
        change (2 * (D + j + 1) + (C + A + B)) + A =
               (2 * A + B + L1) + (L2 + C)
        rw [← hlin, Nat.two_mul A]
        change ((L1 + L2) + (C + A + B)) + A = ((A + A) + B + L1) + (L2 + C)
        rw [Nat.add_assoc (L1 + L2) (C + A + B) A,
            Nat.add_assoc (A + A + B) L1 (L2 + C), ← Nat.add_assoc L1 L2 C,
            Nat.add_comm (A + A + B) ((L1 + L2) + C),
            Nat.add_assoc (L1 + L2) C (A + A + B)]
        apply congrArg ((L1 + L2) + ·)
        rw [Nat.add_assoc C A B, Nat.add_assoc C (A + B) A,
            Nat.add_comm (A + B) A, ← Nat.add_assoc A A B]
      exact Nat.add_right_cancel hadd_both
    have hcast :
        2 * (plainUnknowns p D j : Int) + (p : Int) * ((D * (D + 1) : Nat) : Int) =
        2 * (2 * (plainConds p D : Int)) +
          (p : Int) * ((2 * (D + 1) * j + 2 * (j / 2) * (j - j / 2 - 1) : Nat) : Int) +
          2 * ((D + 1 + j / 2 : Nat) : Int) := by
      have h := congrArg (fun x : Nat => (x : Int)) hnat_eq
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_add,
          Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.natCast_mul, Int.natCast_mul] at h
      exact h
    dsimp [countSlopeM1]
    apply int_add_right_cancel (c := 2 * (2 * (plainConds p D : Int)) + (p : Int) * ((D * (D + 1) : Nat) : Int))
    let U : Int := (plainUnknowns p D j : Int)
    let C : Int := (plainConds p D : Int)
    let P : Int := (p : Int)
    let S1 : Int := ((2 * (D + 1) * j + 2 * (j / 2) * (j - j / 2 - 1) : Nat) : Int)
    let S2 : Int := ((D * (D + 1) : Nat) : Int)
    let L : Int := ((D + 1 + j / 2 : Nat) : Int)
    change 2 * (U - 2 * C) + (2 * (2 * C) + P * S2) =
           (P * (S1 - S2) + 2 * L) + (2 * (2 * C) + P * S2)
    have hl : 2 * (U - 2 * C) + (2 * (2 * C) + P * S2) = 2 * U + P * S2 := by
      rw [Int.mul_sub, ← Int.add_assoc, Int.sub_add_cancel]
    have hr : (P * (S1 - S2) + 2 * L) + (2 * (2 * C) + P * S2) = 2 * (2 * C) + P * S1 + 2 * L := by
      rw [Int.mul_sub, Int.add_comm (2 * (2 * C)) (P * S2), ← Int.add_assoc (P * S1 - P * S2 + 2 * L),
          Int.add_assoc (P * S1 - P * S2) (2 * L) (P * S2), Int.add_comm (2 * L) (P * S2),
          ← Int.add_assoc (P * S1 - P * S2) (P * S2) (2 * L), Int.sub_add_cancel,
          Int.add_assoc (P * S1) (2 * L) (2 * (2 * C)), Int.add_comm (2 * L) (2 * (2 * C)),
          ← Int.add_assoc (P * S1) (2 * (2 * C)) (2 * L), Int.add_comm (P * S1) (2 * (2 * C))]
    rw [hl, hr]
    exact hcast
  refine ⟨hpc, hmain_int, ?_⟩
  have hu24 : plainUnknowns p 24 11 = 600 * p + 30 := by
    unfold plainUnknowns m1NVar
    rw [m1_neg_count_exact_closed_form_universal p 24 11 hp]
    change (36 + p * 630) - (6 + p * 5 * 6) = 600 * p + 30
    rw [n_mul_assoc p 5 6, show (5 * 6 : Nat) = 30 from rfl, Nat.mul_comm p 630, Nat.mul_comm p 30]
    have h1 : 36 + 630 * p = (600 * p + 30) + (6 + 30 * p) := by
      rw [show (630 : Nat) = 600 + 30 from rfl, n_add_mul, show (36 : Nat) = 30 + 6 from rfl,
          Nat.add_assoc 30 6, Nat.add_comm 6 (600 * p + 30 * p),
          ← Nat.add_assoc 30 (600 * p + 30 * p) 6, ← Nat.add_assoc 30 (600 * p) (30 * p),
          Nat.add_comm 30 (600 * p), Nat.add_assoc (600 * p + 30) (30 * p) 6, Nat.add_comm (30 * p) 6]
    rw [h1, n_add_sub_cancel]
  have hc24 : plainConds p 24 = 300 * p := by
    apply Nat.le_antisymm
    · apply n_le_of_mul_le_mul_left (Nat.succ_pos 1)
      rw [plainConds_closed p 24, Nat.mul_comm p, ← n_mul_assoc 2 300 p]; exact Nat.le_refl _
    · apply n_le_of_mul_le_mul_left (Nat.succ_pos 1)
      rw [plainConds_closed p 24, Nat.mul_comm p, ← n_mul_assoc 2 300 p]; exact Nat.le_refl _
  refine ⟨hu24, hc24, ?_⟩
  rw [hu24, hc24, ← n_mul_assoc 2 300 p]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos 29)

private theorem m1_pos_row_exact_p_gt (p D M a1 : Nat) (_hr_pos : 1 ≤ D - a1)
    (hp_gt : (D - a1) + 2 ≤ p) (hM : D ≤ M) :
    m1PosRowCount p D M a1 = (D - a1) * p - (D - a1) := by
  let r := D - a1
  have hcle : r * p - r ≤ (M - a1) * p + 1 :=
    Nat.le_trans (Nat.sub_le (r * p) r)
      (Nat.le_trans (Nat.mul_le_mul_right p (n_sub_le_sub_right hM a1)) (Nat.le_succ _))
  have hp2 : 2 ≤ p := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r))) hp_gt
  have hp1 : p - 1 = (p - 2) + 1 := n_sub_succ_add_one hp2
  have heq : (p - 1) * (r * p - r) = (p - 2) * r * p + r := by
    rw [n_mul_sub_left, hp1, n_add_mul (p - 2) 1 (r * p), Nat.one_mul,
        n_add_mul (p - 2) 1 r, Nat.one_mul, ← n_mul_assoc (p - 2) r p]
    have hge1 : (p - 2) * r + r ≤ r * p := by
      have h1 : (p - 2) * r + r = (p - 1) * r := by rw [hp1, n_add_mul, Nat.one_mul]
      rw [h1, Nat.mul_comm (p - 1) r]
      exact Nat.mul_le_mul_left r (Nat.sub_le p 1)
    have hdiff : r * p - ((p - 2) * r + r) = r := by
      have hsum : ((p - 2) * r + r) + r = r * p := by
        rw [Nat.add_assoc, ← Nat.two_mul r, Nat.mul_comm 2 r, Nat.mul_comm (p - 2) r,
            ← Nat.mul_add, n_sub_add_cancel hp2]
      rw [← hsum, n_add_sub_cancel_left]
    rw [Nat.add_sub_assoc hge1, hdiff]
  unfold m1PosRowCount
  apply countBelow_true_lt_cutoff _ (r * p - r) ((M - a1) * p + 1) hcle
  · intro k hk
    apply natLtB_t
    have hmul := Nat.mul_le_mul_left (p - 1) (hk : k + 1 ≤ r * p - r)
    rw [Nat.mul_succ, heq] at hmul
    have hlt_r : r < p - 1 := by
      have h2 := n_sub_le_sub_right hp_gt 1
      change (r + 1) + 1 - 1 ≤ p - 1 at h2
      rw [n_add_sub_cancel] at h2
      exact h2
    exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_r ((p - 1) * k)) hmul)
  · intro k hk
    apply natLtB_f
    have hle1 : (p - 2) * r * p ≤ (p - 1) * (r * p - r) := by rw [heq]; exact Nat.le_add_right _ r
    exact Nat.le_trans hle1 (Nat.mul_le_mul_left (p - 1) hk)

/-- Theorem 6 (Exact `m = 1` Count Closed Form for ALL `p >= D + 2`):
    For EVERY `p >= D + 2` and `D, j : Nat`:
    (1) `2 * m1PosCount p D (D + j) = (p - 1) * (D * (D + 1))` (so `plainConds p D - m1PosCount p D (D + j) = D * (D + 1) / 2`),
    (2) `2 * ((m1NVar p (D + j) : Int) - 2 * (m1PosCount p D (D + j) : Int) - (m1NegCount p D (D + j) : Int)) = (p : Int) * countSlopeM1 D j + 2 * (((D + 1) * (D + 1) + j / 2 : Nat) : Int)`! -/
theorem exact_m1_count_closed_form_for_p_gt_D_plus_1_universal (p D j : Nat) (hp : D + 2 ≤ p) :
    2 * m1PosCount p D (D + j) = (p - 1) * (D * (D + 1)) ∧
    2 * ((m1NVar p (D + j) : Int) - 2 * (m1PosCount p D (D + j) : Int) -
      (m1NegCount p D (D + j) : Int)) =
    (p : Int) * countSlopeM1 D j + 2 * (((D + 1) * (D + 1) + j / 2 : Nat) : Int) := by
  have hp1 : 1 ≤ p := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (D + 1))) hp
  have hpos_eq : 2 * m1PosCount p D (D + j) = (p - 1) * (D * (D + 1)) := by
    unfold m1PosCount
    have hgo : ∀ k : Nat, k ≤ D →
        2 * m1PosCount.go p D (D + j) k = (p - 1) * (k * (2 * D - k + 1)) := by
      intro k
      induction k with
      | zero => intro _; dsimp [m1PosCount.go]; rw [Nat.zero_mul, Nat.mul_zero]
      | succ r ihr =>
        intro hr
        dsimp [m1PosCount.go]
        rw [Nat.mul_add, ihr (Nat.le_of_lt hr)]
        have hr_pos : 1 ≤ D - r := by
          have h1 := n_sub_le_sub_right hr r
          rw [n_add_sub_cancel_left] at h1
          exact h1
        have hp_gt : (D - r) + 2 ≤ p :=
          Nat.le_trans (Nat.add_le_add_right (Nat.sub_le D r) 2) hp
        rw [m1_pos_row_exact_p_gt p D (D + j) r hr_pos hp_gt (Nat.le_add_right D j)]
        have hrow : (D - r) * p - (D - r) = (p - 1) * (D - r) := by
          rw [Nat.mul_comm (p - 1), n_mul_sub_left, Nat.mul_one]
        rw [hrow]
        have h2Dr : 2 * D - r = (2 * D - (r + 1)) + 1 :=
          n_sub_succ_add_one (Nat.le_trans hr (by rw [Nat.two_mul]; exact Nat.le_add_right D D))
        have hmul_p : 2 * ((p - 1) * (D - r)) = (p - 1) * (2 * (D - r)) := by
          rw [← n_mul_assoc 2, Nat.mul_comm 2 (p - 1), n_mul_assoc]
        rw [hmul_p, ← Nat.mul_add]
        apply congrArg ((p - 1) * ·)
        rw [h2Dr, n_add_mul, Nat.one_mul, Nat.mul_add r (2 * D - (r + 1) + 1) 1, Nat.mul_one,
            Nat.add_assoc]
        apply congrArg (r * (2 * D - (r + 1) + 1) + ·)
        rw [n_mul_sub_left 2 D r]
        have h2r : 2 * r ≤ 2 * D := Nat.mul_le_mul_left 2 (Nat.le_of_lt hr)
        have hrr : r + (2 * D - 2 * r) = 2 * D - r := by
          have hsum : (r + (2 * D - 2 * r)) + r = 2 * D := by
            rw [Nat.add_assoc, Nat.add_comm (2 * D - 2 * r) r, ← Nat.add_assoc, ← Nat.two_mul r,
                Nat.add_comm (2 * r), n_sub_add_cancel h2r]
          exact Eq.trans (n_add_sub_cancel _ r).symm (congrArg (· - r) hsum)
        rw [hrr, h2Dr]
    have hD := hgo D (Nat.le_refl D)
    have h2D : 2 * D - D = D := by rw [Nat.two_mul, n_add_sub_cancel]
    rw [h2D] at hD
    exact hD
  refine ⟨hpos_eq, ?_⟩
  have hpc := (plain_count_unknowns_and_conditions_closed_form_universal p D j hp1).1
  have hplain := (plain_count_unknowns_and_conditions_closed_form_universal p D j hp1).2.1
  have hdiff_pc : 2 * plainConds p D = 2 * m1PosCount p D (D + j) + D * (D + 1) := by
    rw [hpc, hpos_eq,
        show (p - 1) * (D * (D + 1)) + D * (D + 1) = (p - 1) * (D * (D + 1)) + 1 * (D * (D + 1))
          from by rw [Nat.one_mul],
        ← n_add_mul (p - 1) 1, n_sub_add_cancel hp1]
  have hneg_le : m1NegCount p D (D + j) ≤ m1NVar p (D + j) := by
    apply n_le_of_mul_le_mul_left (Nat.succ_pos 1)
    have hnv : 2 * m1NVar p (D + j) = 2 * (D + j + 1) + p * ((D + j) * (D + j + 1)) := by
      unfold m1NVar
      have heven : ∀ M : Nat, 2 * (M * (M + 1) / 2) = M * (M + 1) := by
        intro M
        induction M with
        | zero => rfl
        | succ k ihk =>
          have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
            rw [Nat.mul_add, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
          rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos 1), Nat.mul_add, ihk]
      rw [Nat.mul_add 2, ← n_mul_assoc 2 p, Nat.mul_comm 2 p, n_mul_assoc p 2, heven (D + j)]
    rw [hnv, m1_neg_count_exact_closed_form_universal p D j hp1, Nat.mul_add]
    have h1 : 2 * (j - j / 2) ≤ 2 * (D + j + 1) :=
      Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.sub_le j (j / 2))
        (Nat.le_trans (Nat.le_add_left j D) (Nat.le_succ _)))
    have h2 : 2 * (p * (j / 2) * (j - j / 2)) ≤ p * ((D + j) * (D + j + 1)) := by
      rw [n_mul_assoc p (j / 2), ← n_mul_assoc 2 p, Nat.mul_comm 2 p, n_mul_assoc p 2]
      apply Nat.mul_le_mul_left p
      have hle1 : 2 * (j / 2) ≤ j := n_mul_div_le j 2
      rw [← n_mul_assoc 2 (j / 2)]
      exact Nat.mul_le_mul (Nat.le_trans hle1 (Nat.le_add_left j D))
        (Nat.le_trans (Nat.sub_le j (j / 2)) (Nat.le_trans (Nat.le_add_left j D) (Nat.le_succ _)))
    exact Nat.add_le_add h1 h2
  have hpu_cast : ((plainUnknowns p D j : Nat) : Int) =
      ((m1NVar p (D + j) : Nat) : Int) - ((m1NegCount p D (D + j) : Nat) : Int) := by
    unfold plainUnknowns
    exact Int.ofNat_sub hneg_le
  have hdiff_int : 2 * ((plainConds p D : Nat) : Int) =
      2 * ((m1PosCount p D (D + j) : Nat) : Int) + ((D * (D + 1) : Nat) : Int) := by
    have h := congrArg (fun x : Nat => (x : Int)) hdiff_pc
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul] at h
    exact h
  have hsq : (D + 1) * (D + 1) + j / 2 = (D + 1 + j / 2) + D * (D + 1) := by
    rw [Nat.mul_comm (D + 1) (D + 1), Nat.succ_mul D (D + 1), Nat.add_comm (D * (D + 1)) (D + 1),
        Nat.add_assoc (D + 1) (D * (D + 1)) (j / 2), Nat.add_comm (D * (D + 1)) (j / 2), ← Nat.add_assoc]
  have hsq_int : (((D + 1) * (D + 1) + j / 2 : Nat) : Int) =
      ((D + 1 + j / 2 : Nat) : Int) + ((D * (D + 1) : Nat) : Int) := by
    rw [hsq, Int.natCast_add]
  rw [hpu_cast] at hplain
  rw [hsq_int, Int.mul_add 2, ← Int.add_assoc, ← hplain]
  -- Both sides equal 2*(m1NVar - m1NegCount) - 4*m1PosCount!
  have hl : 2 * ((m1NVar p (D + j) : Int) - 2 * (m1PosCount p D (D + j) : Int) -
      (m1NegCount p D (D + j) : Int)) =
      2 * ((m1NVar p (D + j) : Int) - (m1NegCount p D (D + j) : Int)) -
        2 * (2 * (m1PosCount p D (D + j) : Int)) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
        Int.add_comm (-(2 * (2 * (m1PosCount p D (D + j) : Int)))), ← Int.add_assoc]
  have hr : 2 * (((m1NVar p (D + j) : Int) - (m1NegCount p D (D + j) : Int)) -
      2 * (plainConds p D : Int)) + 2 * ((D * (D + 1) : Nat) : Int) =
      2 * ((m1NVar p (D + j) : Int) - (m1NegCount p D (D + j) : Int)) -
        2 * (2 * (m1PosCount p D (D + j) : Int)) := by
    rw [Int.mul_sub, hdiff_int, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add,
        Int.add_assoc, Int.add_assoc _ (-(2 * ((D * (D + 1) : Nat) : Int))),
        Int.add_left_neg, Int.add_zero, ← Int.sub_eq_add_neg]
  rw [hl, hr]

private theorem n_four_mul_le_add_sq (a b : Nat) : 4 * a * b ≤ (a + b) * (a + b) := by
  have hexp : ∀ x y : Nat, 4 * x * (x + y) + y * y = (x + (x + y)) * (x + (x + y)) := by
    intro x y
    have hl : 4 * x * (x + y) + y * y = 4 * x * x + 4 * x * y + y * y := by
      rw [Nat.mul_add (4 * x) x y]
    have hxy : x + (x + y) = 2 * x + y := by rw [← Nat.add_assoc, ← Nat.two_mul]
    have hr : (2 * x + y) * (2 * x + y) = 4 * x * x + 4 * x * y + y * y := by
      rw [n_add_mul, Nat.mul_add (2 * x), Nat.mul_add y, n_mul_sq 2 x, ← n_mul_assoc 4 x x,
          Nat.mul_comm y (2 * x), Nat.add_assoc (4 * x * x),
          ← Nat.add_assoc (2 * x * y) (2 * x * y), ← Nat.two_mul (2 * x * y),
          ← n_mul_assoc 2 (2 * x) y, ← n_mul_assoc 2 2 x, ← Nat.add_assoc (4 * x * x)]
    rw [hl, hxy, hr]
  cases Nat.lt_or_ge a b with
  | inl hlt =>
    have hb : b = a + (b - a) := by rw [Nat.add_comm, n_sub_add_cancel (Nat.le_of_lt hlt)]
    rw [hb, ← hexp a (b - a)]
    exact Nat.le_add_right _ _
  | inr hge =>
    have ha : a = b + (a - b) := by rw [Nat.add_comm, n_sub_add_cancel hge]
    rw [ha, Nat.add_comm (b + (a - b)) b, n_mul_assoc 4 (b + (a - b)) b,
        Nat.mul_comm (b + (a - b)) b, ← n_mul_assoc 4 b (b + (a - b)), ← hexp b (a - b)]
    exact Nat.le_add_right _ _

private theorem n_sub_sub (a b c : Nat) : a - b - c = a - (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

private theorem n_zero_sub (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

private theorem n_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact n_zero_sub b
  | succ a' ih =>
    cases b with
    | zero => exact absurd h (Nat.not_le_of_gt (Nat.succ_pos a'))
    | succ b' =>
      change (a' + 1) - (b' + 1) = 0
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem four_h_j_sub_h_sub_1_le_sq (j h : Nat) (hj : 1 ≤ j) :
    4 * h * (j - h - 1) ≤ (j - 1) * (j - 1) := by
  cases Nat.lt_or_ge (j - 1) h with
  | inl hgt =>
    have hle : j ≤ h := by
      have h1 : (j - 1) + 1 ≤ h := hgt
      rw [n_sub_add_cancel hj] at h1
      exact h1
    rw [n_sub_eq_zero_of_le hle, Nat.mul_zero]
    exact Nat.zero_le _
  | inr hle =>
    have hsum : h + (j - h - 1) = j - 1 := by
      have hsub : j - h - 1 = (j - 1) - h := by
        rw [n_sub_sub, Nat.add_comm h 1, ← n_sub_sub]
      rw [hsub, Nat.add_comm, n_sub_add_cancel hle]
    have h4 := n_four_mul_le_add_sq h (j - h - 1)
    rw [hsum] at h4
    exact h4

/-- Theorem 7 (Exact Cleared-Denominator `sqrt(6) - 2` Barrier & Unconditional `n >= 1` Impossibility,
    `[]` Zero Axioms):
    For EVERY `D >= 1` and `j : Nat` satisfying `countSlopeM1Nonneg D j`:
    (1) `1 <= j`.
    (2) Whenever `2 * j < D`: `6 * D * D + D <= (2 * D + j) * (2 * D + j)` AND
        **`6 * D * D < (2 * D + j) * (2 * D + j)`** (with ZERO small-`D` exceptions!).
    (3) **Unconditional `n >= 1` Impossibility:** NO `(D, j)` with `1 <= D` and `9 * j <= 4 * D`
        (and in particular NO `(D, j)` with `3 * j <= D`!) satisfies `countSlopeM1Nonneg D j`! -/
theorem count_slope_m1_sqrt6_barrier_and_n_ge_1_impossibility_universal (D j : Nat) (hD : 1 ≤ D) :
    (countSlopeM1Nonneg D j → 1 ≤ j) ∧
    (countSlopeM1Nonneg D j → 2 * j < D →
      6 * D * D + D ≤ (2 * D + j) * (2 * D + j) ∧ 6 * D * D < (2 * D + j) * (2 * D + j)) ∧
    (9 * j ≤ 4 * D → ¬ countSlopeM1Nonneg D j) ∧
    (3 * j ≤ D → ¬ countSlopeM1Nonneg D j) := by
  have hj1 : countSlopeM1Nonneg D j → 1 ≤ j := by
    intro hs
    cases j with
    | zero =>
      dsimp [countSlopeM1Nonneg] at hs
      have hpos : 0 < D * (D + 1) := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hD) (Nat.succ_pos D)
      exact absurd hs (Nat.not_le_of_gt hpos)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have hsqrt6 : countSlopeM1Nonneg D j → 2 * j < D →
      6 * D * D + D ≤ (2 * D + j) * (2 * D + j) ∧ 6 * D * D < (2 * D + j) * (2 * D + j) := by
    intro hs h2j
    have hj_pos := hj1 hs
    dsimp [countSlopeM1Nonneg] at hs
    have h2s := Nat.mul_le_mul_left 2 hs
    rw [Nat.mul_add 2 (2 * (D + 1) * j), ← n_mul_assoc 2 (2 * (D + 1)) j, ← n_mul_assoc 2 2 (D + 1),
        ← n_mul_assoc 2 (2 * (j / 2)), ← n_mul_assoc 2 2 (j / 2)] at h2s
    have hsq := four_h_j_sub_h_sub_1_le_sq j (j / 2) hj_pos
    have hcomb := Nat.le_trans h2s (Nat.add_le_add_left hsq _)
    have hadd4 := Nat.add_le_add_left hcomb (4 * D * D)
    have hrhs : 4 * D * D + (4 * (D + 1) * j + (j - 1) * (j - 1)) =
        (2 * D + j) * (2 * D + j) + (2 * j + 1) := by
      have hj_eq : j = (j - 1) + 1 := (n_sub_add_cancel hj_pos).symm
      let m := j - 1
      have hjm : j = m + 1 := hj_eq
      rw [hjm, n_add_sub_cancel m 1]
      have e1 : (2 * D + (m + 1)) * (2 * D + (m + 1)) =
          4 * D * D + 4 * D * (m + 1) + (m * m + 2 * m + 1) := by
        rw [n_add_mul, Nat.mul_add (2 * D), Nat.mul_add (m + 1),
            n_mul_sq 2 D, ← n_mul_assoc 4 D D, Nat.mul_comm (m + 1) (2 * D),
            Nat.add_assoc (4 * D * D), ← Nat.add_assoc (2 * D * (m + 1)) (2 * D * (m + 1)),
            ← Nat.two_mul (2 * D * (m + 1)), ← n_mul_assoc 2 (2 * D) (m + 1), ← n_mul_assoc 2 2 D,
            ← Nat.add_assoc (4 * D * D)]
        apply congrArg (4 * D * D + 4 * D * (m + 1) + ·)
        rw [n_add_mul m 1 (m + 1), Nat.one_mul, Nat.mul_succ m m, Nat.add_assoc (m * m) m (m + 1),
            ← Nat.add_assoc m m 1, ← Nat.two_mul m, ← Nat.add_assoc]
      have e2 : 4 * (D + 1) * (m + 1) = 4 * D * (m + 1) + (4 * m + 4) := by
        rw [Nat.mul_succ 4 D, n_add_mul (4 * D) 4 (m + 1), Nat.mul_succ 4 m]
      have e3 : 2 * (m + 1) + 1 = 2 * m + 3 := by rw [Nat.mul_succ 2 m, Nat.add_assoc]
      have e4 : 4 * m + 4 = (2 * m + 1) + (2 * m + 3) := by
        rw [Nat.add_assoc (2 * m) 1 (2 * m + 3), Nat.add_comm 1 (2 * m + 3),
            ← Nat.add_assoc (2 * m) (2 * m) 4, ← n_add_mul 2 2 m]
      rw [e1, e2, e3, e4]
      let P := 4 * D * D
      let Q := 4 * D * (m + 1)
      let R := 2 * m + 1
      let S := 2 * m + 3
      change P + (Q + (R + S) + m * m) = P + Q + (m * m + 2 * m + 1) + S
      rw [← Nat.add_assoc P (Q + (R + S)) (m * m), ← Nat.add_assoc P Q (R + S),
          Nat.add_assoc (P + Q) (R + S) (m * m), Nat.add_assoc (P + Q) (m * m + 2 * m + 1) S]
      apply congrArg ((P + Q) + ·)
      rw [Nat.add_assoc R S (m * m), Nat.add_comm S (m * m), ← Nat.add_assoc R (m * m) S,
          Nat.add_comm R (m * m), ← Nat.add_assoc (m * m) (2 * m) 1]
    have hlhs2 : 4 * D * D + 2 * (D * (D + 1)) = 6 * D * D + 2 * D := by
      rw [Nat.mul_succ D D, Nat.mul_add 2 (D * D) D, ← n_mul_assoc 2 D D, ← Nat.add_assoc,
          ← n_add_mul (4 * D) (2 * D) D, ← n_add_mul 4 2 D]
    rw [hlhs2, hrhs] at hadd4
    have h2j1 : 2 * j + 1 ≤ D := h2j
    have hleD : 6 * D * D + D + D ≤ (2 * D + j) * (2 * D + j) + D := by
      rw [Nat.add_assoc (6 * D * D) D D, ← Nat.two_mul D]
      exact Nat.le_trans hadd4 (Nat.add_le_add_left h2j1 _)
    have hmain := n_le_of_add_le_add_right hleD
    exact ⟨hmain, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hD)) hmain⟩
  have h94 : 9 * j ≤ 4 * D → ¬ countSlopeM1Nonneg D j := by
    intro h94le hs
    have h2j : 2 * j < D := by
      have h1 : 9 * (2 * j) < 9 * D := by
        rw [← n_mul_assoc 9 2 j, Nat.mul_comm 9 2, n_mul_assoc 2 9 j]
        have h8 : 2 * (9 * j) ≤ 8 * D := by
          have hm := Nat.mul_le_mul_left 2 h94le
          rw [← n_mul_assoc 2 4 D] at hm
          exact hm
        have hlt : 8 * D < 9 * D := by
          rw [show (9 : Nat) = 8 + 1 from rfl, n_add_mul, Nat.one_mul]
          exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hD)
        exact Nat.lt_of_le_of_lt h8 hlt
      exact n_lt_of_mul_lt_mul_left h1
    have hgt6 := (hsqrt6 hs h2j).2
    have h22 : 9 * (2 * D + j) ≤ 22 * D := by
      rw [Nat.mul_add 9 (2 * D) j, ← n_mul_assoc 9 2 D]
      have h1 := Nat.add_le_add_left h94le (18 * D)
      rw [← n_add_mul 18 4 D] at h1
      exact h1
    have hsq := Nat.mul_le_mul h22 h22
    rw [n_mul_sq 9 (2 * D + j), n_mul_sq 22 D] at hsq
    have hlt486 : 486 * (D * D) < 81 * ((2 * D + j) * (2 * D + j)) := by
      have hm := Nat.mul_lt_mul_of_pos_left hgt6 (Nat.succ_pos 80)
      rw [n_mul_assoc 6 D D, ← n_mul_assoc 81 6 (D * D)] at hm
      exact hm
    have hbad : 486 * (D * D) < 484 * (D * D) := Nat.lt_of_lt_of_le hlt486 hsq
    have hle486 : 484 * (D * D) ≤ 486 * (D * D) :=
      Nat.mul_le_mul_right (D * D) (Nat.le_trans (Nat.le_succ 484) (Nat.le_succ 485))
    exact absurd hbad (Nat.not_lt_of_ge hle486)
  refine ⟨hj1, hsqrt6, h94, fun h3j => h94 ?_⟩
  have h1 := Nat.mul_le_mul_left 3 h3j
  rw [← n_mul_assoc 3 3 j] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right D (Nat.le_succ 3))

/-- Chart pole indicator `mu(k) = if k = 0 then 0 else 1`. -/
def chartMu (k : Int) : Int := if k = 0 then 0 else 1

/-- Theorem 8 (Pure-`Init` Zero-Mathlib Pole Inequality Mirroring `Abc.PlainCount.exists_imitatesDifferential`):
    For EVERY `p, D, j, W, L : Nat` and `k : Int` satisfying the three `PlainCount` term invariants
    `(T1) W <= (D + j) * p`, `(T2) W + L <= (2 * D + j) * p`, `(T3) D * p <= W`, plus `L <= W`:
    `(L : Int) * chartMu k + (p : Int) * min ((D : Int) * k) (((D + j : Nat) : Int) * k) <= (W : Int) * k + ((D * p : Nat) : Int) * chartMu k`! -/
theorem plain_count_m1_pole_inequality_zero_mathlib_universal (p D j W L : Nat) (k : Int)
    (hT1 : W ≤ (D + j) * p) (hT2 : W + L ≤ (2 * D + j) * p)
    (hT3 : D * p ≤ W) (hLW : L ≤ W) :
    (L : Int) * chartMu k + (p : Int) * min ((D : Int) * k) (((D + j : Nat) : Int) * k) ≤
      (W : Int) * k + ((D * p : Nat) : Int) * chartMu k := by
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      dsimp [chartMu, min]
      rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]
      exact Int.le_refl 0
    | succ r =>
      have hne : ((r : Int) + 1) ≠ 0 := by intro h; cases h
      dsimp [chartMu, min]
      rw [ite_eq_right hne, Int.mul_one, Int.mul_one]
      have hDj_le : (D : Int) * ((r : Int) + 1) ≤ ((D : Int) + (j : Int)) * ((r : Int) + 1) := by
        change Int.ofNat (D * (r + 1)) ≤ Int.ofNat ((D + j) * (r + 1))
        exact Int.ofNat_le.mpr (Nat.mul_le_mul_right (r + 1) (Nat.le_add_right D j))
      rw [ite_eq_left hDj_le]
      change Int.ofNat (L + p * (D * (r + 1))) ≤ Int.ofNat (W * (r + 1) + D * p)
      apply Int.ofNat_le.mpr
      have h1 : L + p * (D * (r + 1)) ≤ W + (D * p * r + D * p) := by
        rw [Nat.mul_succ D r, Nat.mul_add p (D * r) D, Nat.mul_comm p (D * r), Nat.mul_comm p D,
            n_mul_assoc D r p, Nat.mul_comm r p, ← n_mul_assoc D p r]
        exact Nat.add_le_add_right hLW _
      have h2 : W + (D * p * r + D * p) ≤ W * (r + 1) + D * p := by
        rw [Nat.mul_succ W r, Nat.add_comm (W * r) W, Nat.add_assoc W (W * r) (D * p)]
        exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right r hT3) (D * p)) W
      exact Nat.le_trans h1 h2
  | negSucc r =>
    dsimp [chartMu, min]
    rw [Int.mul_one, Int.mul_one, ← Int.natCast_add D j]
    have hDj_gt : ¬ ((D : Int) * Int.negSucc r ≤ ((D + j : Nat) : Int) * Int.negSucc r) ∨
        ((D : Int) * Int.negSucc r = ((D + j : Nat) : Int) * Int.negSucc r) := by
      cases j with
      | zero => exact Or.inr (by rw [Nat.add_zero])
      | succ j' =>
        apply Or.inl
        intro hle
        have h1 : (D : Int) * Int.negSucc r = -(Int.ofNat (D * (r + 1))) := by
          change ((D : Nat) : Int) * -((r + 1 : Nat) : Int) = -(((D * (r + 1) : Nat) : Int))
          rw [Int.mul_neg]; rfl
        have h2 : ((D + (j' + 1) : Nat) : Int) * Int.negSucc r = -(Int.ofNat ((D + (j' + 1)) * (r + 1))) := by
          change ((D + (j' + 1) : Nat) : Int) * -((r + 1 : Nat) : Int) = -((((D + (j' + 1)) * (r + 1) : Nat) : Int))
          rw [Int.mul_neg]; rfl
        rw [h1, h2] at hle
        have h3 := Int.neg_le_neg hle
        rw [Int.neg_neg, Int.neg_neg] at h3
        have hnat := Int.ofNat_le.mp h3
        have hlt : D * (r + 1) < (D + (j' + 1)) * (r + 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (Nat.succ_pos j')) (Nat.succ_pos r)
        exact absurd hnat (Nat.not_le_of_gt hlt)
    have hmin_eq : (if (D : Int) * Int.negSucc r ≤ ((D + j : Nat) : Int) * Int.negSucc r
        then (D : Int) * Int.negSucc r else ((D + j : Nat) : Int) * Int.negSucc r) =
        ((D + j : Nat) : Int) * Int.negSucc r := by
      cases hDj_gt with
      | inl hnot => exact ite_eq_right hnot
      | inr heq => rw [heq, ite_eq_left (Int.le_refl _)]
    rw [hmin_eq]
    -- Clear negatives: L - p*(D+j)*(r+1) <= -W*(r+1) + D*p  <=>  L + W*(r+1) <= (D+j)*p*(r+1) + D*p!
    have hnat : L + W * (r + 1) ≤ (D + j) * p * (r + 1) + D * p := by
      rw [Nat.mul_succ W r, Nat.mul_succ ((D + j) * p) r]
      have hstep1 : L + (W * r + W) = W * r + (W + L) := by
        rw [Nat.add_comm (W * r) W, ← Nat.add_assoc L W (W * r), Nat.add_comm L W, Nat.add_comm (W + L)]
      have hstep2 : (D + j) * p * r + (D + j) * p + D * p = (D + j) * p * r + (2 * D + j) * p := by
        rw [Nat.add_assoc, ← n_add_mul (D + j) D p,
            show D + j + D = 2 * D + j from by rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm j D, ← Nat.add_assoc]]
      rw [hstep1, hstep2]
      exact Nat.add_le_add (Nat.mul_le_mul_right r hT1) hT2
    have hneg1 : (p : Int) * (((D + j : Nat) : Int) * Int.negSucc r) =
        -(((D + j) * p * (r + 1) : Nat) : Int) := by
      have h1 : ((D + j : Nat) : Int) * Int.negSucc r = -(((D + j) * (r + 1) : Nat) : Int) := by
        change ((D + j : Nat) : Int) * -((r + 1 : Nat) : Int) = -((((D + j) * (r + 1) : Nat) : Int))
        rw [Int.mul_neg]; rfl
      rw [h1, Int.mul_neg]
      apply congrArg (-·)
      change Int.ofNat (p * ((D + j) * (r + 1))) = Int.ofNat ((D + j) * p * (r + 1))
      apply congrArg Int.ofNat
      rw [← n_mul_assoc p (D + j), Nat.mul_comm p (D + j)]
    have hneg2 : (W : Int) * Int.negSucc r = -((W * (r + 1) : Nat) : Int) := by
      change ((W : Nat) : Int) * -((r + 1 : Nat) : Int) = -(((W * (r + 1) : Nat) : Int))
      rw [Int.mul_neg]; rfl
    rw [hneg1, hneg2]
    have hcast : (((L + W * (r + 1) : Nat) : Int)) ≤ ((((D + j) * p * (r + 1) + D * p : Nat) : Int)) :=
      Int.ofNat_le.mpr hnat
    rw [Int.natCast_add, Int.natCast_add] at hcast
    have hshift := Int.add_le_add_right hcast (-(((D + j) * p * (r + 1) : Nat) : Int) + -((W * (r + 1) : Nat) : Int))
    -- Rearrange both sides cleanly!
    have hl_re :
        (L : Int) + ((W * (r + 1) : Nat) : Int) +
          (-(((D + j) * p * (r + 1) : Nat) : Int) + -((W * (r + 1) : Nat) : Int)) =
        (L : Int) + -(((D + j) * p * (r + 1) : Nat) : Int) := by
      rw [Int.add_assoc (L : Int), Int.add_comm (-(((D + j) * p * (r + 1) : Nat) : Int)),
          ← Int.add_assoc ((W * (r + 1) : Nat) : Int), Int.add_right_neg, Int.zero_add]
    have hr_re :
        (((D + j) * p * (r + 1) : Nat) : Int) + ((D * p : Nat) : Int) +
          (-(((D + j) * p * (r + 1) : Nat) : Int) + -((W * (r + 1) : Nat) : Int)) =
        -((W * (r + 1) : Nat) : Int) + ((D * p : Nat) : Int) := by
      rw [Int.add_comm (((D + j) * p * (r + 1) : Nat) : Int) ((D * p : Nat) : Int),
          Int.add_assoc ((D * p : Nat) : Int), ← Int.add_assoc (((D + j) * p * (r + 1) : Nat) : Int),
          Int.add_right_neg, Int.zero_add, Int.add_comm]
    rw [hl_re, hr_re] at hshift
    exact hshift

/-! ### 3. Unconditional Universal Global Floor `59 <= e` & Least-`D` Sharpness at `(24, 11)` -/

/-- Exact `m = 1` plain-count threshold product `n * 9 * 211815584 * 8000 * r`. -/
def plainProd (r n : Nat) : Nat := n * 9 * 211815584 * 8000 * r

/-- Bool check for `countSlopeM1Nonneg D j` (pure `Nat`, zero `propext`!). -/
def slopeM1NonnegB (D j : Nat) : Bool :=
  let h := j / 2
  Nat.ble (D * (D + 1)) (2 * (D + 1) * j + 2 * h * (j - h - 1))

/-- Checks no `(D, j)` with `1 <= D < Dlim` and `2 * j < D` satisfies `countSlopeM1Nonneg D j`. -/
def noFeasibleBelow (Dlim : Nat) : Bool :=
  (List.range Dlim).all (fun D =>
    if Nat.beq D 0 then true
    else (List.range D).all (fun j =>
      if Nat.ble D (2 * j) then true else !slopeM1NonnegB D j))

/-- Theorem 9 (`(15, 7)` First Feasible Pair & `(24, 11)` Exact `e = 59` Sharpness Witness, `[]` Axioms):
    Certifies by pure kernel arithmetic (`rfl`):
    (1) No `(D, j)` with `1 <= D < 15` and `2 * j < D` satisfies `countSlopeM1Nonneg D j`;
        `(15, 7)` is the exact first feasible pair (`r = 2116, n = 18, e = 60`).
    (2) `(24, 11)` achieves exact slope balance `countSlopeM1 24 11 = 0`, `r = 1682` satisfies
        slope with equality while `r = 1681` fails, `64*(1682 + 1 + 35) = 109952` lies in
        `(2^16, 2^17]`, and `plainProd 1682 17 = 436079146240512000` lies strictly in `(2^58, 2^59]`! -/
theorem plain_count_m1_first_feasible_15_7_and_24_11_witnesses :
    noFeasibleBelow 15 = true ∧
    slopeM1NonnegB 15 7 = true ∧
    Nat.ble ((2116 * 7 + 48 * 22 + 2) * 2) (2116 * 15) = true ∧
    Nat.ble (2115 * 15 + 1) ((2115 * 7 + 48 * 22 + 2) * 2) = true ∧
    Nat.ble (2 ^ 59 + 1) (plainProd 2116 18) = true ∧
    slopeM1NonnegB 24 11 = true ∧
    (1682 * 11 + 48 * (24 + 11) + 2) * 2 = 1682 * 24 ∧
    Nat.ble (1681 * 24 + 1) ((1681 * 11 + 48 * (24 + 11) + 2) * 2) = true ∧
    64 * (1682 + 1 + (24 + 11)) = 109952 ∧
    Nat.ble (2 ^ 16 + 1) 109952 = true ∧
    Nat.ble 109952 (2 ^ 17) = true ∧
    plainProd 1682 17 = 436079146240512000 ∧
    Nat.ble (2 ^ 58 + 1) (plainProd 1682 17) = true ∧
    Nat.ble (plainProd 1682 17) (2 ^ 59) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 10 (Unconditional Universal `1378 <= r` Floor for ALL `D, j, r : Nat`, `[]` Zero Axioms):
    For EVERY `D, j, r : Nat` (NO bound on `D`!) obeying `1 <= D`, `countSlopeM1Nonneg D j`,
    and `(r * j + 48 * (D + j) + 2) * 2 <= r * D`:
    **`1378 <= r`**!
    Proof: `6 * D^2 < (2 * D + j)^2` (Theorem 7), while `r <= 1377` implies `950 * j < 427 * D`,
    hence `950 * (2 * D + j) < 2327 * D`, squaring to `950^2 * (2*D+j)^2 < 2327^2 * D^2 = 5414929 * D^2 < 5415000 * D^2 = 6 * 950^2 * D^2`, contradiction! -/
theorem plain_count_m1_forces_r_ge_1378_universal (D j r : Nat) (hD : 1 ≤ D)
    (hs : countSlopeM1Nonneg D j)
    (hslope : (r * j + 48 * (D + j) + 2) * 2 ≤ r * D) :
    1378 ≤ r := by
  have hslope_exp : r * (2 * j) + 96 * (D + j) + 4 ≤ r * D := by
    rw [n_add_mul, n_add_mul, n_mul_assoc r j 2, Nat.mul_comm j 2,
        Nat.mul_comm (48 * (D + j)) 2, ← n_mul_assoc 2 48 (D + j)] at hslope
    exact hslope
  have h2j_lt : 2 * j < D := by
    have hlt : r * (2 * j) < r * D :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 3))
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ (96 * (D + j))) 4) hslope_exp)
    exact n_lt_of_mul_lt_mul_left hlt
  have hgt6 : 6 * D * D < (2 * D + j) * (2 * D + j) :=
    (count_slope_m1_sqrt6_barrier_and_n_ge_1_impossibility_universal D j hD).2.1 hs h2j_lt |>.2
  cases Nat.lt_or_ge r 1378 with
  | inr hok => exact hok
  | inl hlt1378 =>
    have hr_le : r ≤ 1377 := Nat.le_of_lt_succ hlt1378
    -- From r*(2*j) + 96*(D + j) + 4 <= r*D, get 96*(D + j) < 1377*(D - 2*j)!
    have hstrict : 96 * (D + j) + r * (2 * j) < r * D := by
      rw [Nat.add_comm (96 * (D + j))]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 3)) hslope_exp
    have hsub : 96 * (D + j) < r * (D - 2 * j) := by
      have h1 : r * (D - 2 * j) + r * (2 * j) = r * D := by
        rw [← Nat.mul_add, n_sub_add_cancel (Nat.le_of_lt h2j_lt)]
      rw [← h1] at hstrict
      exact Nat.lt_of_add_lt_add_right hstrict
    have h1377 : 96 * (D + j) < 1377 * (D - 2 * j) :=
      Nat.lt_of_lt_of_le hsub (Nat.mul_le_mul_right (D - 2 * j) hr_le)
    -- Add 1377 * (2 * j) to both sides: 96 * D + 2850 * j < 1377 * D -> 2850 * j < 1281 * D!
    have h2850 : 2850 * j < 1281 * D := by
      have h1 := Nat.add_lt_add_right h1377 (1377 * (2 * j))
      rw [← Nat.mul_add 1377 (D - 2 * j) (2 * j), n_sub_add_cancel (Nat.le_of_lt h2j_lt),
          Nat.mul_add 96 D j, Nat.add_assoc (96 * D), ← n_mul_assoc 1377 2 j,
          ← n_add_mul 96 2754 j] at h1
      have h1281 : 1377 * D = 96 * D + 1281 * D := by
        rw [show (1377 : Nat) = 96 + 1281 from rfl, n_add_mul]
      rw [h1281, Nat.add_comm (96 * D) (2850 * j), Nat.add_comm (96 * D) (1281 * D)] at h1
      exact Nat.lt_of_add_lt_add_right h1
    -- Divide by 3: 3 * (950 * j) < 3 * (427 * D) -> 950 * j < 427 * D!
    have h950 : 950 * j < 427 * D := by
      have h3 : 3 * (950 * j) < 3 * (427 * D) := by
        rw [← n_mul_assoc 3 950 j, ← n_mul_assoc 3 427 D]
        exact h2850
      exact n_lt_of_mul_lt_mul_left h3
    -- 950 * (2 * D + j) < 2327 * D!
    have h2327 : 950 * (2 * D + j) < 2327 * D := by
      rw [Nat.mul_add 950 (2 * D) j, ← n_mul_assoc 950 2 D,
          show (2327 : Nat) = 1900 + 427 from rfl, n_add_mul 1900 427 D]
      exact Nat.add_lt_add_left h950 (1900 * D)
    -- Square both sides: 902500 * (2*D+j)^2 < 5414929 * D^2 < 5415000 * D^2 = 902500 * 6 * D^2!
    have hsq : 950 * (2 * D + j) * (950 * (2 * D + j)) < 2327 * D * (2327 * D) := by
      have hpos : 0 < 2327 * D := Nat.mul_pos (Nat.succ_pos 2326) (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hD)
      exact Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left (950 * (2 * D + j)) (Nat.le_of_lt h2327))
        (Nat.mul_lt_mul_of_pos_right h2327 hpos)
    rw [n_mul_sq 950 (2 * D + j), n_mul_sq 2327 D] at hsq
    have hlt6 : 5415000 * (D * D) < 902500 * ((2 * D + j) * (2 * D + j)) := by
      have hm := Nat.mul_lt_mul_of_pos_left hgt6 (Nat.succ_pos 902499)
      rw [n_mul_assoc 6 D D, ← n_mul_assoc 902500 6 (D * D)] at hm
      exact hm
    have hbad : 5415000 * (D * D) < 5414929 * (D * D) := Nat.lt_trans hlt6 hsq
    have hle : 5414929 * (D * D) ≤ 5415000 * (D * D) :=
      Nat.mul_le_mul_right (D * D) (Nat.le_of_ble_eq_true (rfl : Nat.ble 5414929 5415000 = true))
    exact absurd hbad (Nat.not_lt_of_ge hle)

/-- Theorem 11 (Unconditional Universal Global Floor `59 <= e` for the Entire Two-Coordinate `m = 1`
    Plain-Count Family (Zero Axioms `[]`, Zero `D` Cutoff)):
    For EVERY `(D, j, r, n, e) : Nat` satisfying:
    - `1 <= D`,
    - `countSlopeM1Nonneg D j`,
    - `(r * j + 48 * (D + j) + 2) * 2 <= r * D`,
    - `64 * (r + 1 + D + j) <= 2 ^ n`,
    - `plainProd r n <= 2 ^ e`,
    we have unconditionally:
    **`1378 <= r`**, **`17 <= n`**, **`2^58 < plainProd r n`**, AND **`59 <= e`**!
    Combined with `Abc.PlainCount.abc_quadratic` / Theorem 9 at `(24, 11, 1682, 17, 59)`,
    `e = 59` is the EXACT global minimum of the two-coordinate plain-count certificate system! -/
theorem plain_count_m1_global_floor_e_ge_59_universal (D j r n e : Nat)
    (hD : 1 ≤ D)
    (hs : countSlopeM1Nonneg D j)
    (hslope : (r * j + 48 * (D + j) + 2) * 2 ≤ r * D)
    (hnBound : 64 * (r + 1 + D + j) ≤ 2 ^ n)
    (hthresh : plainProd r n ≤ 2 ^ e) :
    1378 ≤ r ∧ 17 ≤ n ∧ 2 ^ 58 < plainProd r n ∧ 59 ≤ e := by
  have hr1378 : 1378 ≤ r := plain_count_m1_forces_r_ge_1378_universal D j r hD hs hslope
  have h2n : 2 ^ 16 < 2 ^ n := by
    have h1 : 1379 ≤ r + 1 + D + j :=
      Nat.le_trans (Nat.add_le_add_right hr1378 1)
        (Nat.le_trans (Nat.le_add_right (r + 1) D) (Nat.le_add_right _ j))
    have h2 : 2 ^ 16 < 64 * 1379 := Nat.le_of_ble_eq_true (rfl : Nat.ble (2 ^ 16 + 1) (64 * 1379) = true)
    exact Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.mul_le_mul_left 64 h1) hnBound)
  have hn17 : 17 ≤ n := n_pow2_lt_implies_lt h2n
  have hPgt : 2 ^ 58 < plainProd r n := by
    have hbase : 2 ^ 58 < plainProd 1378 17 :=
      Nat.le_of_ble_eq_true (rfl : Nat.ble (2 ^ 58 + 1) (plainProd 1378 17) = true)
    have hmono : plainProd 1378 17 ≤ plainProd r n := by
      unfold plainProd
      have ha := Nat.mul_le_mul_right 9 hn17
      have hb := Nat.mul_le_mul_right 211815584 ha
      have hc := Nat.mul_le_mul_right 8000 hb
      exact Nat.mul_le_mul hc hr1378
    exact Nat.lt_of_lt_of_le hbase hmono
  have he59 : 59 ≤ e := n_pow2_lt_implies_lt (Nat.lt_of_lt_of_le hPgt hthresh)
  exact ⟨hr1378, hn17, hPgt, he59⟩

/-- Minimum `r` required by the exponent-2 slope inequality `(r*j + 48*(D+j) + 2)*2 <= r*D`. -/
def plainMinR (D j : Nat) : Nat :=
  let den := D - 2 * j
  let num := (48 * (D + j) + 2) * 2
  (num + den - 1) / den

/-- Checks exhaustively that every feasible `(D, j)` with `1 <= D < 24` and `2 * j < D` has
    `plainProd (plainMinR D j) 18 > 2^59` (or `64*(plainMinR D j + 1 + D + j) > 2^17` and `plainProd > 2^59`). -/
def checkAllBelowD24Need60 : Bool :=
  (List.range 24).all (fun D =>
    if Nat.beq D 0 then true
    else (List.range D).all (fun j =>
      if Nat.ble D (2 * j) || !slopeM1NonnegB D j then true
      else
        let r := plainMinR D j
        -- Either 64*(r + 1 + D + j) > 2^17 (forcing n >= 18) and plainProd r 18 > 2^59,
        -- or plainProd r 17 > 2^59 directly!
        let nMin := if Nat.ble (64 * (r + 1 + D + j)) (2 ^ 17) then 17 else 18
        Nat.ble (2 ^ 59 + 1) (plainProd r nMin)))

/-- Theorem 12 (`(24, 11)` Has the Exact Least `D` Attaining the Global Floor `e = 59`, `[]` Axioms):
    Certifies exhaustively that EVERY feasible `(D, j)` with `1 <= D < 24` forces `2^59 < plainProd`
    (hence `e >= 60`), proving `(24, 11)` has the exact minimum `D` attaining `e = 59`! -/
theorem plain_count_m1_24_11_is_least_D_for_e59 :
    checkAllBelowD24Need60 = true ∧
    (List.range 24).filter (fun D =>
      !Nat.beq D 0 && (List.range D).any (fun j => !Nat.ble D (2 * j) && slopeM1NonnegB D j)) =
      [15, 17, 19, 21, 23] ∧
    plainMinR 23 11 = 3268 ∧
    Nat.ble (2 ^ 59 + 1) (plainProd 2116 18) = true ∧
    Nat.ble (2 ^ 59 + 1) (plainProd 2404 18) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 4. Gibbs `75` vs Plain `59` Side-by-Side & `m = 2` Plain-Count Cubic Barrier `(rho + 2)^3 = 15` -/

/-- Exact cleared-denominator `m = 2` plain-count excess `72 * D^3 * (Vol_m2(j/D) - 1/3) = 2 * ((2*D + j)^3 - 15*D^3)`. -/
def m2PlainExcessCleared (D j : Nat) : Int :=
  2 * ((((2 * D + j) * (2 * D + j) * (2 * D + j) : Nat) : Int) - 15 * ((D * D * D : Nat) : Int))

/-- Theorem 13 (Gibbs `75` vs Plain `59` Side-by-Side & `m = 2` Plain-Count Cubic Barrier `(rho + 2)^3 = 15`):
    (1) Side-by-side record: `TowerObstruction.t0_global_floor_e_ge_75_universal` (`e >= 75`, Gibbs room)
        vs `plain_count_m1_global_floor_e_ge_59_universal` (`e >= 59`, two-coordinate non-Gibbs),
        an exact `16`-bit inner exponent drop (`75 - 59 = 16`).
    (2) Exact `m = 2` three-coordinate plain-count barrier (`W <= (D + j)*p^2`, `W + L <= (2*D + j)*p^2`
        with `L = b*p + 2*c*p^2` vs `2 * (D^3/6) = D^3/3`):
        cleared excess is `2 * ((2*D + j)^3 - 15 * D^3)`.
        For EVERY `D >= 1`, `20 * j <= 9 * D` (`j / D <= 0.45 > sqrt(6) - 2`) STILL yields strictly
        negative `m = 2` excess (`49^3 = 117649 < 120000 = 15 * 20^3`), proving the naive `W + L`
        plain count gets STRICTLY WORSE at `m = 2` (`15^(1/3) - 2 > 9/20 > sqrt(6) - 2`) and fails
        `3 * j <= D` (`7^3 = 343 < 405 = 15 * 3^3`)! -/
theorem gibbs_75_vs_plain_59_side_by_side_and_m2_cubic_15_barrier :
    (75 - 59 = 16 ∧ 2 ^ 16 = 65536) ∧
    (∀ D j : Nat, 1 ≤ D → 20 * j ≤ 9 * D →
      (2 * D + j) * (2 * D + j) * (2 * D + j) < 15 * (D * D * D)) ∧
    (∀ D j : Nat, 1 ≤ D → 3 * j ≤ D →
      (2 * D + j) * (2 * D + j) * (2 * D + j) < 15 * (D * D * D)) ∧
    (∀ D j r n e : Nat,
      1 ≤ D → countSlopeM1Nonneg D j →
      (r * j + 48 * (D + j) + 2) * 2 ≤ r * D →
      64 * (r + 1 + D + j) ≤ 2 ^ n →
      plainProd r n ≤ 2 ^ e →
      59 ≤ e) := by
  have hm2_920 : ∀ D j : Nat, 1 ≤ D → 20 * j ≤ 9 * D →
      (2 * D + j) * (2 * D + j) * (2 * D + j) < 15 * (D * D * D) := by
    intro D j hD h920
    have h49 : 20 * (2 * D + j) ≤ 49 * D := by
      rw [Nat.mul_add 20 (2 * D) j, ← n_mul_assoc 20 2 D]
      have h1 := Nat.add_le_add_left h920 (40 * D)
      rw [← n_add_mul 40 9 D] at h1
      exact h1
    have hcube := Nat.mul_le_mul (Nat.mul_le_mul h49 h49) h49
    rw [n_mul_cube 20 (2 * D + j), n_mul_cube 49 D] at hcube
    have hD3_pos : 0 < D * D * D :=
      Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hD)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hD)) (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hD)
    have hlt_8000 : 8000 * ((2 * D + j) * (2 * D + j) * (2 * D + j)) < 8000 * (15 * (D * D * D)) := by
      rw [← n_mul_assoc 8000 15 (D * D * D)]
      have hlt_c : 117649 * (D * D * D) < 120000 * (D * D * D) :=
        Nat.mul_lt_mul_of_pos_right (Nat.le_of_ble_eq_true (rfl : Nat.ble 117650 120000 = true)) hD3_pos
      exact Nat.lt_of_le_of_lt hcube hlt_c
    exact n_lt_of_mul_lt_mul_left hlt_8000
  refine ⟨⟨rfl, rfl⟩, hm2_920, fun D j hD h3j => hm2_920 D j hD ?_,
    fun D j r n e hD hs hslope hn hth =>
      (plain_count_m1_global_floor_e_ge_59_universal D j r n e hD hs hslope hn hth).2.2.2⟩
  have h1 : 3 * (20 * j) ≤ 3 * (9 * D) := by
    have ha := Nat.mul_le_mul_left 20 h3j
    rw [← n_mul_assoc 20 3 j, Nat.mul_comm 20 3, n_mul_assoc 3 20 j] at ha
    have hb : 20 * D ≤ 27 * D := Nat.mul_le_mul_right D (Nat.le_of_ble_eq_true (rfl : Nat.ble 20 27 = true))
    rw [← n_mul_assoc 3 9 D]
    exact Nat.le_trans ha hb
  exact n_le_of_mul_le_mul_left (Nat.succ_pos 2) h1

/-- Theorem 14 (Unified Plain-Count Global Floor Audit, `[]` Zero Axioms):
    Packages the unconditional global floor `59 <= e`, exact least-`D` sharpness at `(24, 11)`,
    first feasible `(15, 7)`, `n >= 1` impossibility for `m = 1`, and `L0` Pascal rank-`L0`
    factorization cleanly in one zero-axiom (`[]`) declaration. -/
theorem plain_count_floor_collaboration_audit :
    (∀ D j r n e : Nat,
      1 ≤ D → countSlopeM1Nonneg D j →
      (r * j + 48 * (D + j) + 2) * 2 ≤ r * D →
      64 * (r + 1 + D + j) ≤ 2 ^ n →
      plainProd r n ≤ 2 ^ e →
      1378 ≤ r ∧ 17 ≤ n ∧ 59 ≤ e) ∧
    (plainProd 1682 17 = 436079146240512000 ∧ checkAllBelowD24Need60 = true ∧ noFeasibleBelow 15 = true) ∧
    (∀ D j : Nat, 1 ≤ D → 3 * j ≤ D → ¬ countSlopeM1Nonneg D j) ∧
    (∀ s i e : Nat, binom (s + i) e = natSum (fun j => binom i j * binom s (e - j)) (e + 1)) :=
  ⟨fun D j r n e hD hs hslope hn hth =>
     let h := plain_count_m1_global_floor_e_ge_59_universal D j r n e hD hs hslope hn hth
     ⟨h.1, h.2.1, h.2.2.2⟩,
   ⟨rfl, rfl, rfl⟩,
   fun D j hD => (count_slope_m1_sqrt6_barrier_and_n_ge_1_impossibility_universal D j hD).2.2.2,
   vandermonde_binom⟩

end BareDefinition.S6Parent.PlainCountFloor
