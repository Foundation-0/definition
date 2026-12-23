namespace BareDefinition.PiBase

/-! ## 2. Finite Wallis product -/

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Pascal binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp [binom, ih k (by omega), ih (k + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [binom, ih, binom_eq_zero_of_lt n (n + 1) (by omega)]

theorem binom_mul_fact : ∀ n k : Nat, k ≤ n →
    binom n k * fact k * fact (n - k) = fact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [binom, fact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have hkeq : k = n := by omega
        subst hkeq
        simp [binom, binom_self, binom_eq_zero_of_lt k (k + 1) (by omega), fact]
      · have hk1 : k ≤ n := by omega
        have hk2 : k + 1 ≤ n := by omega
        have ih1 := ih k hk1
        have ih2 := ih (k + 1) hk2
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - (k + 1) + 1 := by omega
        rw [hsub1] at ih1
        rw [hsub2]
        simp only [binom, fact] at ih1 ih2 ⊢
        have hcalc1 :
            binom n k * ((k + 1) * fact k) * ((n - (k + 1) + 1) * fact (n - (k + 1))) =
              (k + 1) * (binom n k * fact k * ((n - (k + 1) + 1) * fact (n - (k + 1)))) := by
          grind
        have hcalc2 :
            binom n (k + 1) * ((k + 1) * fact k) * ((n - (k + 1) + 1) * fact (n - (k + 1))) =
              (n - (k + 1) + 1) * (binom n (k + 1) * ((k + 1) * fact k) * fact (n - (k + 1))) := by
          grind
        rw [Nat.add_mul, Nat.add_mul, hcalc1, hcalc2, ih1, ih2]
        have hsum : k + 1 + (n - (k + 1) + 1) = n + 1 := by omega
        grind

theorem centralBinom_pos (m : Nat) : 0 < binom (2 * m) m := by
  have h := binom_mul_fact (2 * m) m (by omega)
  have hf := fact_pos (2 * m)
  by_cases hz : binom (2 * m) m = 0
  · rw [hz] at h
    simp at h
    omega
  · omega

/-- Exact central binomial step recurrence:
`(m + 1) * C(2(m+1), m+1) = 2 * (2m + 1) * C(2m, m)`. -/
theorem centralBinom_step (m : Nat) :
    (m + 1) * binom (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * binom (2 * m) m := by
  have h1 := binom_mul_fact (2 * m) m (by omega)
  have h2 := binom_mul_fact (2 * (m + 1)) (m + 1) (by omega)
  have hsub1 : 2 * m - m = m := by omega
  have hsub2 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hf2 : fact (2 * (m + 1)) = (2 * m + 2) * ((2 * m + 1) * fact (2 * m)) := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, fact, fact]
  rw [hf2, ← h1] at h2
  have hfm : fact (m + 1) = (m + 1) * fact m := rfl
  rw [hfm] at h2
  have hfac : 0 < (m + 1) * fact m * fact m :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (fact_pos m)) (fact_pos m)
  have hlhs :
      binom (2 * (m + 1)) (m + 1) * ((m + 1) * fact m) * ((m + 1) * fact m) =
        ((m + 1) * binom (2 * (m + 1)) (m + 1)) * ((m + 1) * fact m * fact m) := by
    grind
  have hrhs :
      (2 * m + 2) * ((2 * m + 1) * (binom (2 * m) m * fact m * fact m)) =
        (2 * (2 * m + 1) * binom (2 * m) m) * ((m + 1) * fact m * fact m) := by
    grind
  rw [hlhs, hrhs] at h2
  exact Nat.eq_of_mul_eq_mul_right hfac h2

/-- Partial Wallis product `∏_{k=1}^m (4k² / (4k² - 1))`. -/
def wallisProd : Nat → Rat
  | 0 => 1
  | m + 1 =>
    let k : Rat := (m + 1 : Nat)
    wallisProd m * ((4 * k * k) / (4 * k * k - 1))

private theorem nat_cast_ne_zero_of_pos {n : Nat} (hn : 0 < n) : ((n : Nat) : Rat) ≠ 0 := by
  intro h0
  have : n = 0 := by exact_mod_cast h0
  omega

/-- **Finite Wallis product:**
`∏_{k=1}^m (4k² / (4k² - 1)) = 16^m / ((2m + 1) * C(2m, m)²)`.
The proof uses only factorials and rational arithmetic. -/
theorem wallis_closed_form (m : Nat) :
    wallisProd m =
      ((16 ^ m : Nat) : Rat) / (((2 * m + 1) * binom (2 * m) m * binom (2 * m) m : Nat) : Rat) := by
  induction m with
  | zero =>
    simp [wallisProd, binom]
    grind
  | succ m ih =>
    unfold wallisProd
    rw [ih]
    have hstep := centralBinom_step m
    have hc_pos : 0 < binom (2 * m) m := centralBinom_pos m
    have hc1_pos : 0 < binom (2 * (m + 1)) (m + 1) := centralBinom_pos (m + 1)
    have hstep_rat :
        (((m + 1 : Nat) : Rat) * ((binom (2 * (m + 1)) (m + 1) : Nat) : Rat)) =
          (2 * (2 * (m : Rat) + 1)) * ((binom (2 * m) m : Nat) : Rat) := by
      have hcast : (((m + 1) * binom (2 * (m + 1)) (m + 1) : Nat) : Rat) =
          (((2 * (2 * m + 1) * binom (2 * m) m : Nat) : Rat)) :=
        congrArg (fun n : Nat => (n : Rat)) hstep
      push_cast at hcast
      grind
    have hd1 : (((2 * m + 1) * binom (2 * m) m * binom (2 * m) m : Nat) : Rat) ≠ 0 :=
      nat_cast_ne_zero_of_pos (Nat.mul_pos (Nat.mul_pos (by omega) hc_pos) hc_pos)
    have hd2_eq : 4 * ((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat) - 1 =
        (((2 * m + 1) * (2 * m + 3) : Nat) : Rat) := by
      push_cast
      grind
    have hd2 : (4 * ((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat) - 1) ≠ 0 := by
      rw [hd2_eq]
      exact nat_cast_ne_zero_of_pos (Nat.mul_pos (by omega) (by omega))
    have hd3 : (((2 * (m + 1) + 1) * binom (2 * (m + 1)) (m + 1) * binom (2 * (m + 1)) (m + 1) : Nat) : Rat) ≠ 0 :=
      nat_cast_ne_zero_of_pos (Nat.mul_pos (Nat.mul_pos (by omega) hc1_pos) hc1_pos)
    have hpow : ((16 ^ (m + 1) : Nat) : Rat) = 16 * ((16 ^ m : Nat) : Rat) := by
      rw [Nat.pow_succ]
      push_cast
      grind
    rw [hpow]
    push_cast at hstep_rat hd1 hd2 hd3 ⊢
    grind

/-! ## Coprime powers -/

private theorem coprime_pow_left {p q : Nat} (h : Nat.gcd p q = 1) :
    ∀ a : Nat, Nat.gcd (p ^ a) q = 1 := by
  intro a
  induction a with
  | zero => exact Nat.gcd_one_left q
  | succ a ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left ih h

private theorem coprime_pow_both {p q : Nat} (h : Nat.gcd p q = 1) (a b : Nat) :
    Nat.gcd (p ^ a) (q ^ b) = 1 := by
  have h1 : Nat.gcd (p ^ a) q = 1 := coprime_pow_left h a
  have h2 : Nat.gcd q (p ^ a) = 1 := by rw [Nat.gcd_comm]; exact h1
  have h3 : Nat.gcd (q ^ b) (p ^ a) = 1 := coprime_pow_left h2 b
  rw [Nat.gcd_comm]
  exact h3

/-- A positive power of a natural number above one differs from any power of a coprime base. -/
theorem coprime_pow_ne_pow {p q a b : Nat} (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hcop : Nat.gcd p q = 1) : p ^ a ≠ q ^ b := by
  intro heq
  have hg : Nat.gcd (p ^ a) (q ^ b) = 1 := coprime_pow_both hcop a b
  rw [heq, Nat.gcd_self] at hg
  rw [← heq] at hg
  have hge : 2 ≤ p ^ a := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  omega

end BareDefinition.PiBase
