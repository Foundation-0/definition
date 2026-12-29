import WittPoleSpectrum.PoleDimension

/-!
# Theorem A: Witt-stable levels are exactly the superadditive ones

Digits `0, …, m`, levels `ℓ_j ≥ 0` with `q_j = ℓ_j / p^j`. Superadditivity
`q_i + q_j ≤ q_{i+j}` is stated without division as `p^j ℓ_i + p^i ℓ_j ≤ ℓ_{i+j}`.

Monomials in the digits of two input vectors are lists of `((input, digit), exponent)`.
The digit-`k` polynomials of Witt arithmetic are modelled by their monomial shapes:

* **sum shape**: digits `≤ k` and weight `∑ e p^n = p^k` (the sum polynomial `S_k` is isobaric
  of weight `p^k` in digits `≤ k`);
* **product shape**: `∏ (x_i^{p^j} y_j^{p^i})^{e_{ij}}` with `i + j ≤ k` and
  `∑ e_{ij} p^{i+j} = p^k` (the product `∑ V^{i+j}[x_i^{p^j} y_j^{p^i}]` summed through `S_k`).

The single pair `x_i^{p^j} y_j^{p^i}` is a product-shape monomial of digit `i + j`.
-/

namespace WittPoleSpectrum

/-! ## Monomials, level and weight -/

/-- A variable: input vector (`false` = `x`, `true` = `y`) and digit. -/
abbrev WVar := Bool × Nat

/-- A monomial: list of (variable, exponent). -/
abbrev WMono := List (WVar × Nat)

/-- Level `∑ e ℓ_n` (additive in the exponents). -/
def level (ℓ : Nat → Nat) (μ : WMono) : Nat := μ.foldr (fun v acc => v.2 * ℓ v.1.2 + acc) 0

/-- Isobaric weight `∑ e p^n`. -/
def weight (p : Nat) (μ : WMono) : Nat := μ.foldr (fun v acc => v.2 * p ^ v.1.2 + acc) 0

/-- Superadditivity `q_i + q_j ≤ q_{i+j}` for `i + j ≤ m`, cleared of denominators. -/
def IsSuperadditive (p m : Nat) (ℓ : Nat → Nat) : Prop :=
  ∀ i j, i + j ≤ m → p ^ j * ℓ i + p ^ i * ℓ j ≤ ℓ (i + j)

/-- Sum-shape monomials of digit `k`. -/
def SumShape (p k : Nat) (μ : WMono) : Prop := (∀ v ∈ μ, v.1.2 ≤ k) ∧ weight p μ = p ^ k

/-- `(x_i^{p^j} y_j^{p^i})^e`. -/
def pairMono (p i j e : Nat) : WMono := [((false, i), e * p ^ j), ((true, j), e * p ^ i)]

/-- `∏ (x_i^{p^j} y_j^{p^i})^{e}` over a list of `((i, j), e)`. -/
def prodMono (p : Nat) : List ((Nat × Nat) × Nat) → WMono
  | [] => []
  | t :: L => pairMono p t.1.1 t.1.2 t.2 ++ prodMono p L

/-- `∑ e p^{i+j}`. -/
def pairWeight (p : Nat) : List ((Nat × Nat) × Nat) → Nat
  | [] => 0
  | t :: L => t.2 * p ^ (t.1.1 + t.1.2) + pairWeight p L

/-- Product-shape monomials of digit `k`. -/
def ProdShape (p k : Nat) (μ : WMono) : Prop :=
  ∃ L : List ((Nat × Nat) × Nat), (∀ t ∈ L, t.1.1 + t.1.2 ≤ k) ∧ pairWeight p L = p ^ k ∧
    μ = prodMono p L

/-- Levels are Witt-stable: every digit-`k` monomial of addition and multiplication has
level `≤ ℓ_k`. -/
def WittLevelStable (p m : Nat) (ℓ : Nat → Nat) : Prop :=
  ∀ k, k ≤ m → (∀ μ, SumShape p k μ → level ℓ μ ≤ ℓ k) ∧ (∀ μ, ProdShape p k μ → level ℓ μ ≤ ℓ k)

theorem level_append (ℓ : Nat → Nat) (μ ν : WMono) : level ℓ (μ ++ ν) = level ℓ μ + level ℓ ν := by
  induction μ with
  | nil => exact (Nat.zero_add _).symm
  | cons v μ ih => show v.2 * ℓ v.1.2 + level ℓ (μ ++ ν) = v.2 * ℓ v.1.2 + level ℓ μ + level ℓ ν; rw [ih]; omega

theorem level_pairMono (p i j e : Nat) (ℓ : Nat → Nat) :
    level ℓ (pairMono p i j e) = e * (p ^ j * ℓ i + p ^ i * ℓ j) := by
  show e * p ^ j * ℓ i + (e * p ^ i * ℓ j + 0) = _
  rw [Nat.add_zero, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]

/-! ## Monotonicity and the two shape lemmas -/

/-- **Superadditivity forces monotone ratios:** `q_n ≤ q_k` for `n ≤ k ≤ m`. -/
theorem superadditive_mono {p m : Nat} {ℓ : Nat → Nat} (hs : IsSuperadditive p m ℓ) (n k : Nat)
    (hnk : n ≤ k) (hk : k ≤ m) : p ^ (k - n) * ℓ n ≤ ℓ k := by
  have h := hs n (k - n) (by omega)
  rw [show n + (k - n) = k by omega] at h
  omega

/-- Cross-multiplied monotonicity `ℓ_n p^k ≤ ℓ_k p^n`. -/
theorem superadditive_cross {p m : Nat} {ℓ : Nat → Nat} (hs : IsSuperadditive p m ℓ) (n k : Nat)
    (hnk : n ≤ k) (hk : k ≤ m) : ℓ n * p ^ k ≤ ℓ k * p ^ n := by
  have h := Nat.mul_le_mul_left (p ^ n) (superadditive_mono hs n k hnk hk)
  rw [← Nat.mul_assoc, ← Nat.pow_add, show n + (k - n) = k by omega] at h
  rw [Nat.mul_comm (ℓ n), Nat.mul_comm (ℓ k)]; exact h

/-- Weighted bound for monomials in digits `≤ k`. -/
theorem sum_shape_level_mul {p k : Nat} {ℓ : Nat → Nat}
    (hc : ∀ n, n ≤ k → ℓ n * p ^ k ≤ ℓ k * p ^ n) (μ : WMono) (hμ : ∀ v ∈ μ, v.1.2 ≤ k) :
    level ℓ μ * p ^ k ≤ ℓ k * weight p μ := by
  induction μ with
  | nil => show 0 * p ^ k ≤ ℓ k * 0; rw [Nat.zero_mul]; exact Nat.zero_le _
  | cons v μ ih =>
    show (v.2 * ℓ v.1.2 + level ℓ μ) * p ^ k ≤ ℓ k * (v.2 * p ^ v.1.2 + weight p μ)
    have h1 : v.2 * ℓ v.1.2 * p ^ k ≤ v.2 * (ℓ k * p ^ v.1.2) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hc _ (hμ v List.mem_cons_self))
    have h2 := ih (fun w hw => hμ w (List.mem_cons_of_mem _ hw))
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm (ℓ k)]
    omega

/-- **Sum shape:** with monotone ratios, a digit-`k` sum-shape monomial has level `≤ ℓ_k`. -/
theorem sum_shape_level_le {p m k : Nat} {ℓ : Nat → Nat} (hp : 0 < p) (hs : IsSuperadditive p m ℓ)
    (hk : k ≤ m) (μ : WMono) (hμ : SumShape p k μ) : level ℓ μ ≤ ℓ k := by
  have h := sum_shape_level_mul (fun n hn => superadditive_cross hs n k hn hk) μ hμ.1
  rw [hμ.2] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hp)

/-- **Closure under substitution into `S_k`.** Feeding digit-`n` inputs of level `≤ ℓ_n` into a
digit-`k` sum-shape monomial gives level `≤ ℓ_k`. -/
theorem witt_sum_substitution_closure {p m k : Nat} {ℓ lam : Nat → Nat} (hp : 0 < p)
    (hs : IsSuperadditive p m ℓ) (hk : k ≤ m) (hlam : ∀ n, n ≤ k → lam n ≤ ℓ n) (μ : WMono)
    (hμ : SumShape p k μ) : level lam μ ≤ ℓ k := by
  have mono : ∀ ν : WMono, (∀ v ∈ ν, v.1.2 ≤ k) → level lam ν ≤ level ℓ ν := by
    intro ν hν
    induction ν with
    | nil => exact Nat.le_refl _
    | cons v ν ih =>
      show v.2 * lam v.1.2 + level lam ν ≤ v.2 * ℓ v.1.2 + level ℓ ν
      have h1 := Nat.mul_le_mul_left v.2 (hlam _ (hν v List.mem_cons_self))
      have h2 := ih (fun w hw => hν w (List.mem_cons_of_mem _ hw))
      omega
  exact Nat.le_trans (mono μ hμ.1) (sum_shape_level_le hp hs hk μ hμ)

/-- The pair monomial `x_i^{p^j} y_j^{p^i}` has level `p^j ℓ_i + p^i ℓ_j ≤ ℓ_{i+j}`. -/
theorem pairMono_level {p m : Nat} {ℓ : Nat → Nat} (hs : IsSuperadditive p m ℓ) (i j : Nat)
    (hij : i + j ≤ m) : level ℓ (pairMono p i j 1) ≤ ℓ (i + j) := by
  rw [level_pairMono, Nat.one_mul]; exact hs i j hij

theorem prod_shape_level_mul {p m k : Nat} {ℓ : Nat → Nat} (hs : IsSuperadditive p m ℓ)
    (hk : k ≤ m) (L : List ((Nat × Nat) × Nat)) (hL : ∀ t ∈ L, t.1.1 + t.1.2 ≤ k) :
    level ℓ (prodMono p L) * p ^ k ≤ ℓ k * pairWeight p L := by
  induction L with
  | nil => show 0 * p ^ k ≤ ℓ k * 0; rw [Nat.zero_mul]; exact Nat.zero_le _
  | cons t L ih =>
    show level ℓ (pairMono p t.1.1 t.1.2 t.2 ++ prodMono p L) * p ^ k ≤
      ℓ k * (t.2 * p ^ (t.1.1 + t.1.2) + pairWeight p L)
    rw [level_append, level_pairMono]
    have ht := hL t List.mem_cons_self
    have h1 : t.2 * (p ^ t.1.2 * ℓ t.1.1 + p ^ t.1.1 * ℓ t.1.2) ≤ t.2 * ℓ (t.1.1 + t.1.2) :=
      Nat.mul_le_mul_left _ (hs _ _ (by omega))
    have h2 : t.2 * ℓ (t.1.1 + t.1.2) * p ^ k ≤ t.2 * (ℓ k * p ^ (t.1.1 + t.1.2)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (superadditive_cross hs _ k ht hk)
    have h3 := Nat.mul_le_mul_right (p ^ k) h1
    have h4 := ih (fun w hw => hL w (List.mem_cons_of_mem _ hw))
    have eR : ℓ k * (t.2 * p ^ (t.1.1 + t.1.2) + pairWeight p L) =
        t.2 * (ℓ k * p ^ (t.1.1 + t.1.2)) + ℓ k * pairWeight p L := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    rw [Nat.add_mul, eR]
    omega

/-- **Product shape:** with superadditivity, a digit-`k` product-shape monomial has
level `≤ ℓ_k`. -/
theorem prod_shape_isolation {p m k : Nat} {ℓ : Nat → Nat} (hp : 0 < p) (hs : IsSuperadditive p m ℓ)
    (hk : k ≤ m) (μ : WMono) (hμ : ProdShape p k μ) : level ℓ μ ≤ ℓ k := by
  obtain ⟨L, hL, hw, rfl⟩ := hμ
  have h := prod_shape_level_mul hs hk L hL
  rw [hw] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hp)

/-- **Theorem A.** Levels are Witt-stable iff they are superadditive. -/
theorem witt_level_stable_iff_superadditive (p m : Nat) (ℓ : Nat → Nat) (hp : 0 < p) :
    WittLevelStable p m ℓ ↔ IsSuperadditive p m ℓ := by
  constructor
  · intro h i j hij
    have hμ : ProdShape p (i + j) (pairMono p i j 1) :=
      ⟨[((i, j), 1)], fun t ht => by
          rw [List.mem_singleton.mp ht]; exact Nat.le_refl _,
        by show 1 * p ^ (i + j) + 0 = p ^ (i + j); rw [Nat.one_mul, Nat.add_zero],
        (List.append_nil _).symm⟩
    have := (h (i + j) hij).2 _ hμ
    rwa [level_pairMono, Nat.one_mul] at this
  · intro hs k hk
    exact ⟨fun μ hμ => sum_shape_level_le hp hs hk μ hμ,
      fun μ hμ => prod_shape_isolation hp hs hk μ hμ⟩

/-! ## Upper-half charging -/

/-- `ℓ_j = p^j · 1_{2j > m}`, i.e. `q_j = 1_{2j>m}`. -/
def upperHalfLevel (p m : Nat) (j : Nat) : Nat := if m < 2 * j then p ^ j else 0

theorem upper_half_superadditive (p m : Nat) : IsSuperadditive p m (upperHalfLevel p m) := by
  intro i j hij
  unfold upperHalfLevel
  by_cases hi : m < 2 * i
  · by_cases hj : m < 2 * j
    · exfalso; omega
    · rw [ite_eq_left hi, ite_eq_right hj, ite_eq_left (by omega : m < 2 * (i + j)), Nat.mul_zero,
        Nat.add_zero, Nat.pow_add, Nat.mul_comm]
      exact Nat.le_refl _
  · by_cases hj : m < 2 * j
    · rw [ite_eq_right hi, ite_eq_left hj, ite_eq_left (by omega : m < 2 * (i + j)), Nat.mul_zero,
        Nat.zero_add, Nat.pow_add]
      exact Nat.le_refl _
    · rw [ite_eq_right hi, ite_eq_right hj, Nat.mul_zero, Nat.mul_zero]
      exact Nat.zero_le _

/-- **Upper-half charging `q_j = 1_{2j>m}` is Witt-stable for every `p ≥ 1` and `m`.** -/
theorem upper_half_charging_stable (p m : Nat) (hp : 0 < p) :
    WittLevelStable p m (upperHalfLevel p m) :=
  (witt_level_stable_iff_superadditive p m _ hp).mpr (upper_half_superadditive p m)

/-- The monomial `x_1^{15}`. -/
def x1pow15 : WMono := [((false, 1), 15)]

/-- **Stability gives no pole bound.** At `m = 2`, `p = 5`, `D = 2`, `M = 3`, the monomial
`x_1^{15}` has upper-half level `0` and weight `75 ≤ MQ`, yet in the one-centre slice
(`P = x₀^{75} z₁^{15}`) its cleared `u₀`-order at `k = -1` is `125 - 150 = -25`, so it violates
the pole condition. -/
theorem upper_half_low_coord_pole_failure :
    level (upperHalfLevel 5 2) x1pow15 = 0 ∧ weight 5 x1pow15 = 75 ∧ 75 ≤ 3 * Q 5 ∧
    poleBound 5 2 3 75 (-1) = 125 - 75 ∧ wdeg 5 (Fk 5 (-1) (z1 ^ 15)) = 75 ∧
    clearedOrder 5 2 3 75 (-1) (z1 ^ 15) = -25 ∧ ¬ admissible 5 2 3 75 (z1 ^ 15) := by
  have hcomp : level (upperHalfLevel 5 2) x1pow15 = 0 ∧ weight 5 x1pow15 = 75 ∧ 75 ≤ 3 * Q 5 ∧
      poleBound 5 2 3 75 (-1) = 125 - 75 ∧ wdeg 5 (Fk 5 (-1) (z1 ^ 15)) = 75 ∧
      clearedOrder 5 2 3 75 (-1) (z1 ^ 15) = -25 ∧ decide (Fk 5 (-1) (z1 ^ 15) ≠ 0) = true := by
    set_option maxRecDepth 100000 in decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcomp
  refine ⟨h1, h2, h3, h4, h5, h6, fun h => ?_⟩
  have hc := (pole_condition_iff_clearedOrder 2 3 75 (-1) _ (of_decide_eq_true h7)).mp
    (h (-1) (by decide) (by decide))
  rw [h6] at hc
  exact absurd hc (by decide)

end WittPoleSpectrum
