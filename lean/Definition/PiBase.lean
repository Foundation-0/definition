import Definition.Premodule
import Definition.CatZero
import Definition.AdelicSlope

/-!
# Shared-Base-`π` Gauge Invariance, Wallis Cancellation Core, and Arithmetic Obstructions

Formalizes the sharp algebraic results of joining continuous `log_π` scaling with discrete
`x / π` (unitary-`π`) denomination inside the bare root object (`BarePremodule`,
`BareCatZeroCone`, `BareAdelicHeight`):

1. **T2 Gauge Invariance (`rescalePremodule`, `rescaleCatZeroCone`, `rescaleAdelicHeight`,
   `rescale_slope_iff`):**
   Scaling valuations, squared norms, heights, indices, and log-denominators by any positive
   base-change factor `κ > 0` (such as `κ = 1 / ln π`) preserves every axiom and yields an
   exact `↔` equivalence on Bost's slope inequality.
2. **Mellin-Sphere / Wallis Cancellation Core (`wallis_closed_form`):**
   Exact-`Rat` proof of `∏_{k=1}^m (4k² / (4k² - 1)) = 16^m / ((2m + 1) * C(2m, m)²)`,
   the rational core remaining after `√π` cancels in the archimedean Gamma step
   `Γ_ℝ(2m) / Γ_ℝ(2m + 1)`.
3. **Prime-Frequency Incommensurability (`coprime_pow_ne_pow`):**
   Any two coprime bases `p, q ≥ 2` (in particular distinct primes) satisfy `p^a ≠ q^b` for
   all `a, b ≥ 1`, obstructing any rational resonance `log_π p / log_π q ∈ ℚ`.
4. **Discrete Step Quantization & Ultralimit Erasure (`quantized_ineq_slack`,
   `slack_vanishes_at_scale`):**
   Quantizing continuous heights into discrete bins of fixed width `δ > 0` (such as `π` or
   `ln π`) introduces at most an additive slack `C * δ`, which vanishes under division by
   large scales `N -> ∞` (as in `FiltrationCone`'s `k! -> ∞` ultralimit).
-/

namespace BareDefinition
namespace PiBase

/-! ## 1. Exact Gauge Invariance Under Positive Log-Base Rescaling (T2) -/

/-- Rescaling a `BarePremodule` valuation by any positive factor `κ > 0`. -/
def rescalePremodule {M : MatrixAction} (C : BarePremodule M) (κ : Rat) (hκ : 0 < κ) :
    BarePremodule M where
  Obj := C.Obj
  hom := C.hom
  mapSup := C.mapSup
  infComap := C.infComap
  val A := κ * C.val A
  one_mem := C.one_mem
  mul_mem := C.mul_mem
  mem_mapSup := C.mem_mapSup
  mem_infComap := C.mem_infComap
  val_mono := by
    intro ι A B h
    have hv := C.val_mono h
    have hdiff : 0 ≤ C.val B - C.val A := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind
  modular := by
    intro ι κ' A t B
    have hm := C.modular A t B
    grind

theorem rescalePremodule_dist {M : MatrixAction} (C : BarePremodule M) (κ : Rat) (hκ : 0 < κ)
    {ι : M.Arity} (A A' : C.Obj ι) :
    (rescalePremodule C κ hκ).dist A A' = κ * C.dist A A' := by
  unfold BarePremodule.dist BarePremodule.sup rescalePremodule
  grind

/-- Rescaling a `BareCatZeroCone` squared distance and inner product by `κ > 0`
(matching `‖F_π‖² = (1 / ln π) ‖F‖²` under `log -> log_π`). -/
def rescaleCatZeroCone {X : Type} (C : BareCatZeroCone X) (κ : Rat) (hκ : 0 < κ) :
    BareCatZeroCone X where
  zero := C.zero
  smul := C.smul
  coneAdd := C.coneAdd
  inner x y := κ * C.inner x y
  distSq x y := κ * C.distSq x y
  distSq_nonneg := by
    intro x y
    exact Rat.mul_nonneg (by grind) (C.distSq_nonneg x y)
  distSq_self := by
    intro x
    rw [C.distSq_self]
    grind
  distSq_comm := by
    intro x y
    rw [C.distSq_comm]
  eq_of_distSq_zero := by
    intro x y h
    apply C.eq_of_distSq_zero
    by_cases hd : C.distSq x y = 0
    · exact hd
    · have hpos : 0 < C.distSq x y := by
        have hnn := C.distSq_nonneg x y
        grind
      have hmul := Rat.mul_pos hκ hpos
      grind
  inner_eq := by
    intro x y
    have h := C.inner_eq x y
    grind
  inner_smul_left := by
    intro a ha x y
    rw [C.inner_smul_left]
    grind
  inner_add_inner_le := by
    intro z x y
    have h := C.inner_add_inner_le z x y
    have hdiff : 0 ≤ C.inner z (C.coneAdd x y) - (C.inner z x + C.inner z y) := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind
  inner_coneAdd_self_le := by
    intro x y
    have h := C.inner_coneAdd_self_le x y
    have hdiff : 0 ≤ C.inner x x + C.inner y y + 2 * C.inner x y -
        C.inner (C.coneAdd x y) (C.coneAdd x y) := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind

/-- Rescaling a `BareAdelicHeight` by any positive log-base factor `κ > 0`.
Dimension `dimS` is dimensionless and stays unchanged; `η`, `logDenom`, `index`, and
`hadamardSize` all multiply by `κ`. -/
def rescaleAdelicHeight (H : BareAdelicHeight) (κ : Rat) (hκ : 0 < κ) : BareAdelicHeight where
  DefObj := H.DefObj
  directSum := H.directSum
  η A := κ * H.η A
  η_add := by intro A B; rw [H.η_add]; grind
  Presentation := H.Presentation
  source := H.source
  kernel := H.kernel
  logDenom P := κ * H.logDenom P
  dimS := H.dimS
  index P := κ * H.index P
  hadamardSize P := κ * H.hadamardSize P
  η_kernel_add_index_le := by
    intro P
    have h := H.η_kernel_add_index_le P
    have hdiff : 0 ≤ H.η (H.source P) + H.hadamardSize P -
        (H.η (H.kernel P) + H.index P) := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind

theorem rescaleAdelicHeight_deg (H : BareAdelicHeight) (κ : Rat) (hκ : 0 < κ)
    (P : H.Presentation) :
    (rescaleAdelicHeight H κ hκ).deg P = κ * H.deg P := by
  unfold BareAdelicHeight.deg rescaleAdelicHeight
  grind

private theorem mul_le_mul_left_iff_pos {κ a b : Rat} (hκ : 0 < κ) :
    κ * a ≤ κ * b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have hgt : 0 < a - b := by grind
      have hmul := Rat.mul_pos hκ hgt
      grind
  · intro h
    have hdiff : 0 ≤ b - a := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind

/-- **T2 Gauge Equivalence of Bost's Slope Inequality:**
Changing the logarithm base by any factor `κ > 0` (including `κ = 1 / ln π`) produces an
exact logical equivalence on the master Bost slope inequality. No new slope bound arises
from log-base change alone. -/
theorem rescale_slope_iff (H : BareAdelicHeight) (κ : Rat) (hκ : 0 < κ)
    (P Q Z V : H.Presentation) (pP pQ pZ pV : Rat) :
    let H' := rescaleAdelicHeight H κ hκ
    (H'.adelicPresentationDeg P (κ * pP) + H'.adelicPresentationDeg Q (κ * pQ) ≤
      H'.adelicPresentationDeg Z (κ * pZ) + H'.adelicPresentationDeg V (κ * pV) +
        (H'.logDenom Q - H'.logDenom P) * (H'.dimS V - H'.dimS Q)) ↔
    (H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ ≤
      H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q)) := by
  intro H'
  have hdP := rescaleAdelicHeight_deg H κ hκ P
  have hdQ := rescaleAdelicHeight_deg H κ hκ Q
  have hdZ := rescaleAdelicHeight_deg H κ hκ Z
  have hdV := rescaleAdelicHeight_deg H κ hκ V
  have hLHS :
      H'.adelicPresentationDeg P (κ * pP) + H'.adelicPresentationDeg Q (κ * pQ) =
        κ * (H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ) := by
    unfold BareAdelicHeight.adelicPresentationDeg
    rw [hdP, hdQ]
    grind
  have hRHS :
      H'.adelicPresentationDeg Z (κ * pZ) + H'.adelicPresentationDeg V (κ * pV) +
          (H'.logDenom Q - H'.logDenom P) * (H'.dimS V - H'.dimS Q) =
        κ * (H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
          (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q)) := by
    unfold BareAdelicHeight.adelicPresentationDeg
    rw [hdZ, hdV]
    change κ * H.deg Z + κ * pZ + (κ * H.deg V + κ * pV) +
        (κ * H.logDenom Q - κ * H.logDenom P) * (H.dimS V - H.dimS Q) = _
    grind
  rw [hLHS, hRHS]
  exact mul_le_mul_left_iff_pos hκ

/-! ## 2. Mellin-Sphere / Wallis Rational Cancellation Core -/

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

/-- **Mellin-Sphere / Wallis Rational Cancellation Core:**
`∏_{k=1}^m (4k² / (4k² - 1)) = 16^m / ((2m + 1) * C(2m, m)²)`.
This exact rational core remains after `√π` cancels in the archimedean Gamma ratio
`Γ_ℝ(2m) / Γ_ℝ(2m + 1)`. -/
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

/-! ## 3. Prime-Frequency Incommensurability (`log_π p / log_π q ∉ ℚ`) -/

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

/-- **Exact Prime-Frequency Incommensurability:**
For any coprime integers `p, q ≥ 2` (in particular distinct primes) and positive exponents
`a, b ≥ 1`, `p ^ a ≠ q ^ b`. Equivalently, `log_π p / log_π q = ln p / ln q ∉ ℚ`, so no
two finite primes share a rational unitary-`π` frequency resonance. -/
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

/-! ## 4. Discrete Step Quantization Slack & Ultralimit Erasure -/

/-- **Discrete Step Quantization Bound:**
If continuous values `x, y, z, w` are quantized into discrete bins of fixed width `δ > 0`
(`k_v * δ ≤ v < (k_v + 1) * δ`, covering both `⌊h / π⌋` and `⌊log_π X⌋`), then any
two-on-two inequality `x + y ≤ z + w` transfers to the bin-quantized values with additive
slack at most `2 * δ`. -/
theorem quantized_ineq_slack {x y z w qx qy qz qw δ : Rat}
    (hx : qx ≤ x ∧ x ≤ qx + δ)
    (hy : qy ≤ y ∧ y ≤ qy + δ)
    (hz : qz ≤ z ∧ z ≤ qz + δ)
    (hw : qw ≤ w ∧ w ≤ qw + δ)
    (hineq : x + y ≤ z + w) :
    qx + qy ≤ qz + qw + 2 * δ := by
  grind

/-- **Ultralimit Erasure of Fixed Discretization Slack:**
For any bounded additive discretization error `S ≥ 0` (such as `2 * π` or `2 * ln π`) and
any target precision `ε > 0`, dividing by a scale `N` (such as `k!` in `FiltrationCone`)
with `S < N * ε` reduces the rescaled error `S / N` strictly below `ε`. -/
theorem slack_vanishes_at_scale {S ε N : Rat} (hN : 0 < N) (hbig : S < N * ε) :
    S / N < ε := by
  by_cases h : S / N < ε
  · exact h
  · have hge : 0 ≤ S / N - ε := by grind
    have hmul := Rat.mul_nonneg hge (show 0 ≤ N by grind)
    have hcancel : (S / N) * N = S := Rat.div_mul_cancel (by grind)
    grind

end PiBase
end BareDefinition
