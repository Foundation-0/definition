import Definition.Premodule
import Definition.CatZero
import Definition.AdelicSlope
import Definition.Witnesses
import Definition.PiBase
import Explorations.SpiralConvergence
import Explorations.IncentreFractal
import Explorations.QuadRaySlide

/-!
# Triad Round 2 Algebraic Certificates (`A1`, `A2`, `A3`, `C2`, `C3`, and Coxeter Classification)

Pure-`Init` Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`, zero custom axioms) certificates:
1. **`A1` Bent-Block, 3-Fold Tensor `64`, Walsh Orthogonality, Antipodal Redundancy, & Tie Chord:**
   - `bentBlock`: `block u v = 1 + u + v - u * v` satisfies `block^2 = 4` for `u^2 = v^2 = 1`.
   - `bentTensor3_sq`: 3-fold tensor squared cross-dot equals `64` (`|dot| = 8/64 = 1/8` in `ℝ^64`).
   - `walsh2_orthogonal`: disagreeing 2-bit Walsh characters cancel identically (`1 + u + v + u*v = 0`).
   - `winsOpp`: `b < a -> -b < a -> -a < a` (strict winner against any signed pair beats its antipode).
   - `tieChord_stable_sq`: exact rationalization `2 x^2 / (1 + r) = 2 (1 - r)` whenever `r^2 = 1 - x^2`.
2. **`A2` Integer-Norm Trap, Dihedral Obstructions, & `C3` Multiplication Matrix:**
   - `normTrap`: `-1 < z -> z < 1 -> z = 0`.
   - `normTrap_mul_sub_one`: `-1 < y*(y - 1) -> y*(y - 1) < 1 -> y = 0 ∨ y = 1`.
   - `trirect_trace_mean_ge_three_halves`: `4 ≤ φ -> -1 ≤ μ -> 3 * φ ≤ 2 * (2 * φ + 2 * μ)`.
   - `coxeter_link_polys_no_int_root`: primitive `[3,3], [4,3], [5,3]` spoke polynomials have no integer root.
   - `zphi_mulMatrix_det_and_hom`: `det [[p, -q], [-q, p - q]] = p^2 - p*q - q^2`, specialization to
     `p^2 - 6*p*q + 4*q^2`, and exact matrix multiplication law.
3. **`A3` Tail-Induction Step & Uniform-in-Depth Origin Gap Floor:**
   - `tailStep`: `1 - s ≤ p -> 0 ≤ s -> 0 ≤ t -> t ≤ 1 -> 1 - (s + t) ≤ p * (1 - t)`.
   - `tailProd_ge_one_sub_sum`: general induction `1 - sum θ ≤ prod (1 - θ)`.
   - `geom_sum_le_div`: geometric partial-sum bound `∑_{j<N} c * q^j ≤ c / (1 - q)` (`0 ≤ c, 0 ≤ q < 1`).
   - `origin_gap_u0_tail_le_half`: explicit `u = 0` (`q = 7/8, K = 20`) certificate `(4/5) * (7/8)^20 / (1 - 7/8) ≤ 1/2`.
4. **Irreducible Coxeter Antipodal Classification, Satake-Hecke Recurrence, & `Θ_Λ24 = E4^3 - 720 Δ` Prefix:**
   - `coxeter_irred_antipodal_ne_pow2`: all irreducible `A_n` (`n ≥ 2`), `D_n` (`n ≥ 3`), and exceptional
     root-shell antipodal counts fail `2^b`.
   - `satake_hecke_sigma3_recurrence`: `σ_3(p^{m+2}) = (1 + p^3) σ_3(p^{m+1}) - p^3 σ_3(p^m)`.
   - `leech_minus_e4cube_prefix`: exact `q^0..q^5` integer identity `[q^n](E4^3 - 720 Δ) = r_{Λ_24}(2n)`.
-/

namespace BareDefinition
namespace TriadCerts

/-! ## 1. A1: Bent-Block, 3-Fold Tensor `64`, Walsh Cancellation, Antipodal Redundancy, Tie Chord -/

/-- Two-bit bent Walsh block `1 + u + v - u * v`. -/
def block (u v : Int) : Int := 1 + u + v - u * v

theorem bentBlock (u v : Int) (hu : u * u = 1) (hv : v * v = 1) :
    block u v * block u v = 4 := by
  unfold block
  have h1 : (1 + u + v - u * v) * (1 + u + v - u * v) =
      1 + u * u + v * v + (u * u) * (v * v) +
      2 * u * (1 - v * v) + 2 * v * (1 - u * u) := by grind
  rw [h1, hu, hv]
  grind

/-- 3-fold tensor product of 2-bit bent Walsh blocks has squared cross-dot exactly `64`
(`|dot| = 8`, hence normalized `|dot| = 8/64 = 1/8` in `ℝ^64`). -/
theorem bentTensor3_sq (u1 v1 u2 v2 u3 v3 : Int)
    (hu1 : u1 * u1 = 1) (hv1 : v1 * v1 = 1)
    (hu2 : u2 * u2 = 1) (hv2 : v2 * v2 = 1)
    (hu3 : u3 * u3 = 1) (hv3 : v3 * v3 = 1) :
    (block u1 v1 * block u2 v2 * block u3 v3) * (block u1 v1 * block u2 v2 * block u3 v3) = 64 := by
  have h1 := bentBlock u1 v1 hu1 hv1
  have h2 := bentBlock u2 v2 hu2 hv2
  have h3 := bentBlock u3 v3 hu3 hv3
  have hfac :
      (block u1 v1 * block u2 v2 * block u3 v3) * (block u1 v1 * block u2 v2 * block u3 v3) =
      (block u1 v1 * block u1 v1) * (block u2 v2 * block u2 v2) * (block u3 v3 * block u3 v3) := by
    grind
  rw [hfac, h1, h2, h3]
  decide

/-- Same-coset distinct Walsh characters cancel on any disagreeing bit (`u = -1` or `v = -1`). -/
theorem walsh2_orthogonal (u v : Int) (h : u = -1 ∨ v = -1) :
    1 + u + v + u * v = 0 := by
  rcases h with rfl | rfl <;> grind

/-- Antipodal tie redundancy: if a candidate score `a` strictly beats both `b` and `-b`,
then `a > 0`, so `a` automatically beats its own antipode `-a`. -/
theorem winsOpp (a b : Int) (h : b < a) (k : -b < a) : -a < a := by
  omega

/-- Exact rational algebraic equivalence behind the numerically stable unit-sphere tie chord:
whenever `r^2 = 1 - x^2` and `1 + r ≠ 0`, `2 * x^2 / (1 + r) = 2 * (1 - r)`. -/
theorem tieChord_stable_sq (x r : Rat) (hr : r * r = 1 - x * x) (hden : 1 + r ≠ 0) :
    2 * (x * x) / (1 + r) = 2 * (1 - r) := by
  have hinv : (1 + r) * (1 + r)⁻¹ = 1 := Rat.mul_inv_cancel (1 + r) hden
  have hnum : x * x = (1 - r) * (1 + r) := by grind
  simp only [Rat.div_def]
  rw [hnum]
  grind

/-! ## 2. A2: Integer-Norm Trap, Dihedral Obstructions, & C3 Multiplication Matrix -/

theorem normTrap (z : Int) (lo : -1 < z) (hi : z < 1) : z = 0 := by
  omega

theorem normTrap_mul_sub_one (y : Int)
    (lo : -1 < y * (y - 1)) (hi : y * (y - 1) < 1) : y = 0 ∨ y = 1 := by
  have h0 : y * (y - 1) = 0 := normTrap (y * (y - 1)) lo hi
  rcases Int.mul_eq_zero.mp h0 with h1 | h2
  · left; exact h1
  · right; omega

/-- Arithmetic step in the trirectangular global dihedral obstruction:
for `φ ≥ 4` and `μ ≥ -1`, `2 + 2μ/φ ≥ 3/2` (cleared form `3 φ ≤ 2 (2 φ + 2 μ)`). -/
theorem trirect_trace_mean_ge_three_halves (φ μ : Int) (hφ : 4 ≤ φ) (hμ : -1 ≤ μ) :
    3 * φ ≤ 2 * (2 * φ + 2 * μ) := by
  omega

/-- Non-integrality witnesses for the primitive `[3,3]`, `[4,3]`, `[5,3]` spherical Coxeter
link spoke polynomials (`3x^2 - 2`, `36x^4 - 132x^2 + 49`, `36x^4 - 90x^2 + 25`): none has
an integer root (modulo `3` for `[3,3]` and modulo `2` for `[4,3]` and `[5,3]`). -/
theorem coxeter_link_polys_no_int_root (x : Int) :
    (3 * x * x - 2 ≠ 0) ∧
    (36 * x * x * x * x - 132 * x * x + 49 ≠ 0) ∧
    (36 * x * x * x * x - 90 * x * x + 25 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 : 3 * (x * x) = 2 := by grind
    omega
  · intro h
    have h1 : 2 * (18 * x * x * x * x - 66 * x * x + 24) + 1 = 0 := by grind
    omega
  · intro h
    have h1 : 2 * (18 * x * x * x * x - 45 * x * x + 12) + 1 = 0 := by grind
    omega

/-- `2 × 2` multiplication matrix of `p - q φ` in basis `(1, φ)` (`C3` finite-place index operator):
`M(p, q) = [[p, -q], [-q, p - q]]` has determinant `p^2 - p*q - q^2`, specializes to
`p^2 - 6*p*q + 4*q^2` on `(p - 4*q, -2*q)`, and is closed under multiplication. -/
def zphiDet (p q : Int) : Int := p * (p - q) - (-q) * (-q)

theorem zphi_mulMatrix_det_and_hom (p q x y : Int) :
    zphiDet p q = p * p - p * q - q * q ∧
    zphiDet (p - 4 * q) (-2 * q) = p * p - 6 * p * q + 4 * q * q ∧
    zphiDet (p * x + q * y) (p * y + q * x - q * y) = zphiDet p q * zphiDet x y := by
  unfold zphiDet
  grind

/-! ## 3. A3: Tail-Induction Step & Uniform-in-Depth Origin Gap Floor -/

theorem tailStep (p s t : Rat) (hp : 1 - s ≤ p) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 - (s + t) ≤ p * (1 - t) := by
  have h1 : 0 ≤ 1 - t := by grind
  have h2 : (1 - s) * (1 - t) ≤ p * (1 - t) := by
    have hdiff : 0 ≤ p - (1 - s) := by grind
    have hmul := Rat.mul_nonneg hdiff h1
    grind
  have h3 : 0 ≤ s * t := Rat.mul_nonneg hs ht
  grind

/-- Finite partial sum `∑_{j=0}^{n-1} f j`. -/
def seqSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => seqSum f n + f n

/-- Finite partial product `∏_{j=0}^{n-1} (1 - f j)`. -/
def seqOneSubProd (f : Nat → Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => seqOneSubProd f n * (1 - f n)

theorem seqSum_nonneg (f : Nat → Rat) (hf : ∀ k, 0 ≤ f k) : ∀ n, 0 ≤ seqSum f n := by
  intro n
  induction n with
  | zero => unfold seqSum; grind
  | succ k ih =>
    unfold seqSum
    have hk := hf k
    grind

/-- Uniform-in-depth tail product lower bound via `tailStep`:
for ANY nonnegative sequence `f k ∈ [0, 1]`, `1 - ∑_{k < n} f k ≤ ∏_{k < n} (1 - f k)`. -/
theorem tailProd_ge_one_sub_sum (f : Nat → Rat) (h0 : ∀ k, 0 ≤ f k) (h1 : ∀ k, f k ≤ 1) :
    ∀ n, 1 - seqSum f n ≤ seqOneSubProd f n := by
  intro n
  induction n with
  | zero =>
    unfold seqSum seqOneSubProd
    grind
  | succ k ih =>
    unfold seqSum seqOneSubProd
    exact tailStep (seqOneSubProd f k) (seqSum f k) (f k) ih (seqSum_nonneg f h0 k) (h0 k) (h1 k)

/-- Geometric partial-sum identity `(1 - q) * ∑_{j < n} q^j = 1 - q^n`. -/
theorem geom_sum_closed (q : Rat) :
    ∀ n, (1 - q) * seqSum (IncentreFractal.ratPow q) n = 1 - IncentreFractal.ratPow q n := by
  intro n
  induction n with
  | zero =>
    unfold seqSum IncentreFractal.ratPow
    grind
  | succ k ih =>
    change (1 - q) * (seqSum (IncentreFractal.ratPow q) k + IncentreFractal.ratPow q k) =
      1 - IncentreFractal.ratPow q k * q
    grind

theorem ratPow_nonneg (q : Rat) (hq : 0 ≤ q) : ∀ n, 0 ≤ IncentreFractal.ratPow q n := by
  intro n
  induction n with
  | zero => unfold IncentreFractal.ratPow; grind
  | succ k ih =>
    unfold IncentreFractal.ratPow
    exact Rat.mul_nonneg ih hq

/-- Geometric partial-sum upper bound for `0 ≤ c` and `0 ≤ q < 1`:
`c * ∑_{j < n} q^j ≤ c / (1 - q)` uniformly for all `n : Nat`. -/
theorem geom_sum_le_div (c q : Rat) (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    c * seqSum (IncentreFractal.ratPow q) n ≤ c / (1 - q) := by
  have h1q_pos : 0 < 1 - q := by grind
  have h1q_ne : 1 - q ≠ 0 := by grind
  have hinv : (1 - q) * (1 - q)⁻¹ = 1 := Rat.mul_inv_cancel (1 - q) h1q_ne
  have hinv_pos : 0 < (1 - q)⁻¹ := by
    by_cases hle : (1 - q)⁻¹ ≤ 0
    · have hneg : 0 ≤ -(1 - q)⁻¹ := by grind
      have hp := Rat.mul_nonneg (show 0 ≤ 1 - q by grind) hneg
      grind
    · grind
  have hclosed := geom_sum_closed q n
  have hqn := ratPow_nonneg q hq0 n
  have hle1 : (1 - q) * seqSum (IncentreFractal.ratPow q) n ≤ 1 := by grind
  have hmul : seqSum (IncentreFractal.ratPow q) n ≤ (1 - q)⁻¹ := by
    have hdiff : 0 ≤ 1 - (1 - q) * seqSum (IncentreFractal.ratPow q) n := by grind
    have hp := Rat.mul_nonneg hdiff (show 0 ≤ (1 - q)⁻¹ by grind)
    have heq : (1 - (1 - q) * seqSum (IncentreFractal.ratPow q) n) * (1 - q)⁻¹ =
        (1 - q)⁻¹ - seqSum (IncentreFractal.ratPow q) n := by
      have h1 : (1 - (1 - q) * seqSum (IncentreFractal.ratPow q) n) * (1 - q)⁻¹ =
          (1 - q)⁻¹ - ((1 - q) * (1 - q)⁻¹) * seqSum (IncentreFractal.ratPow q) n := by grind
      rw [h1, hinv]
      grind
    rw [heq] at hp
    grind
  have hc_mul : c * seqSum (IncentreFractal.ratPow q) n ≤ c * (1 - q)⁻¹ := by
    have hdiff : 0 ≤ (1 - q)⁻¹ - seqSum (IncentreFractal.ratPow q) n := by grind
    have hp := Rat.mul_nonneg hc hdiff
    have heq : c * ((1 - q)⁻¹ - seqSum (IncentreFractal.ratPow q) n) =
        c * (1 - q)⁻¹ - c * seqSum (IncentreFractal.ratPow q) n := by grind
    rw [heq] at hp
    grind
  simp only [Rat.div_def]
  exact hc_mul

private theorem ratPow_mul (x y : Rat) :
    ∀ n, IncentreFractal.ratPow (x * y) n = IncentreFractal.ratPow x n * IncentreFractal.ratPow y n := by
  intro n
  induction n with
  | zero =>
    change (1 : Rat) = 1 * 1
    grind
  | succ k ih =>
    change IncentreFractal.ratPow (x * y) k * (x * y) =
      (IncentreFractal.ratPow x k * x) * (IncentreFractal.ratPow y k * y)
    rw [ih]
    grind

private theorem nat_cast_nonneg_rat : ∀ n : Nat, (0 : Rat) ≤ (n : Rat)
  | 0 => by grind
  | k + 1 => by
    have ih := nat_cast_nonneg_rat k
    have h : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    grind

private theorem nat_cast_le_rat (a b : Nat) (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hsub : a + (b - a) = b := Nat.add_sub_of_le h
  have hnn := nat_cast_nonneg_rat (b - a)
  rw [← hsub]
  have hadd : ((a + (b - a) : Nat) : Rat) = (a : Rat) + ((b - a : Nat) : Rat) := by grind
  grind

private theorem ratPow_natCast (m : Nat) :
    ∀ n, IncentreFractal.ratPow (m : Rat) n = ((m ^ n : Nat) : Rat) := by
  intro n
  induction n with
  | zero =>
    change (1 : Rat) = ((1 : Nat) : Rat)
    grind
  | succ k ih =>
    change IncentreFractal.ratPow (m : Rat) k * (m : Rat) = ((m ^ k * m : Nat) : Rat)
    rw [ih]
    grind

/-- Explicit `u = 0` (`q = 7/8, K = 20`) rational tail certificate:
`(4/5) * (7/8)^20 / (1 - 7/8) ≤ 1/2`, sealing a strictly positive uniform-in-depth origin
gap floor (`≥ 1/2 * ∏_{k < 20} (1 - (4/5)(7/8)^k) > 0`). -/
theorem origin_gap_u0_tail_le_half :
    (4 / 5 : Rat) * IncentreFractal.ratPow (7 / 8) 20 / (1 - 7 / 8) ≤ 1 / 2 := by
  have hnat : 64 * 7 ^ 20 ≤ 5 * 8 ^ 20 := by decide
  have h78 : (7 / 8 : Rat) * ((8 : Nat) : Rat) = ((7 : Nat) : Rat) := by grind
  have hmul : IncentreFractal.ratPow (7 / 8) 20 * ((8 ^ 20 : Nat) : Rat) = ((7 ^ 20 : Nat) : Rat) := by
    rw [← ratPow_natCast 8 20, ← ratPow_natCast 7 20, ← ratPow_mul, h78]
  have h8pos : (0 : Rat) < ((8 ^ 20 : Nat) : Rat) := by
    have h1 : (1 : Nat) ≤ 8 ^ 20 := by decide
    have h2 := nat_cast_le_rat 1 (8 ^ 20) h1
    grind
  have h8ne : ((8 ^ 20 : Nat) : Rat) ≠ 0 := by grind
  have hinv := Rat.mul_inv_cancel ((8 ^ 20 : Nat) : Rat) h8ne
  have hinv_pos : 0 < ((8 ^ 20 : Nat) : Rat)⁻¹ := by
    by_cases hle : ((8 ^ 20 : Nat) : Rat)⁻¹ ≤ 0
    · have hneg : 0 ≤ -((8 ^ 20 : Nat) : Rat)⁻¹ := by grind
      have hp := Rat.mul_nonneg (show 0 ≤ ((8 ^ 20 : Nat) : Rat) by grind) hneg
      grind
    · grind
  have hq : (64 : Rat) * ((7 ^ 20 : Nat) : Rat) ≤ 5 * ((8 ^ 20 : Nat) : Rat) := by
    have h1 := nat_cast_le_rat (64 * 7 ^ 20) (5 * 8 ^ 20) hnat
    grind
  have hdiff : 0 ≤ (5 - 64 * IncentreFractal.ratPow (7 / 8) 20) * ((8 ^ 20 : Nat) : Rat) := by
    have hrew : (5 - 64 * IncentreFractal.ratPow (7 / 8) 20) * ((8 ^ 20 : Nat) : Rat) =
        5 * ((8 ^ 20 : Nat) : Rat) - 64 * (IncentreFractal.ratPow (7 / 8) 20 * ((8 ^ 20 : Nat) : Rat)) := by
      grind
    rw [hrew, hmul]
    grind
  have hp := Rat.mul_nonneg hdiff (show 0 ≤ ((8 ^ 20 : Nat) : Rat)⁻¹ by grind)
  have heq : ((5 - 64 * IncentreFractal.ratPow (7 / 8) 20) * ((8 ^ 20 : Nat) : Rat)) * ((8 ^ 20 : Nat) : Rat)⁻¹ =
      5 - 64 * IncentreFractal.ratPow (7 / 8) 20 := by
    have h1 : ((5 - 64 * IncentreFractal.ratPow (7 / 8) 20) * ((8 ^ 20 : Nat) : Rat)) * ((8 ^ 20 : Nat) : Rat)⁻¹ =
        (5 - 64 * IncentreFractal.ratPow (7 / 8) 20) * (((8 ^ 20 : Nat) : Rat) * ((8 ^ 20 : Nat) : Rat)⁻¹) := by
      grind
    rw [h1, hinv]
    grind
  rw [heq] at hp
  simp only [Rat.div_def]
  grind

/-! ## 4. Irreducible Coxeter Antipodal Wall, Satake-Hecke Recurrence, & `Θ_{Λ_24} = E4^3 - 720 Δ` -/

private theorem odd_gt_one_not_dvd_pow2 (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    ∀ b : Nat, ¬ (m ∣ 2 ^ b) := by
  intro b
  induction b with
  | zero =>
    intro h
    have hle : m ≤ 1 := Nat.le_of_dvd (by decide) h
    omega
  | succ k ih =>
    intro hdvd
    have hcop : Nat.Coprime m 2 := by
      unfold Nat.Coprime
      have hg : Nat.gcd m 2 = Nat.gcd (m % 2) 2 := by
        rw [Nat.gcd_comm]
        exact Nat.gcd_rec 2 m
      rw [hg, hodd]
      decide
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow] at hdvd
    exact ih (hcop.dvd_of_dvd_mul_left hdvd)

/-- Complete antipodal-pair impossibility for irreducible `A_n` (`n ≥ 2`), `D_n` (`n ≥ 3`),
and exceptional / Leech shells `{12, 15, 24, 36, 60, 63, 120, 360, 98280}`.
(Irreducibility is essential: reducible `A_1^(2^b)` has `2^b` pairs, and `B_{2^k}`/`γ_d` have
`2^k`/`2^{d-1}` pairs.) -/
theorem coxeter_An_antipodal_ne_pow2 (n b : Nat) (hn : 2 ≤ n) :
    n * (n + 1) / 2 ≠ 2 ^ b := by
  intro heq
  have hprod : n * (n + 1) = 2 ^ (b + 1) := by
    have heven : 2 ∣ n * (n + 1) := by
      by_cases h : n % 2 = 0
      · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) (n + 1)
      · have h1 : (n + 1) % 2 = 0 := by omega
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h1) n
    have h2 : n * (n + 1) = 2 * (n * (n + 1) / 2) := (Nat.mul_div_cancel' heven).symm
    rw [h2, heq, Nat.pow_succ]
    omega
  by_cases h : n % 2 = 1
  · exact odd_gt_one_not_dvd_pow2 n (by omega) h (b + 1) ⟨n + 1, hprod.symm⟩
  · have hodd : (n + 1) % 2 = 1 := by omega
    exact odd_gt_one_not_dvd_pow2 (n + 1) (by omega) hodd (b + 1) ⟨n, by rw [Nat.mul_comm]; exact hprod.symm⟩

theorem coxeter_Dn_antipodal_ne_pow2 (n b : Nat) (hn : 3 ≤ n) :
    n * (n - 1) ≠ 2 ^ b := by
  intro heq
  by_cases h : n % 2 = 1
  · exact odd_gt_one_not_dvd_pow2 n (by omega) h b ⟨n - 1, heq.symm⟩
  · have hodd : (n - 1) % 2 = 1 := by omega
    have hge : 3 ≤ n - 1 := by omega
    exact odd_gt_one_not_dvd_pow2 (n - 1) hge hodd b ⟨n, by rw [Nat.mul_comm]; exact heq.symm⟩

theorem coxeter_exceptional_antipodal_ne_pow2 (b : Nat) :
    2 ^ b ≠ 12 ∧ 2 ^ b ≠ 15 ∧ 2 ^ b ≠ 24 ∧ 2 ^ b ≠ 36 ∧ 2 ^ b ≠ 60 ∧
    2 ^ b ≠ 63 ∧ 2 ^ b ≠ 120 ∧ 2 ^ b ≠ 360 ∧ 2 ^ b ≠ 98280 := by
  have h := SpiralConvergence.pow2_mod_three_ne_zero b
  omega

/-- Prime-power divisor sum `σ_3(p^m) = ∑_{j=0}^m (p^3)^j`. -/
def sigma3PrimePow (p : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => sigma3PrimePow p m * (p ^ 3) + 1

/-- Exact `2 × 2` Satake-Hecke recurrence over `ℤ`:
`σ_3(p^{m+2}) = (1 + p^3) σ_3(p^{m+1}) - p^3 σ_3(p^m)` for all `p, m : Nat`. -/
theorem satake_hecke_sigma3_recurrence (p m : Nat) :
    (sigma3PrimePow p (m + 2) : Int) =
      (1 + (p ^ 3 : Int)) * (sigma3PrimePow p (m + 1) : Int) -
      (p ^ 3 : Int) * (sigma3PrimePow p m : Int) := by
  have hs1 : sigma3PrimePow p (m + 1) = sigma3PrimePow p m * (p ^ 3) + 1 := rfl
  have hs2 : sigma3PrimePow p (m + 2) = sigma3PrimePow p (m + 1) * (p ^ 3) + 1 := rfl
  rw [hs2, hs1]
  have h1 : ((sigma3PrimePow p m * p ^ 3 + 1 : Nat) : Int) =
      (sigma3PrimePow p m : Int) * (p ^ 3 : Int) + 1 := by grind
  have h2 : (((sigma3PrimePow p m * p ^ 3 + 1) * p ^ 3 + 1 : Nat) : Int) =
      ((sigma3PrimePow p m : Int) * (p ^ 3 : Int) + 1) * (p ^ 3 : Int) + 1 := by grind
  rw [h2, h1]
  grind

/-- Exact integer verification of `Θ_{Λ_24} = E4^3 - 720 Δ` for `q^0..q^5`
using `E4 = 1 + 240q + 2160q^2 + 6720q^3 + 17520q^4 + 30240q^5` and
`τ(1..5) = [1, -24, 252, -1472, 4830]`. -/
theorem leech_minus_e4cube_prefix :
    let e0 : Int := 1; let e1 : Int := 240; let e2 : Int := 2160
    let e3 : Int := 6720; let e4 : Int := 17520; let e5 : Int := 30240
    -- E4^2 coefficients c0..c5
    let c0 := e0 * e0
    let c1 := 2 * e0 * e1
    let c2 := 2 * e0 * e2 + e1 * e1
    let c3 := 2 * e0 * e3 + 2 * e1 * e2
    let c4 := 2 * e0 * e4 + 2 * e1 * e3 + e2 * e2
    let c5 := 2 * e0 * e5 + 2 * e1 * e4 + 2 * e2 * e3
    -- E4^3 coefficients d0..d5
    let d0 := c0 * e0
    let d1 := c0 * e1 + c1 * e0
    let d2 := c0 * e2 + c1 * e1 + c2 * e0
    let d3 := c0 * e3 + c1 * e2 + c2 * e1 + c3 * e0
    let d4 := c0 * e4 + c1 * e3 + c2 * e2 + c3 * e1 + c4 * e0
    let d5 := c0 * e5 + c1 * e4 + c2 * e3 + c3 * e2 + c4 * e1 + c5 * e0
    d0 = 1 ∧
    d1 - 720 * 1 = 0 ∧
    d2 - 720 * (-24) = 196560 ∧
    d3 - 720 * 252 = 16773120 ∧
    d4 - 720 * (-1472) = 398034000 ∧
    d5 - 720 * 4830 = 4629381120 := by
  decide

end TriadCerts
end BareDefinition
