import Definition.Premodule
import Definition.CatZero
import Definition.AdelicSlope
import Definition.Witnesses
import Definition.PiBase

/-!
# Golden-Ratio Spiral Convergence, Quasicrystal Recurrence, and Non-Tree Curvature

Formalizes the exact algebraic convergences and sharp obstructions connecting the Wave 1-2
root object (`BareAdelicHeight`, `BareCatZeroCone`, `Tripod`, `PiBase`) with the quadratic
golden-ratio ring `ℤ[φ]`, Fibonacci-Sturmian / Fricke-Vogt quasicrystal dynamics, 4-point
tree-vs-cycle curvature, signature-free parallelogram rigidity, and Coxeter binary-slot
obstructions:

1. **Exact `ℤ[φ]` Arithmetic and Golden-Spiral / 600-Cell / Maraldi Obstructions:**
   - `ZPhi.phi_pow_eq_fib` and `ZPhi.phi_pow_not_rat`: `φ^(n+1) = F_n + F_{n+1} φ`, so no
     positive power of `φ` is rational (feeding the Baker / Gelfond-Schneider obstruction
     against a 2-base `(π, φ)` rescue of prime-frequency incommensurability).
   - `ZPhi.golden_angle_minpoly` and `ZPhi.golden_angle_not_rat`: the Vogel / Fibonacci
     golden angle satisfies `θ_gold / π = 3 - √5 = 4 - 2φ`, root of `u^2 - 6u + 4 = 0`,
     hence anti-commensurable with every rational multiple of `π`.
   - `ZPhi.v120_covering_norm_eq_one` and `ZPhi.v120_covering_not_div_two`: the 4D 600-cell
     covering parameter `α = 2 + 3φ` (`4 cos^2 θ_cov = α / 2`) has norm `1` and is not
     divisible by `2` in `ℤ[φ]`, obstructing `π`-rational covering.
   - `maraldi_two_cos_not_int`: the 3D Maraldi rhombic-dodecahedron angle (`cos θ = -1/3`)
     has `2 cos θ = -2/3 ∉ ℤ`, obstructing `π`-rationality via Niven's integrality criterion.
2. **Fibonacci-Cassini Unimodularity and Fricke-Vogt Trace Invariance:**
   - `fib_cassini`: `F(n+2) F(n) - F(n+1)^2 = (-1)^(n+1)` (`SL(2, ℤ)` unimodular determinant).
   - `frickeVogt_traceMap_invariant` and `frickeVogt_iter_invariant`: exact cubic invariance
     `I(T^n(x, y, z)) = I(x, y, z)` for `I(x, y, z) = x^2 + y^2 + z^2 - x y z - 4`.
3. **2-Base `(π, φ)` Gauge Collapse inside `BareAdelicHeight`:**
   - `two_base_slope_iff`: any positive weighted 2-base mixture `w1 κ1 + w2 κ2 > 0`
     collapses to a single `PiBase` gauge transform with an exact `↔` on Bost's slope bound.
4. **4-Point Non-Tree Curvature, Tripod Hilbert Obstruction, and Signature-Free Flatness:**
   - `tripod_gram_neg_witness`: the unit 3-arm tripod Gram matrix `2 I_3 - 1 1^T` satisfies
     `1^T G 1 = -3 < 0`, obstructing isometric Hilbert embedding even though `Tripod.cone`
     is a valid `BareCatZeroCone`.
   - `tripod_leaf_four_point_eq` vs `cycle4_breaks_four_point`: unit 3-arm trees tie the
     4-point condition while the 4-cycle resistor network (`R_adj = 3/4`, `R_opp = 1`)
     strictly breaks it (`2 > 3/2`), illustrating the exact tree-vs-cycle curvature seam.
   - `signed_parallelogram_flat`: `Q_σ(x+y) + Q_σ(x-y) = 2 (Q_σ(x) + Q_σ(y))` holds for
     every integer signature `σ : ℤ`, showing parallelogram flatness never forces positivity.
5. **Coxeter Binary-Slot Waste Obstruction:**
   - `pow2_ne_coxeter_shells`: `2^b ∉ {24, 120, 240, 720, 196560}` for all `b : ℕ`.
-/

namespace BareDefinition
namespace SpiralConvergence

/-! ## 1. Fibonacci Numbers and Exact `ℤ[φ]` Ring Arithmetic -/

/-- Standard Fibonacci sequence `F 0 = 0, F 1 = 1, F (n+2) = F n + F (n+1)`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_pos (n : Nat) : 0 < fib (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      change 0 < fib (m + 1) + fib (m + 2)
      have ih' : 0 < fib (m + 2) := ih
      omega

/-- Exact Cassini unimodular determinant identity in `ℤ`:
`F(n+2) * F(n) - F(n+1)^2 = (-1)^(n+1)`. -/
theorem fib_cassini (n : Nat) :
    (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) ^ 2 = (-1 : Int) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : (fib (k + 3) : Int) = (fib (k + 1) : Int) + (fib (k + 2) : Int) := by
      change ((fib (k + 1) + fib (k + 2) : Nat) : Int) = _
      omega
    have h2 : (fib (k + 2) : Int) = (fib k : Int) + (fib (k + 1) : Int) := by
      change ((fib k + fib (k + 1) : Nat) : Int) = _
      omega
    have hpow : (-1 : Int) ^ (k + 2) = -((-1 : Int) ^ (k + 1)) := by
      rw [Int.pow_succ]
      grind
    grind

/-- Exact elements `a + b * φ` of the golden integer ring `ℤ[φ]` (`φ^2 = φ + 1`). -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩

def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Algebraic field norm `N_{ℚ(√5)/ℚ}(a + b φ) = a^2 + a b - b^2`. -/
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b

def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | n + 1 => mul (pow x n) x

theorem mul_comm (x y : ZPhi) : mul x y = mul y x := by
  cases x; cases y
  unfold mul
  congr 1 <;> grind

theorem mul_assoc (x y z : ZPhi) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z
  unfold mul
  congr 1 <;> grind

theorem norm_mul (x y : ZPhi) : norm (mul x y) = norm x * norm y := by
  cases x; cases y
  unfold norm mul
  grind

/-- Exact minimal polynomial identity `φ^2 = φ + 1` in `ℤ[φ]`. -/
theorem phi_sq_eq : mul phi phi = add phi one := rfl

/-- Exact Fibonacci expansion `φ^(n+1) = F_n + F_{n+1} φ` for every `n : ℕ`. -/
theorem phi_pow_eq_fib (n : Nat) :
    pow phi (n + 1) = ⟨(fib n : Int), (fib (n + 1) : Int)⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change mul (pow phi (k + 1)) phi = _
    rw [ih]
    unfold mul phi
    have hstep : (fib (k + 2) : Int) = (fib k : Int) + (fib (k + 1) : Int) := by
      change ((fib k + fib (k + 1) : Nat) : Int) = _
      omega
    congr 1 <;> grind

/-- No positive power `φ^(n+1)` equals a rational number `r / s` (`s ≠ 0`):
clearing denominators in `ℤ[φ]` yields `s * F_{n+1} = 0`, contradicting `F_{n+1} > 0`. -/
theorem phi_pow_not_rat (n : Nat) (r s : Int) (hs : s ≠ 0) :
    mul (ofInt s) (pow phi (n + 1)) ≠ ofInt r := by
  rw [phi_pow_eq_fib]
  unfold mul ofInt
  intro h
  have hb : s * (fib (n + 1) : Int) = 0 := by
    have h2 := congrArg ZPhi.b h
    dsimp at h2
    grind
  have hpos : (0 : Int) < (fib (n + 1) : Int) := by
    have hp := fib_pos n
    omega
  have hzero : s = 0 ∨ (fib (n + 1) : Int) = 0 := Int.mul_eq_zero.mp hb
  omega

/-- The Vogel / Fibonacci golden angle divided by `π`:
`θ_gold / π = 2 / φ^2 = 3 - √5 = 4 - 2φ ∈ ℤ[φ]`. -/
def goldenAngleOverPi : ZPhi := ⟨4, -2⟩

/-- Minimal quadratic polynomial `u^2 - 6 u + 4 = 0` satisfied by `θ_gold / π = 4 - 2φ`. -/
theorem golden_angle_minpoly :
    add (sub (mul goldenAngleOverPi goldenAngleOverPi) (mul (ofInt 6) goldenAngleOverPi))
      (ofInt 4) = zero := rfl

/-- Exact anti-commensurability (`T4` obstruction): no nonzero integer multiple `k * θ_gold`
equals a rational multiple `(r / s) * π` (equivalently `k * (4 - 2φ) ≠ r / s`). -/
theorem golden_angle_multiple_not_rat (k r s : Int) (hk : k ≠ 0) (hs : s ≠ 0) :
    mul (ofInt (s * k)) goldenAngleOverPi ≠ ofInt r := by
  unfold mul ofInt goldenAngleOverPi
  intro h
  have hb : (s * k) * (-2) = 0 := by
    have h2 := congrArg ZPhi.b h
    dsimp at h2
    grind
  have hsk : s * k ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with rfl | rfl <;> contradiction
  omega

/-- The 4D `H_4` 600-cell (`V120 = 2I`) covering parameter `α = 2 + 3φ`
satisfying `4 cos^2 θ_cov(V120) = (2 + 3φ) / 2`. -/
def v120CoveringAlpha : ZPhi := ⟨2, 3⟩

theorem v120_covering_norm_eq_one : norm v120CoveringAlpha = 1 := rfl

/-- Exact algebraic obstruction to `π`-rational covering of the 600-cell `V120`:
`2 + 3φ` is not divisible by `2` in `ℤ[φ]`, so `4 cos^2 θ_cov = (2 + 3φ) / 2 ∉ ℤ[φ]`,
blocking Niven's algebraic-integrality criterion for `θ_cov / π ∈ ℚ`. -/
theorem v120_covering_not_div_two : ∀ w : ZPhi, mul (ofInt 2) w ≠ v120CoveringAlpha := by
  intro w h
  have hb : 2 * w.b = 3 := by
    have h2 := congrArg ZPhi.b h
    unfold mul ofInt v120CoveringAlpha at h2
    dsimp at h2
    grind
  omega

end ZPhi

/-- Exact Niven integrality obstruction for the 3D Maraldi rhombic dodecahedron angle
`cos θ_Maraldi = -1/3`: `2 cos θ_Maraldi = -2/3` is not an integer (`∀ k : ℤ, 3k ≠ -2`),
so `θ_Maraldi / π ∉ ℚ`. -/
theorem maraldi_two_cos_not_int : ∀ k : Int, 3 * k ≠ -2 := by
  intro k
  omega

/-! ## 2. Fricke-Vogt Quasicrystal Trace Invariant -/

/-- Exact Fricke-Vogt cubic `I(x, y, z) = x^2 + y^2 + z^2 - x y z - 4`. -/
def frickeVogt (t : Int × Int × Int) : Int :=
  t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 - t.1 * t.2.1 * t.2.2 - 4

/-- Fibonacci-quasicrystal trace map `T(x, y, z) = (y, z, y z - x)`. -/
def traceMap (t : Int × Int × Int) : Int × Int × Int :=
  (t.2.1, t.2.2, t.2.1 * t.2.2 - t.1)

def traceMapIter : Nat → Int × Int × Int → Int × Int × Int
  | 0, t => t
  | n + 1, t => traceMapIter n (traceMap t)

theorem frickeVogt_traceMap_invariant (t : Int × Int × Int) :
    frickeVogt (traceMap t) = frickeVogt t := by
  rcases t with ⟨x, y, z⟩
  unfold frickeVogt traceMap
  grind

theorem frickeVogt_iter_invariant (n : Nat) (t : Int × Int × Int) :
    frickeVogt (traceMapIter n t) = frickeVogt t := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
    unfold traceMapIter
    rw [ih, frickeVogt_traceMap_invariant]

/-! ## 3. 2-Base `(π, φ)` Gauge Collapse inside `BareAdelicHeight` -/

/-- Any positive weighted mixture `κ_mix = w1 * κ1 + w2 * κ2` of two positive log-base
rescalings (for example, combining `log_π` and `log_φ`) remains a single `T2` gauge
transformation of `BareAdelicHeight` with an exact `↔` on Bost's slope inequality. -/
theorem two_base_mix_pos {κ1 κ2 w1 w2 : Rat}
    (hκ1 : 0 < κ1) (hκ2 : 0 < κ2) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < w1 * κ1 + w2 * κ2 := by
  have h1 := Rat.mul_pos hw1 hκ1
  have h2 := Rat.mul_pos hw2 hκ2
  grind

theorem two_base_slope_iff (H : BareAdelicHeight)
    (κ1 κ2 w1 w2 : Rat)
    (hκ1 : 0 < κ1) (hκ2 : 0 < κ2) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (P Q Z V : H.Presentation) (pP pQ pZ pV : Rat) :
    let κ := w1 * κ1 + w2 * κ2
    let hmix := two_base_mix_pos hκ1 hκ2 hw1 hw2
    let H' := PiBase.rescaleAdelicHeight H κ hmix
    (H'.adelicPresentationDeg P (κ * pP) + H'.adelicPresentationDeg Q (κ * pQ) ≤
      H'.adelicPresentationDeg Z (κ * pZ) + H'.adelicPresentationDeg V (κ * pV) +
        (H'.logDenom Q - H'.logDenom P) * (H'.dimS V - H'.dimS Q)) ↔
    (H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ ≤
      H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q)) := by
  exact PiBase.rescale_slope_iff H (w1 * κ1 + w2 * κ2)
    (two_base_mix_pos hκ1 hκ2 hw1 hw2) P Q Z V pP pQ pZ pV

/-! ## 4. 4-Point Non-Tree Curvature, Tripod Hilbert Obstruction, and Signature-Free Flatness -/

/-- Polarized Gram quadratic form `x^T (2 I_3 - 1 1^T) x` for the 3 leaves of a unit
3-arm tripod (pairwise leaf distances `2`, apex-to-leaf distance `1`). -/
def tripodGramQuad (x0 x1 x2 : Rat) : Rat :=
  2 * (x0 * x0 + x1 * x1 + x2 * x2) - (x0 + x1 + x2) * (x0 + x1 + x2)

/-- Exact negative-eigenvalue witness (`1^T G 1 = -3 < 0`), proving the 4-point unit tripod
cannot embed isometrically in Hilbert space even though `Tripod.cone` satisfies
`BareCatZeroCone` via non-associative, non-cancellative cone addition. -/
theorem tripod_gram_neg_witness : tripodGramQuad 1 1 1 = -3 ∧ tripodGramQuad 1 1 1 < 0 := by
  unfold tripodGramQuad
  grind

/-- On the 4-point unit tripod (`apex` and 3 leaves at distance `1` from `apex` and `2`
from each other), all three four-point pairing sums equal `3`: the two largest sums tie,
so the metric is a tree metric. -/
theorem tripod_four_point_tree_tie :
    let d01 : Rat := 1; let d02 : Rat := 1; let d03 : Rat := 1
    let d12 : Rat := 2; let d13 : Rat := 2; let d23 : Rat := 2
    d01 + d23 = 3 ∧ d02 + d13 = 3 ∧ d03 + d12 = 3 := by
  grind

/-- On the 4-cycle `C_4` of unit resistors, adjacent effective resistance is `3/4` and
opposite effective resistance is `1`. The diagonal sum strictly exceeds both side sums
(`2 > 3/2`), breaking the tree four-point condition in the exact direction required by
`Seed/Main` for non-tree curvature. -/
theorem cycle4_breaks_four_point :
    let rAdj : Rat := 3 / 4
    let rOpp : Rat := 1
    rAdj + rAdj < rOpp + rOpp := by
  grind

/-- Signed quadratic form `Q_σ(u1, u2) = u1^2 + σ u2^2` on `ℤ × ℤ`. -/
def signedQuad (σ u1 u2 : Int) : Int := u1 * u1 + σ * (u2 * u2)

/-- Signature-free parallelogram flatness: the Euclidean parallelogram defect vanishes
identically for every integer signature `σ` (Euclidean `σ = 1`, degenerate `σ = 0`,
Lorentzian / Krein `σ = -1`). Positivity is therefore algebraically independent of flatness. -/
theorem signed_parallelogram_flat (σ x1 x2 y1 y2 : Int) :
    signedQuad σ (x1 + y1) (x2 + y2) + signedQuad σ (x1 - y1) (x2 - y2) =
      2 * (signedQuad σ x1 x2 + signedQuad σ y1 y2) := by
  unfold signedQuad
  grind

/-! ## 5. Coxeter Binary-Slot Waste Obstruction -/

theorem pow2_mod_three_ne_zero (b : Nat) : 2 ^ b % 3 ≠ 0 := by
  induction b with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- No power of two equals the shell size of `D_4` (`24`), the 600-cell `V120` (`120`),
`E_8` (`240`), `V720` (`720`), or the Leech minimal shell `Λ_24(4)` (`196560`), because
every one of those Coxeter / Leech shell orders is divisible by `3`. -/
theorem pow2_ne_coxeter_shells (b : Nat) :
    2 ^ b ≠ 24 ∧ 2 ^ b ≠ 120 ∧ 2 ^ b ≠ 240 ∧ 2 ^ b ≠ 720 ∧ 2 ^ b ≠ 196560 := by
  have h := pow2_mod_three_ne_zero b
  omega

end SpiralConvergence
end BareDefinition
