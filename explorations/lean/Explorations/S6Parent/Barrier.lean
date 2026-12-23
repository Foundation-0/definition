/-!
# Positivity-Integrality Information Barrier

Pure-`Init` (zero-Mathlib) formalization of the exact information wall separating averaged/PSD
positivity data from pointwise integrality:
1. `(Z/2)^2` root-flip invariance of polynomial autocorrelation: all four root-flips of
   `(x - r1)(x - r2)` produce the identical autocorrelation vector universally over `Int`, while
   flipping `(x - r) |-> (1 - r*x)` destroys vanishing at `x = r` (`1 - r^2 != 0` for `|r| >= 2`,
   negating the finite `p`-adic valuation of the root).
2. Marked `(j - 1)`-jet hierarchy (`j = 1..6`): `f_j = (x - 2)^j` and
   `g_j = (1 - 2*x) * (x - 2)^(j - 1)` share identical autocorrelation and identical `(j - 2)`-jets
   at `x = 2`, separated minimally at order `j - 1` (`0` vs `-3 * (j - 1)!`).
3. Higher-difference moment-map kernel: cleared distributions `p = (1, 0, 1)` and `q = (0, 2, 0)`
   on `{-1, 0, 1}` agree on every affine observable `a + b*x` (orders `0, 1`), differ by the
   second-difference kernel `(1, -2, 1)`, and are separated at order `2` (`2 != 0`).
4. Exact Vandermonde reconstruction: `det = 2 != 0` on `{-1, 0, 1}` recovers `2 * (w0, w1, w2)`
   uniquely from `(m0, m1, m2)` (plus 4-point third-difference `(1, -3, 3, -1)` and `det = 12`).
5. `Z/4` perfect sequence `u = (1, 1, 1, -1)`: flat cyclic autocorrelation `(4, 0, 0, 0)` and
   universal PSD preservation `auto(f * u) = 4 * auto(f)`, while every coordinate of `f * u` has
   the exact parity of `f0 + f1 + f2 + f3`, breaking integrality of `(1/2)(f * u)` whenever the
   sum is odd (`312 / 625` in `{-2..2}^4`).
-/

namespace BareDefinition.S6Parent.Barrier

/-- Exact linear autocorrelation `(a0, a1, a2) |-> (c0, c1, c2, c3, c4)` of a degree-2 polynomial
    `a0 + a1*x + a2*x^2` (coefficients of `P(x) * P^{rev}(x)`). -/
def autoDeg2 (a0 a1 a2 : Int) : Int × Int × Int × Int × Int :=
  (a0 * a2,
   a0 * a1 + a1 * a2,
   a0 * a0 + a1 * a1 + a2 * a2,
   a1 * a0 + a2 * a1,
   a2 * a0)

/-- Polynomial multiplication over `Int` represented as coefficient lists `[c0, c1, ...]`. -/
def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

def polyAutocorr (p : List Int) : List Int := polyMul p p.reverse

def polyEval (p : List Int) (x : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + x * polyEval cs x

def polyDerivAux (idx : Nat) : List Int → List Int
  | [] => []
  | c :: cs => ((idx : Int) * c) :: polyDerivAux (idx + 1) cs

def polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

def polyDerivK : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p => polyDerivK k (polyDeriv p)

def powLinear (lin : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul lin (powLinear lin n)

def factInt : Nat → Int
  | 0 => 1
  | n + 1 => ((n + 1 : Nat) : Int) * factInt n

/-- Cyclic autocorrelation of a length-4 integer vector on `Z/4`. -/
def cycAuto4 (f0 f1 f2 f3 : Int) : Int × Int × Int × Int :=
  (f0 * f0 + f1 * f1 + f2 * f2 + f3 * f3,
   f0 * f1 + f1 * f2 + f2 * f3 + f3 * f0,
   f0 * f2 + f1 * f3 + f2 * f0 + f3 * f1,
   f0 * f3 + f1 * f0 + f2 * f1 + f3 * f2)

/-- Cyclic convolution of `(f0, f1, f2, f3)` with the `Z/4` perfect sequence `u = (1, 1, 1, -1)`. -/
def convU4 (f0 f1 f2 f3 : Int) : Int × Int × Int × Int :=
  (f0 - f1 + f2 + f3,
   f0 + f1 - f2 + f3,
   f0 + f1 + f2 - f3,
   -f0 + f1 + f2 + f3)

private theorem int_neg_mul_both (a b : Int) : (-a) * (-b) = a * b := Int.neg_mul_neg a b

/-- Theorem 1 (`(Z/2)^2` root-flip autocorrelation invariance): Universally over all `r1, r2 : Int`,
    all four root-flips `(x - r1)(x - r2)`, `(1 - r1*x)(x - r2)`, `(x - r1)(1 - r2*x)`, and
    `(1 - r1*x)(1 - r2*x)` have the EXACT SAME autocorrelation vector, while flipping `(x - r)`
    to `(1 - r*x)` breaks vanishing at `x = r` (`1 - r^2 != 0` for `r >= 2`). -/
theorem barrier_root_flip_z2_autocorrelation_invariance_universal (r1 r2 : Int) :
    -- (x - r1)(x - r2) = (r1*r2) + (-(r1 + r2))*x + 1*x^2
    -- (1 - r1*x)(x - r2) = (-r2) + (1 + r1*r2)*x + (-r1)*x^2
    -- (x - r1)(1 - r2*x) = (-r1) + (1 + r1*r2)*x + (-r2)*x^2
    -- (1 - r1*x)(1 - r2*x) = 1 + (-(r1 + r2))*x + (r1*r2)*x^2
    let a00 := autoDeg2 (r1 * r2) (-(r1 + r2)) 1
    let a10 := autoDeg2 (-r2) (1 + r1 * r2) (-r1)
    let a01 := autoDeg2 (-r1) (1 + r1 * r2) (-r2)
    let a11 := autoDeg2 1 (-(r1 + r2)) (r1 * r2)
    (a10 = a00 ∧ a01 = a00 ∧ a11 = a00) ∧
    (∀ r : Int, 2 ≤ r → 1 - r * r < 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- a10 = a00
    dsimp [autoDeg2]
    have c0 : (-r2) * (-r1) = r1 * r2 * 1 := by
      rw [Int.neg_mul_neg, Int.mul_comm r2 r1, Int.mul_one]
    have c1 : (-r2) * (1 + r1 * r2) + (1 + r1 * r2) * (-r1) =
        r1 * r2 * -(r1 + r2) + -(r1 + r2) * 1 := by
      rw [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_one,
          Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.mul_add, Int.neg_add, Int.neg_add]
      have e1 : -(r2 * (r1 * r2)) = -(r1 * r2 * r2) := by congr 1; ac_rfl
      have e2 : -(r1 * r2 * r1) = -(r1 * r2 * r1) := rfl
      rw [e1]
      ac_rfl
    have c2 : (-r2) * (-r2) + (1 + r1 * r2) * (1 + r1 * r2) + (-r1) * (-r1) =
        r1 * r2 * (r1 * r2) + -(r1 + r2) * -(r1 + r2) + 1 := by
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg,
          Int.add_mul 1 (r1 * r2), Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
          Int.add_mul r1 r2, Int.mul_add, Int.mul_add, Int.mul_comm r2 r1]
      ac_rfl
    have c3 : (1 + r1 * r2) * (-r2) + (-r1) * (1 + r1 * r2) =
        -(r1 + r2) * (r1 * r2) + 1 * -(r1 + r2) := by
      rw [Int.mul_comm (1 + r1 * r2) (-r2), Int.mul_comm (-r1) (1 + r1 * r2),
          Int.mul_comm (-(r1 + r2)) (r1 * r2), Int.mul_comm 1 (-(r1 + r2))]
      exact c1
    have c4 : (-r1) * (-r2) = 1 * (r1 * r2) := by
      rw [Int.neg_mul_neg, Int.one_mul]
    rw [c0, c1, c2, c3, c4]
  · -- a01 = a00
    dsimp [autoDeg2]
    have c0 : (-r1) * (-r2) = r1 * r2 * 1 := by
      rw [Int.neg_mul_neg, Int.mul_one]
    have c1 : (-r1) * (1 + r1 * r2) + (1 + r1 * r2) * (-r2) =
        r1 * r2 * -(r1 + r2) + -(r1 + r2) * 1 := by
      rw [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_one,
          Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.mul_add, Int.neg_add, Int.neg_add]
      have e1 : -(r1 * (r1 * r2)) = -(r1 * r2 * r1) := by congr 1; ac_rfl
      rw [e1]
      ac_rfl
    have c2 : (-r1) * (-r1) + (1 + r1 * r2) * (1 + r1 * r2) + (-r2) * (-r2) =
        r1 * r2 * (r1 * r2) + -(r1 + r2) * -(r1 + r2) + 1 := by
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg,
          Int.add_mul 1 (r1 * r2), Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
          Int.add_mul r1 r2, Int.mul_add, Int.mul_add, Int.mul_comm r2 r1]
      ac_rfl
    have c3 : (1 + r1 * r2) * (-r1) + (-r2) * (1 + r1 * r2) =
        -(r1 + r2) * (r1 * r2) + 1 * -(r1 + r2) := by
      rw [Int.mul_comm (1 + r1 * r2) (-r1), Int.mul_comm (-r2) (1 + r1 * r2),
          Int.mul_comm (-(r1 + r2)) (r1 * r2), Int.mul_comm 1 (-(r1 + r2))]
      exact c1
    have c4 : (-r2) * (-r1) = 1 * (r1 * r2) := by
      rw [Int.neg_mul_neg, Int.mul_comm r2 r1, Int.one_mul]
    rw [c0, c1, c2, c3, c4]
  · -- a11 = a00
    dsimp [autoDeg2]
    have c0 : 1 * (r1 * r2) = r1 * r2 * 1 := Int.mul_comm 1 (r1 * r2)
    have c1 : 1 * -(r1 + r2) + -(r1 + r2) * (r1 * r2) =
        r1 * r2 * -(r1 + r2) + -(r1 + r2) * 1 := by
      rw [Int.mul_comm 1 (-(r1 + r2)), Int.mul_comm (-(r1 + r2)) (r1 * r2), Int.add_comm]
    have c2 : 1 + -(r1 + r2) * -(r1 + r2) + r1 * r2 * (r1 * r2) =
        r1 * r2 * (r1 * r2) + -(r1 + r2) * -(r1 + r2) + 1 := by ac_rfl
    have c3 : -(r1 + r2) * 1 + r1 * r2 * -(r1 + r2) =
        -(r1 + r2) * (r1 * r2) + 1 * -(r1 + r2) := by
      rw [Int.mul_comm 1 (-(r1 + r2)), Int.mul_comm (-(r1 + r2)) (r1 * r2), Int.add_comm]
    have c4 : r1 * r2 * 1 = 1 * (r1 * r2) := Int.mul_comm (r1 * r2) 1
    rw [c0, c1, c2, c3, c4]
  · intro r hr
    have hr0 : 0 ≤ r := Int.le_trans (by decide) hr
    have h4 : (2 : Int) * 2 ≤ r * r :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hr (by decide))
                   (Int.mul_le_mul_of_nonneg_right hr hr0)
    have h14 : (1 : Int) < 2 * 2 := by decide
    have hlt : (1 : Int) < r * r := Int.lt_of_lt_of_le h14 h4
    exact Int.sub_neg_of_lt hlt

/-- Exact list-equality check on `Int` lists without pulling `BEq Int` axioms. -/
def intEqb : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => a == b
  | Int.negSucc a, Int.negSucc b => a == b
  | _, _ => false

def listIntEqb : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => intEqb x y && listIntEqb xs ys
  | _, _ => false

/-- Check marked `(j - 1)`-jet hierarchy for `j = 1..6`:
    `f_j = (x - 2)^j` and `g_j = (1 - 2*x) * (x - 2)^(j - 1)` have identical autocorrelation,
    identical `(j - 2)`-jets at `x = 2` (all 0), and strict separation at order `j - 1`
    (`0` vs `-3 * (j - 1)!`). -/
def checkJetHierarchy1to6 : Bool :=
  ([1, 2, 3, 4, 5, 6] : List Nat).all (fun j =>
    let fj := powLinear [-2, 1] j
    let gj := polyMul [1, -2] (powLinear [-2, 1] (j - 1))
    let autoSame := listIntEqb (polyAutocorr fj) (polyAutocorr gj)
    let lowerBlind := (List.range (j - 1)).all (fun k =>
      intEqb (polyEval (polyDerivK k fj) 2) 0 &&
      intEqb (polyEval (polyDerivK k gj) 2) 0)
    let topSep :=
      intEqb (polyEval (polyDerivK (j - 1) fj) 2) 0 &&
      intEqb (polyEval (polyDerivK (j - 1) gj) 2) (-3 * factInt (j - 1))
    autoSame && lowerBlind && topSep)

/-- Theorem 2 (Marked `(j - 1)`-jet hierarchy `j = 1..6`): Autocorrelation plus `(j - 2)`-jets
    at `x = 2` cannot distinguish `(x - 2)^j` from `(1 - 2*x)(x - 2)^(j - 1)`, while the marked
    `(j - 1)`-jet separates them cleanly (`0` vs `-3 * (j - 1)!`). -/
theorem barrier_root_flip_marked_jet_hierarchy :
    checkJetHierarchy1to6 = true := by
  decide

/-- Theorem 3 (Higher-difference moment-map kernel): On `{-1, 0, 1}`, cleared distributions
    `p = (1, 0, 1)` and `q = (0, 2, 0)` agree identically on EVERY affine observable `a + b * x`
    (matching orders `0, 1`), differ by the second-difference kernel `(1, -2, 1)`, and are
    strictly separated at order `2` (`2 != 0`). -/
theorem barrier_moment_kernel_affine_blindness_universal (a b : Int) :
    (1 * (a + b * (-1)) + 0 * (a + b * 0) + 1 * (a + b * 1) =
     0 * (a + b * (-1)) + 2 * (a + b * 0) + 0 * (a + b * 1)) ∧
    ((1 : Int) - 0 = 1 ∧ (0 : Int) - 2 = -2 ∧ (1 : Int) - 0 = 1) ∧
    (1 * ((-1 : Int) * (-1)) + 0 * (0 * 0) + 1 * (1 * 1) = 2 ∧
     0 * ((-1 : Int) * (-1)) + 2 * (0 * 0) + 0 * (1 * 1) = 0 ∧
     (2 : Int) ≠ 0) := by
  refine ⟨?_, by decide, by decide⟩
  rw [Int.one_mul, Int.one_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul,
      Int.mul_zero, Int.add_zero, Int.add_zero, Int.zero_add, Int.add_zero,
      Int.mul_one, Int.mul_neg, Int.mul_one]
  have h2 : 2 * a = a + a := by
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
  rw [h2]
  have hre : a + -b + (a + b) = (-b + b) + (a + a) := by ac_rfl
  rw [hre, Int.add_left_neg, Int.zero_add]

/-- Theorem 4 (Exact Vandermonde reconstruction, `det = 2` and `4`-point `det = 12`):
    Universally over `w0, w1, w2 : Int`, moments `(m0, m1, m2)` on `{-1, 0, 1}` reconstruct
    `(2*w0, 2*w1, 2*w2)` uniquely via exact determinant `2`, and the 4-point third difference
    `(1, -3, 3, -1)` on `{-1, 0, 1, 2}` kills orders `0, 1, 2` with Vandermonde `det = 12`. -/
theorem barrier_vandermonde_det2_exact_reconstruction_universal (w0 w1 w2 : Int) :
    let m0 := w0 + w1 + w2
    let m1 := -w0 + w2
    let m2 := w0 + w2
    (m2 - m1 = 2 * w0 ∧ 2 * m0 - 2 * m2 = 2 * w1 ∧ m2 + m1 = 2 * w2) ∧
    -- 3x3 Vandermonde det on {-1, 0, 1} = (0 - (-1)) * (1 - (-1)) * (1 - 0) = 2
    ((0 - (-1 : Int)) * (1 - (-1 : Int)) * (1 - 0) = 2) ∧
    -- 4-point third difference (1, -3, 3, -1) on {-1, 0, 1, 2}: kills deg 0, 1, 2; sep at deg 3; det = 12
    ((1 : Int) + (-3) + 3 + (-1) = 0 ∧
     1 * (-1 : Int) + (-3) * 0 + 3 * 1 + (-1) * 2 = 0 ∧
     1 * 1 + (-3) * 0 + 3 * 1 + (-1) * 4 = 0 ∧
     1 * (-1 : Int) + (-3) * 0 + 3 * 1 + (-1) * 8 = -6 ∧
     (0 - (-1 : Int)) * (1 - (-1)) * (2 - (-1)) * (1 - 0) * (2 - 0) * (2 - 1) = 12) := by
  refine ⟨⟨?_, ?_, ?_⟩, by decide, by decide⟩
  · rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have h2 : 2 * w0 = w0 + w0 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2]
    have hre : w0 + w2 + (w0 + -w2) = (w2 + -w2) + (w0 + w0) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  · rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add]
    have hre : 2 * w0 + 2 * w1 + 2 * w2 + (-(2 * w0) + -(2 * w2)) =
        (2 * w0 + -(2 * w0)) + (2 * w2 + -(2 * w2)) + 2 * w1 := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
  · have h2 : 2 * w2 = w2 + w2 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2]
    have hre : w0 + w2 + (-w0 + w2) = (w0 + -w0) + (w2 + w2) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]

/-- Theorem 5 (`Z/4` perfect sequence PSD preservation): `u = (1, 1, 1, -1)` has flat cyclic
    autocorrelation `(4, 0, 0, 0)` and universally preserves cyclic autocorrelation under
    convolution: `cycAuto4 (convU4 f) = 4 * cycAuto4 f` for EVERY `(f0, f1, f2, f3) : Int^4`. -/
theorem barrier_z4_perfect_sequence_preserves_psd_universal (f0 f1 f2 f3 : Int) :
    cycAuto4 1 1 1 (-1) = (4, 0, 0, 0) ∧
    let (g0, g1, g2, g3) := convU4 f0 f1 f2 f3
    let (a0, a1, a2, a3) := cycAuto4 f0 f1 f2 f3
    cycAuto4 g0 g1 g2 g3 = (4 * a0, 4 * a1, 4 * a2, 4 * a3) := by
  refine ⟨by decide, ?_⟩
  dsimp only [convU4, cycAuto4]
  -- Introduce s = f0 + f1 + f2 + f3 so g_0 = s - 2*f1, g_1 = s - 2*f2, g_2 = s - 2*f3, g_3 = s - 2*f0!
  let s := f0 + f1 + f2 + f3
  have hg0 : f0 - f1 + f2 + f3 = s - 2 * f1 := by
    dsimp [s]
    have h2 : 2 * f1 = f1 + f1 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    have hre : f0 + f1 + f2 + f3 + (-f1 + -f1) = (f1 + -f1) + (f0 + -f1 + f2 + f3) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  have hg1 : f0 + f1 - f2 + f3 = s - 2 * f2 := by
    dsimp [s]
    have h2 : 2 * f2 = f2 + f2 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    have hre : f0 + f1 + f2 + f3 + (-f2 + -f2) = (f2 + -f2) + (f0 + f1 + -f2 + f3) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  have hg2 : f0 + f1 + f2 - f3 = s - 2 * f3 := by
    dsimp [s]
    have h2 : 2 * f3 = f3 + f3 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    have hre : f0 + f1 + f2 + f3 + (-f3 + -f3) = (f3 + -f3) + (f0 + f1 + f2 + -f3) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  have hg3 : -f0 + f1 + f2 + f3 = s - 2 * f0 := by
    dsimp [s]
    have h2 : 2 * f0 = f0 + f0 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg, Int.neg_add]
    have hre : f0 + f1 + f2 + f3 + (-f0 + -f0) = (f0 + -f0) + (-f0 + f1 + f2 + f3) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  rw [hg0, hg1, hg2, hg3]
  -- Helper: (s - 2*x) * (s - 2*y) = s*s - 2*s*x - 2*s*y + 4*(x*y)
  have hpair : ∀ x y : Int, (s - 2 * x) * (s - 2 * y) =
      s * s + (-(2 * s * x) + -(2 * s * y)) + 4 * (x * y) := by
    intro x y
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : s * (2 * y) = 2 * s * y := by ac_rfl
    have a2 : (2 * x) * s = 2 * s * x := by ac_rfl
    have a3 : (2 * x) * (2 * y) = 4 * (x * y) := by
      have hx : (2 * x) * (2 * y) = (2 * 2) * (x * y) := by ac_rfl
      exact hx
    rw [a1, a2, a3, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
        Int.neg_neg]
    ac_rfl
  -- Sum of 4 pairs for any permutation (x0,x1,x2,x3) and (y0,y1,y2,y3) both summing to s:
  have hsum4 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Int,
      x0 + x1 + x2 + x3 = s → y0 + y1 + y2 + y3 = s →
      (s - 2 * x0) * (s - 2 * y0) + (s - 2 * x1) * (s - 2 * y1) +
      (s - 2 * x2) * (s - 2 * y2) + (s - 2 * x3) * (s - 2 * y3) =
      4 * (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) := by
    intro x0 x1 x2 x3 y0 y1 y2 y3 hx hy
    rw [hpair x0 y0, hpair x1 y1, hpair x2 y2, hpair x3 y3]
    have hfour : ∀ z : Int, z + z + z + z = 4 * z := fun z => by
      rw [show (4 : Int) = 1 + 1 + 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
    have htwo2 : ∀ z : Int, 2 * z + 2 * z = 4 * z := fun z => by
      rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul]
    have hs4 : s * s + s * s + s * s + s * s = 4 * (s * s) := hfour (s * s)
    have h2x : -(2 * s * x0) + -(2 * s * x1) + -(2 * s * x2) + -(2 * s * x3) = -(2 * (s * s)) := by
      rw [← Int.neg_add, ← Int.neg_add, ← Int.neg_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add,
          hx, Int.mul_assoc]
    have h2y : -(2 * s * y0) + -(2 * s * y1) + -(2 * s * y2) + -(2 * s * y3) = -(2 * (s * s)) := by
      rw [← Int.neg_add, ← Int.neg_add, ← Int.neg_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add,
          hy, Int.mul_assoc]
    have hkill : 4 * (s * s) + (-(2 * (s * s)) + -(2 * (s * s))) = 0 := by
      rw [← Int.neg_add, htwo2 (s * s), Int.add_right_neg]
    have hre :
        (s * s + (-(2 * s * x0) + -(2 * s * y0)) + 4 * (x0 * y0)) +
        (s * s + (-(2 * s * x1) + -(2 * s * y1)) + 4 * (x1 * y1)) +
        (s * s + (-(2 * s * x2) + -(2 * s * y2)) + 4 * (x2 * y2)) +
        (s * s + (-(2 * s * x3) + -(2 * s * y3)) + 4 * (x3 * y3)) =
        ((s * s + s * s + s * s + s * s) +
         ((-(2 * s * x0) + -(2 * s * x1) + -(2 * s * x2) + -(2 * s * x3)) +
          (-(2 * s * y0) + -(2 * s * y1) + -(2 * s * y2) + -(2 * s * y3)))) +
        (4 * (x0 * y0) + 4 * (x1 * y1) + 4 * (x2 * y2) + 4 * (x3 * y3)) := by ac_rfl
    rw [hre, hs4, h2x, h2y, hkill, Int.zero_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
  have hs0 : f1 + f2 + f3 + f0 = s := by dsimp [s]; ac_rfl
  have hs1 : f2 + f3 + f0 + f1 = s := by dsimp [s]; ac_rfl
  have hs2 : f3 + f0 + f1 + f2 = s := by dsimp [s]; ac_rfl
  have hs3 : f0 + f1 + f2 + f3 = s := rfl
  have c0 : (s - 2 * f1) * (s - 2 * f1) + (s - 2 * f2) * (s - 2 * f2) +
            (s - 2 * f3) * (s - 2 * f3) + (s - 2 * f0) * (s - 2 * f0) =
            4 * (f0 * f0 + f1 * f1 + f2 * f2 + f3 * f3) := by
    rw [hsum4 f1 f2 f3 f0 f1 f2 f3 f0 hs0 hs0]
    congr 1; ac_rfl
  have c1 : (s - 2 * f1) * (s - 2 * f2) + (s - 2 * f2) * (s - 2 * f3) +
            (s - 2 * f3) * (s - 2 * f0) + (s - 2 * f0) * (s - 2 * f1) =
            4 * (f0 * f1 + f1 * f2 + f2 * f3 + f3 * f0) := by
    rw [hsum4 f1 f2 f3 f0 f2 f3 f0 f1 hs0 hs1]
    congr 1; ac_rfl
  have c2 : (s - 2 * f1) * (s - 2 * f3) + (s - 2 * f2) * (s - 2 * f0) +
            (s - 2 * f3) * (s - 2 * f1) + (s - 2 * f0) * (s - 2 * f2) =
            4 * (f0 * f2 + f1 * f3 + f2 * f0 + f3 * f1) := by
    rw [hsum4 f1 f2 f3 f0 f3 f0 f1 f2 hs0 hs2]
    congr 1; ac_rfl
  have c3 : (s - 2 * f1) * (s - 2 * f0) + (s - 2 * f2) * (s - 2 * f1) +
            (s - 2 * f3) * (s - 2 * f2) + (s - 2 * f0) * (s - 2 * f3) =
            4 * (f0 * f3 + f1 * f0 + f2 * f1 + f3 * f2) := by
    rw [hsum4 f1 f2 f3 f0 f0 f1 f2 f3 hs0 hs3]
    congr 1; ac_rfl
  rw [c0, c1, c2, c3]

/-- Theorem 6 (`Z/4` perfect sequence breaks integrality on every odd-sum input):
    Every coordinate `g_k` of `convU4 f` satisfies `g_k = s - 2 * f_{k+1}` where
    `s = f0 + f1 + f2 + f3`, so `2 | g_k <-> 2 | s`; hence whenever `s` is odd (e.g.
    `f = (1, 0, 0, 0)`), `(1/2) * (f * u)` is strictly non-integral while preserving PSD! -/
theorem barrier_z4_perfect_sequence_breaks_integrality_universal (f0 f1 f2 f3 : Int) :
    let (g0, g1, g2, g3) := convU4 f0 f1 f2 f3
    let s := f0 + f1 + f2 + f3
    (s - g0 = 2 * f1 ∧ s - g1 = 2 * f2 ∧ s - g2 = 2 * f3 ∧ s - g3 = 2 * f0) ∧
    (¬ (2 ∣ s) → ¬ (2 ∣ g0) ∧ ¬ (2 ∣ g1) ∧ ¬ (2 ∣ g2) ∧ ¬ (2 ∣ g3)) := by
  dsimp only [convU4]
  let s := f0 + f1 + f2 + f3
  have e0 : s - (f0 - f1 + f2 + f3) = 2 * f1 := by
    dsimp [s]
    have h2 : 2 * f1 = f1 + f1 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add,
        Int.neg_neg]
    have hre : f0 + f1 + f2 + f3 + (-f0 + f1 + -f2 + -f3) =
        (f0 + -f0) + (f2 + -f2) + (f3 + -f3) + (f1 + f1) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add,
        Int.zero_add]
  have e1 : s - (f0 + f1 - f2 + f3) = 2 * f2 := by
    dsimp [s]
    have h2 : 2 * f2 = f2 + f2 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add,
        Int.neg_neg]
    have hre : f0 + f1 + f2 + f3 + (-f0 + -f1 + f2 + -f3) =
        (f0 + -f0) + (f1 + -f1) + (f3 + -f3) + (f2 + f2) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add,
        Int.zero_add]
  have e2 : s - (f0 + f1 + f2 - f3) = 2 * f3 := by
    dsimp [s]
    have h2 : 2 * f3 = f3 + f3 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add,
        Int.neg_neg]
    have hre : f0 + f1 + f2 + f3 + (-f0 + -f1 + -f2 + f3) =
        (f0 + -f0) + (f1 + -f1) + (f2 + -f2) + (f3 + f3) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add,
        Int.zero_add]
  have e3 : s - (-f0 + f1 + f2 + f3) = 2 * f0 := by
    dsimp [s]
    have h2 : 2 * f0 = f0 + f0 := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
    have hre : f0 + f1 + f2 + f3 + (f0 + -f1 + -f2 + -f3) =
        (f1 + -f1) + (f2 + -f2) + (f3 + -f3) + (f0 + f0) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add,
        Int.zero_add]
  have hlift : ∀ g x : Int, s - g = 2 * x → ¬ (2 ∣ s) → ¬ (2 ∣ g) := by
    intro g x heq hns hg
    rcases hg with ⟨k, rfl⟩
    apply hns
    refine ⟨x + k, ?_⟩
    rw [Int.mul_add, ← heq, Int.sub_add_cancel]
  exact ⟨⟨e0, e1, e2, e3⟩, fun hns =>
    ⟨hlift _ f1 e0 hns, hlift _ f2 e1 hns, hlift _ f3 e2 hns, hlift _ f0 e3 hns⟩⟩

end BareDefinition.S6Parent.Barrier
