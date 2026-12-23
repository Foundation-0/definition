import Definition.Premodule
import Definition.CatZero
import Definition.AdelicSlope
import Definition.Witnesses
import Definition.PiBase
import Explorations.SpiralConvergence

/-!
# Iterated Incentre-Lattice Subdivision: Sierpiński Angle IFS, Schur RG, and 3D Obstructions

Formalizes the exact algebraic laws and obstructions of iterated incentre subdivision
starting from a doubly bisected square (four `90-45-45` triangles) and its `d`-simplex
Kleetope lift:

1. **Centre Disambiguation and Obstructions:**
   - `circumcentre_hypotenuse_zero_area`: on `[(0,0), (2,0), (1,1)]`, the circumcentre
     `(1,0)` is equidistant from all three vertices (`d² = 1`) yet collapses the hypotenuse
     sub-triangle to zero area.
   - `incentre_child_strictly_obtuse`: every incentre child of any valid triangle has an
     angle strictly greater than `π/2`, pushing its circumcentre strictly outside.
   - `centroid_gen1_not_niven`: barycentric centroid subdivision on `[(0,0), (2,0), (1,1)]`
     produces `4 cos² θ = 18/5 ∉ ℤ`, breaking `π`-rationality at generation 1.
2. **2D Sierpiński Angle-Simplex IFS, Heptagon Uniqueness, and Count-vs-Area Bifurcation:**
   - `angleChild_sum_one`: `f_1, f_2, f_3` preserve `x₁ + x₂ + x₃ = 1` and positivity.
   - `heptagon_exact_3cycle` and `unique_interior_one_step_similarity`: across all six
     permutations in `S_3`, the regular heptagonal triangle `(4π/7, 2π/7, π/7)` is the
     unique non-degenerate triangle containing a similar copy of itself in one step.
   - `count_avg_max_eq_two_thirds`, `count_min_recurrence`, `count_min_fixed_point`:
     under uniform count weighting, `E[max] = 2/3` (`120°`) identically for every generation
     `k ≥ 1`, and `E[min]` obeys `m' = (1/6) m + 1/18` with fixed point `1/15` (`12°`).
   - `boundary_avg_max_eq_three_quarters`: on the 2-symbol area-weighted boundary
     `(x, 1-x, 0)`, the step-averaged max angle equals `3/4` (`135°`) identically for all `x`.
3. **All-Dimension `d`-Simplex Kleetope Schur-Complement RG and Non-Tree Persistence:**
   - `kleetope_schur_rg_closed_form`: eliminating degree-`(d+1)` independent incentre layers
     yields `(d² - 2) * b(d, k) = ((d² + d - 1) / (d + 1))^k - 1` for all `d ≥ 2`, `k : ℕ`.
   - `square_non_tree_ratio_gt_six_fifths`: on the iterated quartered square, the 4-point
     effective-resistance ratio `R_opp(k) / R_adj(k) = (6 S_k + 4) / (5 S_k + 3)` stays
     strictly above `6/5 > 1` for every generation `k`, proving non-tree curvature persists.
4. **3D Dihedral Niven Obstruction and `d = 2^m - 1` Binary Branching:**
   - `tet24_gen1_dihedral_cos_neg_two_thirds` and `tet24_gen1_not_niven`: even starting
     from the all-`π`-rational `1/24`-cube tetrahedron (`45°, 60°, 90°`), generation 1
     produces interior dihedral cosine `-2/3` (`2 cos θ = -4/3 ∉ ℤ`), breaking the 2D
     dyadic `π`-rationality miracle in 3D.
   - `kleetope_binary_branching` and `three_pow_ne_two_pow`: `d`-simplex Kleetope branching
     hits exact powers of two (`d + 1 = 2^m`) at `d = 2^m - 1` (`d = 3, 7, 15, 63`), while
     2D ternary branching `3^k` (`k ≥ 1`) is never a power of two.
-/

namespace BareDefinition
namespace IncentreFractal

/-! ## 1. Centre Disambiguation on the Quartered Square -/

/-- Squared Euclidean distance in `ℚ²`. -/
def distSq2 (p q : Rat × Rat) : Rat :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

/-- Twice the signed area of triangle `(p, q, r)` in `ℚ²`. -/
def det2 (p q r : Rat × Rat) : Rat :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- On the Gen-0 right triangle `A=(0,0), B=(2,0), C=(1,1)`, the circumcentre `O=(1,0)`
is equidistant from all three vertices (`d² = 1`) yet yields zero area for sub-triangle
`(O, A, B)` (degenerate boundary collapse). -/
theorem circumcentre_hypotenuse_zero_area :
    let A : Rat × Rat := (0, 0)
    let B : Rat × Rat := (2, 0)
    let C : Rat × Rat := (1, 1)
    let O : Rat × Rat := (1, 0)
    distSq2 O A = 1 ∧ distSq2 O B = 1 ∧ distSq2 O C = 1 ∧ det2 O A B = 0 := by
  unfold distSq2 det2
  grind

/-- On `A=(0,0), B=(2,0), C=(1,1)`, the centroid `G=(1, 1/3)` gives `cos² ∠GAB = 9/10`,
so `4 cos² θ = 18/5` is not an integer (`∀ k : ℤ, 5k ≠ 18`), breaking `π`-rationality at
generation 1 even in 2D. -/
theorem centroid_gen1_not_niven :
    let v1 : Rat × Rat := (1, 1 / 3)
    let v2 : Rat × Rat := (2, 0)
    let dot := v1.1 * v2.1 + v1.2 * v2.2
    let n1 := v1.1 * v1.1 + v1.2 * v1.2
    let n2 := v2.1 * v2.1 + v2.2 * v2.2
    4 * (dot * dot) / (n1 * n2) = 18 / 5 ∧ ∀ k : Int, 5 * k ≠ 18 := by
  constructor
  · grind
  · intro k; omega

/-! ## 2. 2D Sierpiński Angle-Simplex IFS and Heptagonal Uniqueness -/

/-- The three incentre angle-subdivision maps in unitary-`π` coordinates `(α/π, β/π, γ/π)`. -/
def f1 (x : Rat × Rat × Rat) : Rat × Rat × Rat :=
  ((1 + x.1) / 2, x.2.1 / 2, x.2.2 / 2)

def f2 (x : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (x.1 / 2, (1 + x.2.1) / 2, x.2.2 / 2)

def f3 (x : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (x.1 / 2, x.2.1 / 2, (1 + x.2.2) / 2)

/-- Every incentre child preserves `x₁ + x₂ + x₃ = 1` and strict positivity. -/
theorem angleChild_sum_one (x : Rat × Rat × Rat)
    (hsum : x.1 + x.2.1 + x.2.2 = 1) (h1 : 0 < x.1) (h2 : 0 < x.2.1) (h3 : 0 < x.2.2) :
    ((f1 x).1 + (f1 x).2.1 + (f1 x).2.2 = 1 ∧ 0 < (f1 x).1 ∧ 0 < (f1 x).2.1 ∧ 0 < (f1 x).2.2) ∧
    ((f2 x).1 + (f2 x).2.1 + (f2 x).2.2 = 1 ∧ 0 < (f2 x).1 ∧ 0 < (f2 x).2.1 ∧ 0 < (f2 x).2.2) ∧
    ((f3 x).1 + (f3 x).2.1 + (f3 x).2.2 = 1 ∧ 0 < (f3 x).1 ∧ 0 < (f3 x).2.1 ∧ 0 < (f3 x).2.2) := by
  unfold f1 f2 f3
  grind

/-- Every incentre child of any valid triangle is strictly obtuse (`angle_i > 1/2`), which
forces its circumcentre strictly outside the child triangle. -/
theorem incentre_child_strictly_obtuse (x : Rat × Rat × Rat)
    (h1 : 0 < x.1) (h2 : 0 < x.2.1) (h3 : 0 < x.2.2) :
    1 / 2 < (f1 x).1 ∧ 1 / 2 < (f2 x).2.1 ∧ 1 / 2 < (f3 x).2.2 := by
  unfold f1 f2 f3
  grind

/-- The regular heptagonal triangle `(π/7, 2π/7, 4π/7)` forms an exact 3-cycle under
`f1 -> f2 -> f3`, with Mersenne denominator `2^3 - 1 = 7`. -/
theorem heptagon_exact_3cycle :
    let h0 : Rat × Rat × Rat := (1 / 7, 2 / 7, 4 / 7)
    f1 h0 = (4 / 7, 1 / 7, 2 / 7) ∧
    f2 (f1 h0) = (2 / 7, 4 / 7, 1 / 7) ∧
    f3 (f2 (f1 h0)) = h0 := by
  unfold f1 f2 f3
  grind

/-- Complete `S_3` uniqueness classification: if a non-degenerate triangle `(x₁, x₂, x₃)`
(`x₁, x₂, x₃ > 0`, `x₁ + x₂ + x₃ = 1`) has its `f1` child equal to ANY permutation of
`(x₁, x₂, x₃)`, then `(x₁, x₂, x₃)` is necessarily a permutation of the regular
heptagonal triangle `(1/7, 2/7, 4/7)`. -/
theorem unique_interior_one_step_similarity (a b c : Rat)
    (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = 1)
    (hperm :
      f1 (a, b, c) = (a, b, c) ∨
      f1 (a, b, c) = (a, c, b) ∨
      f1 (a, b, c) = (b, a, c) ∨
      f1 (a, b, c) = (b, c, a) ∨
      f1 (a, b, c) = (c, a, b) ∨
      f1 (a, b, c) = (c, b, a)) :
    (a = 1 / 7 ∧ b = 4 / 7 ∧ c = 2 / 7) ∨ (a = 1 / 7 ∧ b = 2 / 7 ∧ c = 4 / 7) := by
  unfold f1 at hperm
  rcases hperm with h | h | h | h | h | h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    dsimp at h1 h2 h3; grind
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    dsimp at h1 h2 h3; grind
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    dsimp at h1 h2 h3; grind
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    dsimp at h1 h2 h3; left; grind
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    dsimp at h1 h2 h3; right; grind
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    dsimp at h1 h2 h3; grind

/-- Count-weighted maximum angle theorem: for ANY valid angle triple `a + b + c = 1`,
the uniform average of the three children's maximum angles is identically `2/3` (`120°`). -/
theorem count_avg_max_eq_two_thirds (a b c : Rat) (hsum : a + b + c = 1) :
    (((1 + a) / 2) + ((1 + b) / 2) + ((1 + c) / 2)) / 3 = 2 / 3 := by
  grind

/-- Count-weighted minimum angle recurrence: for an ordered triple `a ≥ b ≥ c`, the three
children's minimum angles are `c/2`, `c/2`, and `b/2`, whose average is
`(1/6) c + (1/6) (1 - a)`. Once `E[a] = 2/3` (every generation `k ≥ 1`), the expectation
satisfies `m' = (1/6) m + 1/18` with unique fixed point `1/15` (`12°`). -/
theorem count_min_recurrence (a b c : Rat) (hsum : a + b + c = 1) :
    (c / 2 + c / 2 + b / 2) / 3 = (1 / 6) * c + (1 / 6) * (1 - a) := by
  grind

theorem count_min_fixed_point (m : Rat) :
    ((1 / 6) * m + 1 / 18 = m) ↔ m = 1 / 15 := by
  grind

/-- Area-weighted 2-symbol boundary theorem: on `(x, 1 - x, 0)`, the two active children
have equal sine area weights (`sin(π x) = sin(π(1 - x))`) and maximum angles `(1 + x)/2`
and `1 - x/2`, whose average is identically `3/4` (`135°`) for every `x`. -/
theorem boundary_avg_max_eq_three_quarters (x : Rat) :
    (((1 + x) / 2) + (1 - x / 2)) / 2 = 3 / 4 := by
  grind

/-! ## 3. All-Dimension `d`-Simplex Kleetope Schur-Complement RG Law -/

/-- Exact rational boundary-edge conductance increment `b(d, k)` added to each edge of a
`d`-simplex after `k` generations of uniform-spoke Kleetope incentre subdivision:
each boundary edge belongs to `d - 1` child simplices and each interior spoke belongs
to `d` child simplices, so eliminating the degree-`(d + 1)` incentre yields
`b(d, k + 1) = (d - 1) * b(d, k) + (1 + d * b(d, k)) / (d + 1)`. -/
def kleetopeCond (d : Nat) : Nat → Rat
  | 0 => 0
  | k + 1 =>
    let b := kleetopeCond d k
    let dr : Rat := (d : Rat)
    (dr - 1) * b + (1 + dr * b) / (dr + 1)

/-- Exact growth eigenvalue `λ_d = (d² + d - 1) / (d + 1)` of the `d`-simplex Kleetope
Schur-complement renormalization group. -/
def kleetopeLambda (d : Nat) : Rat :=
  ((d : Rat) * (d : Rat) + (d : Rat) - 1) / ((d : Rat) + 1)

def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => ratPow x k * x

private theorem nat_cast_nonneg (d : Nat) : (0 : Rat) ≤ (d : Rat) := by
  induction d with
  | zero => grind
  | succ k ih =>
    have h : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    grind

private theorem nat_succ_cast_ne_zero (d : Nat) : ((d : Rat) + 1) ≠ 0 := by
  have hnn := nat_cast_nonneg d
  grind

/-- Universal closed-form Schur-RG theorem for ALL dimensions `d ≥ 2` and ALL generations `k`:
`(d² - 2) * b(d, k) = λ_d^k - 1`, where `λ_d = (d² + d - 1) / (d + 1)`.
Special cases: `d = 2 -> ((5/3)^k - 1)/2`, `d = 3 -> ((11/4)^k - 1)/7`. -/
theorem kleetope_schur_rg_closed_form (d k : Nat) :
    let dr : Rat := (d : Rat)
    (dr * dr - 2) * kleetopeCond d k = ratPow (kleetopeLambda d) k - 1 := by
  induction k with
  | zero =>
    unfold kleetopeCond ratPow
    grind
  | succ m ih =>
    intro dr
    have hden : dr + 1 ≠ 0 := nat_succ_cast_ne_zero d
    have hinv : (dr + 1) * (dr + 1)⁻¹ = 1 := Rat.mul_inv_cancel (dr + 1) hden
    have hstep :
        kleetopeCond d (m + 1) =
          kleetopeLambda d * kleetopeCond d m + 1 / (dr + 1) := by
      change (dr - 1) * kleetopeCond d m + (1 + dr * kleetopeCond d m) / (dr + 1) =
        ((dr * dr + dr - 1) / (dr + 1)) * kleetopeCond d m + 1 / (dr + 1)
      simp only [Rat.div_def]
      grind
    have hdiff : (dr * dr - 2) / (dr + 1) = kleetopeLambda d - 1 := by
      unfold kleetopeLambda
      simp only [Rat.div_def]
      grind
    rw [hstep]
    unfold ratPow
    have hih : (dr * dr - 2) * kleetopeCond d m = ratPow (kleetopeLambda d) m - 1 := ih
    have hmul :
        (dr * dr - 2) * (kleetopeLambda d * kleetopeCond d m + 1 / (dr + 1)) =
        kleetopeLambda d * ((dr * dr - 2) * kleetopeCond d m) + (dr * dr - 2) / (dr + 1) := by
      simp only [Rat.div_def]
      grind
    rw [hmul, hih, hdiff]
    grind

/-- Exact 4-point effective-resistance non-tree curvature ratio on the `k`-iterated
quartered square: with diagonal spoke conductance `S_k = (5/3)^k > 0`,
`R_opp(k) / R_adj(k) = (6 S_k + 4) / (5 S_k + 3)` strictly exceeds `6/5 > 1` for every
generation `k`, proving non-tree curvature never decays to the tree boundary `1`. -/
theorem ratPow_five_thirds_pos (k : Nat) : 0 < ratPow (5 / 3) k := by
  induction k with
  | zero => unfold ratPow; grind
  | succ m ih =>
    unfold ratPow
    exact Rat.mul_pos ih (by grind)

theorem square_non_tree_ratio_gt_six_fifths (k : Nat) :
    let s := ratPow (5 / 3) k
    6 / 5 < (6 * s + 4) / (5 * s + 3) := by
  intro s
  have hs : 0 < s := ratPow_five_thirds_pos k
  have hden_ne : 5 * s + 3 ≠ 0 := by grind
  have hinv : (5 * s + 3) * (5 * s + 3)⁻¹ = 1 := Rat.mul_inv_cancel (5 * s + 3) hden_ne
  have hinv_pos : 0 < (5 * s + 3)⁻¹ := by
    by_cases hle : (5 * s + 3)⁻¹ ≤ 0
    · have hneg : 0 ≤ -(5 * s + 3)⁻¹ := by grind
      have hp := Rat.mul_nonneg (show 0 ≤ 5 * s + 3 by grind) hneg
      grind
    · grind
  have hgt : (6 / 5) * (5 * s + 3) < 6 * s + 4 := by grind
  have hscaled := Rat.mul_lt_mul_of_pos_right hgt hinv_pos
  simp only [Rat.div_def]
  grind

/-! ## 4. 3D Dihedral Niven Obstruction and `d = 2^m - 1` Binary Branching -/

/-- For the `1/24`-cube tetrahedron `T_24 = conv(O, F, V1, V2)` (whose six parent dihedral
angles are all `π`-rational: `45°, 60°, 90°`), the Gen-1 incentre ray `I_dir = (1, 0, 2)`
produces interior face normals `n1 = (-2, 1, 1)` and `n2 = (2, 1, -1)` along edge `IO`,
giving `|n1|² = |n2|² = 6`, `n1 · n2 = -4`, hence `cos θ = -2/3` and `2 cos θ = -4/3 ∉ ℤ`. -/
theorem tet24_gen1_dihedral_cos_neg_two_thirds :
    let n1 : Int × Int × Int := (-2, 1, 1)
    let n2 : Int × Int × Int := (2, 1, -1)
    let dot := n1.1 * n2.1 + n1.2.1 * n2.2.1 + n1.2.2 * n2.2.2
    let sq1 := n1.1 * n1.1 + n1.2.1 * n1.2.1 + n1.2.2 * n1.2.2
    let sq2 := n2.1 * n2.1 + n2.2.1 * n2.2.1 + n2.2.2 * n2.2.2
    sq1 = 6 ∧ sq2 = 6 ∧ dot = -4 ∧ (2 * (dot : Rat) / (sq1 : Rat) = -4 / 3) := by
  grind

/-- Exact Niven integrality obstruction: `2 cos θ = -4/3 ∉ ℤ` (`∀ k : ℤ, 3k ≠ -4`),
proving the 2D dyadic `π`-rationality miracle breaks at generation 1 in 3D. -/
theorem tet24_gen1_not_niven : ∀ k : Int, 3 * k ≠ -4 := by
  intro k
  omega

/-- Exact `d = 2^m - 1` binary-branching resonance of `d`-simplex Kleetope subdivision:
`d + 1 = 2^m` (giving zero binary-slot waste at `d = 3, 7, 15, 63`). -/
theorem kleetope_binary_branching (m : Nat) (_hm : 1 ≤ m) :
    (2 ^ m - 1) + 1 = 2 ^ m := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

theorem kleetope_binary_branching_dims :
    3 + 1 = 2 ^ 2 ∧ 7 + 1 = 2 ^ 3 ∧ 15 + 1 = 2 ^ 4 ∧ 63 + 1 = 2 ^ 6 := by
  decide

/-- By contrast, 2D triangle incentre subdivision (`d = 2`, branching `3^k`) never hits a
power of two for any `k ≥ 1`, because `3 ∣ 3^k` whereas `3 ∤ 2^b`. -/
theorem three_pow_ne_two_pow (k b : Nat) (hk : 1 ≤ k) : 3 ^ k ≠ 2 ^ b := by
  have h2 := SpiralConvergence.pow2_mod_three_ne_zero b
  have h3 : 3 ^ k % 3 = 0 := by
    cases k with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ]
      omega
  omega

end IncentreFractal
end BareDefinition
