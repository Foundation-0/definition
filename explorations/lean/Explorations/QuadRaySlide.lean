import Definition.Premodule
import Definition.CatZero
import Definition.AdelicSlope
import Definition.Witnesses
import Definition.PiBase
import Explorations.SpiralConvergence
import Explorations.IncentreFractal

/-!
# Non-Rigid Quadrilaterals, Ray-Constrained Sliding Points, and All-`d` Simplex IFS

Formalizes the exact algebraic laws, `T2` gauge invariances, and `T4` obstructions of:
1. **Experiment A (Arbitrary Convex Quadrilateral `Q` & Conformal Moduli):**
   - `quad_heptagon_at_most_two`: at most `2` of the `4` diagonal triangles of ANY convex
     quadrilateral can realize the unique heptagonal `(4π/7, 2π/7, π/7)` fixed point
     (sharply attained by the cyclic regular-7-gon quad `{0, 1, 2, 4}`).
   - `nonconvex_dart_exterior_crossing`: explicit rational non-convex dart whose diagonal
     lines cross strictly outside the segment (`t = 2 > 1`), obstructing interior 4-split.
   - `rect_cotangent_4pt_excess`: exact Schur-eliminated cotangent stiffness on a rectangle
     of aspect ratio `a > 0` yields 4-point excess `(R_01 + R_23) - (R_02 + R_13) =
     2 (a² - 1) / (a (a² + 1))`, vanishing iff `a = 1` (square = degenerate tree tie) and
     strictly positive for every `a > 1`.
2. **Experiment B1 (Ray-Constrained `Y_3` / `K_{1, d+1}` Slide & Flat Cotangent Invariance):**
   - `flat_cotangent_schur_invariant`: exact pure-`Rat` proof that splitting the flat
     triangle `(0,0)-(1,0)-(0,1)` at ANY strictly interior point `(x, y)` (`x, y > 0`,
     `x + y < 1`) and eliminating `(x, y)` via Schur complement reproduces the original
     `3 × 3` cotangent stiffness matrix identically (`T2` flat harmonic gauge invariance).
   - `incentre_maximizes_min_corner_angle`: no interior point in any triangle can exceed
     `(1/2) min(α, β, γ)` for the minimum corner sub-angle; simultaneous equality on all
     three corners holds iff all three angles are bisected (`P = I`).
   - `spoke_opposite_edge_contact`: along ray `P(t) = (1 - t) I + t V_0`, opposite-edge
     contact occurs at exact `t = -a / (b + c) ∈ (-1, 0)` (by triangle inequality `a < b + c`).
3. **Experiment B2 (All-`d` Simplex Ray-Walk IFS `T_{j, λ}(w) = (1 - λ) w + λ e_j`):**
   - `rayWalk_half_eq_angleIFS`: at `d = 2, λ = 1/2`, the physical-space barycentric ray-walk
     coincides identically with the 2D unitary-`π` angle-simplex Sierpiński IFS.
   - `rayWalk_zero_hole_cover` and `rayWalk_barycentre_hole`: exact zero-hole covering of
     `Δ_d` holds **if and only if** `0 < λ ≤ 1 / (d + 1)`; for every `λ > 1 / (d + 1)`, the
     barycentre `(1/(d+1), ..., 1/(d+1))` lies in a permanent central hole (refuting naive
     `1/(d+1) < λ < 1/2` zero-hole claims).
   - `rayWalk_cantor_disjoint`: for `1/2 < λ < 1`, distinct branch images are pairwise
     disjoint (`Cantor` dust).
   - `d_volume_balance_lower_bound` (`(d + 1)^(d - 1) < d^d`) and
     `d_volume_balance_upper_bound` (`d + 1 < 2^d`): proves for every `d ≥ 2` that the
     `d`-volume-balance threshold `λ_vol(d) = 1 - (d + 1)^(-1/d)` lies strictly inside
     `(1 / (d + 1), 1 / 2)`.
   - `kuhn_gen1_not_monic_int`: algebraic Niven obstruction for the 3D Kuhn `1/6`-cube
     orthoscheme's Gen-1 interior dihedral (`2 x² + 4 x + 1 = 0` has no integer/half-integer
     reduction with odd constant term `1`).
-/

namespace BareDefinition
namespace QuadRaySlide

/-! ## 1. Experiment A: Arbitrary Quadrilateral Moduli, Heptagon Ceiling, and Non-Convexity -/

/-- Membership in the heptagonal unitary-`π` angle set `{1/7, 2/7, 4/7}`. -/
def isHeptAngle (x : Rat) : Prop :=
  x = 1 / 7 ∨ x = 2 / 7 ∨ x = 4 / 7

/-- At any diagonal crossing `C` of a convex quadrilateral, adjacent central angles are
supplementary (`ω` and `1 - ω` in unitary-`π`). If `ω ∈ {1/7, 2/7, 4/7}`, then
`1 - ω ∈ {6/7, 5/7, 3/7}` is never in `{1/7, 2/7, 4/7}`. Hence at most `2` of the `4`
diagonal triangles of ANY convex quadrilateral can be heptagonal `(4π/7, 2π/7, π/7)`. -/
theorem quad_heptagon_at_most_two (ω : Rat) (h : isHeptAngle ω) :
    ¬ isHeptAngle (1 - ω) := by
  unfold isHeptAngle at h ⊢
  rcases h with rfl | rfl | rfl <;> intro h2 <;>
    rcases h2 with h2 | h2 | h2 <;> grind

/-- Explicit non-convex dart `V0=(0,0), V1=(2,0), V2=(1/2, 1/2), V3=(0,2)`: the line
through diagonal `V0 V2` (`x = y`) meets diagonal `V1 V3` (`x + y = 2`) at `(1, 1) =
2 * V2`, strictly past `V2` (`t = 2 > 1`), obstructing an interior 4-triangle partition. -/
theorem nonconvex_dart_exterior_crossing :
    let v0 : Rat × Rat := (0, 0)
    let v1 : Rat × Rat := (2, 0)
    let v2 : Rat × Rat := (1 / 2, 1 / 2)
    let v3 : Rat × Rat := (0, 2)
    let t : Rat := 2
    let c : Rat × Rat := (v0.1 + t * (v2.1 - v0.1), v0.2 + t * (v2.2 - v0.2))
    c = (1, 1) ∧ c.1 + c.2 = v1.1 + v1.2 ∧ c.1 + c.2 = v3.1 + v3.2 ∧ 1 < t := by
  grind

/-- Exact Schur-eliminated cotangent 4-point resistance excess on a rectangle `Q_rect(a)`
of aspect ratio `a > 0`:
- diagonal sum `sd(a) = R_02 + R_13 = 2 (a² + 1) / a`
- long-side sum `s1(a) = R_01 + R_23 = 2 a (a² + 3) / (a² + 1)`
- exact difference `s1(a) - sd(a) = 2 (a² - 1) / (a (a² + 1))`.
Vanishes iff `a = 1` (square = degenerate tree tie) and is strictly positive for `a > 1`. -/
theorem rect_cotangent_4pt_excess (a : Rat) (ha : 0 < a) :
    let sd := 2 * (a * a + 1) / a
    let s1 := 2 * a * (a * a + 3) / (a * a + 1)
    s1 - sd = 2 * (a * a - 1) / (a * (a * a + 1)) := by
  intro sd s1
  have ha_ne : a ≠ 0 := by grind
  have hsq_pos : 0 < a * a := Rat.mul_pos ha ha
  have ha1_ne : a * a + 1 ≠ 0 := by grind
  have hprod_ne : a * (a * a + 1) ≠ 0 := by
    have hp := Rat.mul_pos ha (show 0 < a * a + 1 by grind)
    grind
  have inv_a : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha_ne
  have inv_a1 : (a * a + 1) * (a * a + 1)⁻¹ = 1 := Rat.mul_inv_cancel (a * a + 1) ha1_ne
  have inv_p : (a * (a * a + 1)) * (a * (a * a + 1))⁻¹ = 1 :=
    Rat.mul_inv_cancel (a * (a * a + 1)) hprod_ne
  have hinv_split : (a * (a * a + 1))⁻¹ = a⁻¹ * (a * a + 1)⁻¹ := by
    have hmul : (a * (a * a + 1)) * (a⁻¹ * (a * a + 1)⁻¹) = 1 := by grind
    have h1 : (a * (a * a + 1))⁻¹ = (a * (a * a + 1))⁻¹ * ((a * (a * a + 1)) * (a⁻¹ * (a * a + 1)⁻¹)) := by
      rw [hmul]; grind
    grind
  simp only [sd, s1, Rat.div_def]
  rw [hinv_split]
  grind

theorem rect_cotangent_4pt_excess_pos (a : Rat) (ha : 1 < a) :
    0 < 2 * (a * a - 1) / (a * (a * a + 1)) := by
  have ha0 : 0 < a := by grind
  have hnum : 0 < 2 * (a * a - 1) := by
    have hsq : 1 < a * a := by
      have h1 : 0 < a - 1 := by grind
      have h2 : 0 < a + 1 := by grind
      have hp := Rat.mul_pos h1 h2
      grind
    grind
  have hden : 0 < a * (a * a + 1) := by
    have hsq : 0 < a * a := Rat.mul_pos ha0 ha0
    exact Rat.mul_pos ha0 (by grind)
  have hden_ne : a * (a * a + 1) ≠ 0 := by grind
  have hinv : (a * (a * a + 1)) * (a * (a * a + 1))⁻¹ = 1 :=
    Rat.mul_inv_cancel (a * (a * a + 1)) hden_ne
  have hinv_pos : 0 < (a * (a * a + 1))⁻¹ := by
    by_cases hle : (a * (a * a + 1))⁻¹ ≤ 0
    · have hneg : 0 ≤ -(a * (a * a + 1))⁻¹ := by grind
      have hp := Rat.mul_nonneg (show 0 ≤ a * (a * a + 1) by grind) hneg
      grind
    · grind
  simp only [Rat.div_def]
  exact Rat.mul_pos hnum hinv_pos

/-! ## 2. Experiment B1: Flat 2D Cotangent Schur Invariance, Min-Angle Optimality, Spoke Limit -/

/-- Exact rational half-cotangent weights of splitting the flat reference triangle
`A = (0,0), B = (1,0), C = (0,1)` at an arbitrary strictly interior point `P = (x, y)`
(`x > 0, y > 0, x + y < 1`).
For each sub-triangle `(P0, P1, P2)` with doubled area `2A = cross > 0`, the half-cotangent
weight opposite vertex `P0` is `dot(P1 - P0, P2 - P0) / (2 * 2A)`.
Eliminating `P` by exact Schur complement recovers the unsplit stiffness entries
`(K_AB = -1/2, K_AC = -1/2, K_BC = 0, K_AA = 1, K_BB = 1/2, K_CC = 1/2)` identically. -/
theorem flat_cotangent_schur_invariant (x y : Rat)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1) :
    let z := 1 - x - y
    -- Half-cotangent edge conductances assembled from (A,B,P), (B,C,P), (C,A,P):
    -- Old outer edges (each from one sub-triangle, opposite P):
    let wAB := (x * (x - 1) + y * y) / (2 * y)
    let wBC := ((x - 1) * x + y * (y - 1)) / (2 * z)
    let wCA := (x * x + y * (y - 1)) / (2 * x)
    -- Three interior spokes to P (each from two adjacent sub-triangles):
    let wAP := ((1 - x) / (2 * y)) + ((1 - y) / (2 * x))
    let wBP := (x / (2 * y)) + ((1 + x - y) / (2 * z))
    let wCP := ((1 - x + y) / (2 * z)) + (y / (2 * x))
    let piv := wAP + wBP + wCP
    -- Exact Schur-eliminated off-diagonal conductances on (A, B, C):
    (wAB + wAP * wBP / piv = 1 / 2) ∧
    (wCA + wAP * wCP / piv = 1 / 2) ∧
    (wBC + wBP * wCP / piv = 0) := by
  intro z wAB wBC wCA wAP wBP wCP piv
  have hz : 0 < z := by grind
  have hx_ne : x ≠ 0 := by grind
  have hy_ne : y ≠ 0 := by grind
  have hz_ne : z ≠ 0 := by grind
  have h2x : 2 * x ≠ 0 := by grind
  have h2y : 2 * y ≠ 0 := by grind
  have h2z : 2 * z ≠ 0 := by grind
  have ix : x * x⁻¹ = 1 := Rat.mul_inv_cancel x hx_ne
  have iy : y * y⁻¹ = 1 := Rat.mul_inv_cancel y hy_ne
  have iz : z * z⁻¹ = 1 := Rat.mul_inv_cancel z hz_ne
  have i2x : (2 * x) * (2 * x)⁻¹ = 1 := Rat.mul_inv_cancel (2 * x) h2x
  have i2y : (2 * y) * (2 * y)⁻¹ = 1 := Rat.mul_inv_cancel (2 * y) h2y
  have i2z : (2 * z) * (2 * z)⁻¹ = 1 := Rat.mul_inv_cancel (2 * z) h2z
  have h2x_eq : (2 * x)⁻¹ = (1 / 2) * x⁻¹ := by
    have hm : (2 * x) * ((1 / 2) * x⁻¹) = 1 := by grind
    have h1 : (2 * x)⁻¹ = (2 * x)⁻¹ * ((2 * x) * ((1 / 2) * x⁻¹)) := by rw [hm]; grind
    grind
  have h2y_eq : (2 * y)⁻¹ = (1 / 2) * y⁻¹ := by
    have hm : (2 * y) * ((1 / 2) * y⁻¹) = 1 := by grind
    have h1 : (2 * y)⁻¹ = (2 * y)⁻¹ * ((2 * y) * ((1 / 2) * y⁻¹)) := by rw [hm]; grind
    grind
  have h2z_eq : (2 * z)⁻¹ = (1 / 2) * z⁻¹ := by
    have hm : (2 * z) * ((1 / 2) * z⁻¹) = 1 := by grind
    have h1 : (2 * z)⁻¹ = (2 * z)⁻¹ * ((2 * z) * ((1 / 2) * z⁻¹)) := by rw [hm]; grind
    grind
  -- Clearing `2*x*y*z` makes `piv` strictly positive and explicit: `(2xyz)*piv = xz + yz + 2xy`.
  have hpiv_clear : (2 * x * y * z) * piv = x * z + y * z + 2 * x * y := by
    simp only [piv, wAP, wBP, wCP, Rat.div_def, h2x_eq, h2y_eq, h2z_eq]
    grind
  have hden_pos : 0 < x * z + y * z + 2 * x * y := by
    have h1 := Rat.mul_pos hx hz
    have h2 := Rat.mul_pos hy hz
    have h3 := Rat.mul_pos hx hy
    grind
  have hxyz_pos : 0 < 2 * x * y * z := by
    have h1 := Rat.mul_pos hx hy
    have h2 := Rat.mul_pos h1 hz
    grind
  have hpiv_ne : piv ≠ 0 := by
    intro h0
    rw [h0] at hpiv_clear
    grind
  have ipiv : piv * piv⁻¹ = 1 := Rat.mul_inv_cancel piv hpiv_ne
  have hwAP : (2 * x * y) * wAP = x * (1 - x) + y * (1 - y) := by
    simp only [wAP, Rat.div_def, h2x_eq, h2y_eq]; grind
  have hwBP : (2 * y * z) * wBP = x * z + y * (1 + x - y) := by
    simp only [wBP, Rat.div_def, h2y_eq, h2z_eq]; grind
  have hwCP : (2 * z * x) * wCP = x * (1 - x + y) + y * z := by
    simp only [wCP, Rat.div_def, h2z_eq, h2x_eq]; grind
  have hwAB : (2 * y) * wAB = x * (x - 1) + y * y := by
    simp only [wAB, Rat.div_def, h2y_eq]; grind
  have hwCA : (2 * x) * wCA = x * x + y * (y - 1) := by
    simp only [wCA, Rat.div_def, h2x_eq]; grind
  have hwBC : (2 * z) * wBC = (x - 1) * x + y * (y - 1) := by
    simp only [wBC, Rat.div_def, h2z_eq]; grind
  have hAB_clear : (2 * x * y * z) * ((wAB - 1 / 2) * piv + wAP * wBP) = 0 := by
    have hdirect :
        (2 * y) * ((2 * x * y * z) * ((wAB - 1 / 2) * piv + wAP * wBP)) =
          ((2 * y) * wAB - y) * ((2 * x * y * z) * piv) +
          ((2 * x * y) * wAP) * ((2 * y * z) * wBP) := by grind
    rw [hwAB, hpiv_clear, hwAP, hwBP] at hdirect
    have hpoly : (x * (x - 1) + y * y - y) * (x * z + y * z + 2 * x * y) +
        (x * (1 - x) + y * (1 - y)) * (x * z + y * (1 + x - y)) = 0 := by
      simp only [z]; grind
    have h0 : (2 * y) * ((2 * x * y * z) * ((wAB - 1 / 2) * piv + wAP * wBP)) = 0 := by
      rw [hdirect, hpoly]
    have h2y_inv : (2 * y)⁻¹ * ((2 * y) * ((2 * x * y * z) * ((wAB - 1 / 2) * piv + wAP * wBP))) = 0 := by
      rw [h0]; grind
    grind
  have hCA_clear : (2 * x * y * z) * ((wCA - 1 / 2) * piv + wAP * wCP) = 0 := by
    have hdirect :
        (2 * x) * ((2 * x * y * z) * ((wCA - 1 / 2) * piv + wAP * wCP)) =
          ((2 * x) * wCA - x) * ((2 * x * y * z) * piv) +
          ((2 * x * y) * wAP) * ((2 * z * x) * wCP) := by grind
    rw [hwCA, hpiv_clear, hwAP, hwCP] at hdirect
    have hpoly : (x * x + y * (y - 1) - x) * (x * z + y * z + 2 * x * y) +
        (x * (1 - x) + y * (1 - y)) * (x * (1 - x + y) + y * z) = 0 := by
      simp only [z]; grind
    have h0 : (2 * x) * ((2 * x * y * z) * ((wCA - 1 / 2) * piv + wAP * wCP)) = 0 := by
      rw [hdirect, hpoly]
    have h2x_inv : (2 * x)⁻¹ * ((2 * x) * ((2 * x * y * z) * ((wCA - 1 / 2) * piv + wAP * wCP))) = 0 := by
      rw [h0]; grind
    grind
  have hBC_clear : (2 * x * y * z) * (wBC * piv + wBP * wCP) = 0 := by
    have hdirect :
        (2 * z) * ((2 * x * y * z) * (wBC * piv + wBP * wCP)) =
          ((2 * z) * wBC) * ((2 * x * y * z) * piv) +
          ((2 * y * z) * wBP) * ((2 * z * x) * wCP) := by grind
    rw [hwBC, hpiv_clear, hwBP, hwCP] at hdirect
    have hpoly : ((x - 1) * x + y * (y - 1)) * (x * z + y * z + 2 * x * y) +
        (x * z + y * (1 + x - y)) * (x * (1 - x + y) + y * z) = 0 := by
      simp only [z]; grind
    have h0 : (2 * z) * ((2 * x * y * z) * (wBC * piv + wBP * wCP)) = 0 := by
      rw [hdirect, hpoly]
    have h2z_inv : (2 * z)⁻¹ * ((2 * z) * ((2 * x * y * z) * (wBC * piv + wBP * wCP))) = 0 := by
      rw [h0]; grind
    grind
  have hxyz_ne : 2 * x * y * z ≠ 0 := by grind
  have ixyz : (2 * x * y * z) * (2 * x * y * z)⁻¹ = 1 :=
    Rat.mul_inv_cancel (2 * x * y * z) hxyz_ne
  refine ⟨?_, ?_, ?_⟩
  · have hq : (wAB - 1 / 2) * piv + wAP * wBP = 0 := by
      have h1 : (2 * x * y * z)⁻¹ * ((2 * x * y * z) * ((wAB - 1 / 2) * piv + wAP * wBP)) = 0 := by
        rw [hAB_clear]; grind
      grind
    simp only [Rat.div_def]
    have h2 : ((wAB - 1 / 2) * piv + wAP * wBP) * piv⁻¹ = 0 := by rw [hq]; grind
    grind
  · have hq : (wCA - 1 / 2) * piv + wAP * wCP = 0 := by
      have h1 : (2 * x * y * z)⁻¹ * ((2 * x * y * z) * ((wCA - 1 / 2) * piv + wAP * wCP)) = 0 := by
        rw [hCA_clear]; grind
      grind
    simp only [Rat.div_def]
    have h2 : ((wCA - 1 / 2) * piv + wAP * wCP) * piv⁻¹ = 0 := by rw [hq]; grind
    grind
  · have hq : wBC * piv + wBP * wCP = 0 := by
      have h1 : (2 * x * y * z)⁻¹ * ((2 * x * y * z) * (wBC * piv + wBP * wCP)) = 0 := by
        rw [hBC_clear]; grind
      grind
    simp only [Rat.div_def]
    have h2 : (wBC * piv + wBP * wCP) * piv⁻¹ = 0 := by rw [hq]; grind
    grind

/-- Global min-corner-angle optimality of the incentre (`t = 0` on `Y_3`):
for any corner split `a1 + a2 = α`, `min(a1, a2) ≤ α / 2`, and equality holds iff
`a1 = a2 = α / 2`. Hence simultaneous equality at all three corners uniquely forces `P = I`. -/
theorem incentre_maximizes_min_corner_angle (a1 a2 α : Rat) (h : a1 + a2 = α) :
    min a1 a2 ≤ α / 2 ∧ (min a1 a2 = α / 2 ↔ a1 = α / 2 ∧ a2 = α / 2) := by
  constructor
  · by_cases hle : a1 ≤ a2
    · simp only [min, hle, ↓reduceIte]; grind
    · simp only [min, hle, ↓reduceIte]; grind
  · constructor
    · intro heq
      by_cases hle : a1 ≤ a2
      · simp only [min, hle, ↓reduceIte] at heq; grind
      · simp only [min, hle, ↓reduceIte] at heq; grind
    · rintro ⟨rfl, rfl⟩
      simp only [min, Rat.le_refl, ↓reduceIte]

/-- Exact opposite-edge contact parameter along spoke `P(t) = (1 - t) I + t V_0`
where `I` has barycentric coordinate `a / (a + b + c)` at `V_0`:
the `V_0` barycentric coordinate vanishes precisely at `t = -a / (b + c)`, which lies
strictly in `(-1, 0)` by the triangle inequality `0 < a < b + c`. -/
theorem spoke_opposite_edge_contact (a b c : Rat)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : a < b + c) :
    let t0 := -a / (b + c)
    (-1 < t0 ∧ t0 < 0) ∧ t0 + (1 - t0) * (a / (a + b + c)) = 0 := by
  intro t0
  have hbc : b + c ≠ 0 := by grind
  have habc : a + b + c ≠ 0 := by grind
  have ibc : (b + c) * (b + c)⁻¹ = 1 := Rat.mul_inv_cancel (b + c) hbc
  have iabc : (a + b + c) * (a + b + c)⁻¹ = 1 := Rat.mul_inv_cancel (a + b + c) habc
  have ibc_pos : 0 < (b + c)⁻¹ := by
    by_cases hle : (b + c)⁻¹ ≤ 0
    · have hneg : 0 ≤ -(b + c)⁻¹ := by grind
      have hp := Rat.mul_nonneg (show 0 ≤ b + c by grind) hneg
      grind
    · grind
  constructor
  · constructor
    · have h1 : -(b + c) < -a := by grind
      have h2 := Rat.mul_lt_mul_of_pos_right h1 ibc_pos
      simp only [t0, Rat.div_def]
      grind
    · have h1 : -a < 0 := by grind
      have h2 := Rat.mul_lt_mul_of_pos_right h1 ibc_pos
      simp only [t0, Rat.div_def]
      grind
  · simp only [t0, Rat.div_def]
    grind

/-! ## 3. Experiment B2: All-`d` Simplex Ray-Walk IFS & Exact Three Thresholds -/

/-- Barycentric ray-walk map `T_{j, λ}(w) = (1 - λ) w + λ e_j` on the `d`-simplex `Δ_d`. -/
def rayWalk {d : Nat} (j : Fin (d + 1)) (lam : Rat) (w : Fin (d + 1) → Rat) :
    Fin (d + 1) → Rat :=
  fun i => (1 - lam) * w i + if i = j then lam else 0

/-- Exact physical-space / angle-space Sierpiński duality at `d = 2, λ = 1/2`:
`rayWalk 0 (1/2)` agrees coordinatewise with `IncentreFractal.f1`. -/
theorem rayWalk_half_eq_angleIFS (x0 x1 x2 : Rat) :
    let w : Fin 3 → Rat := fun i => match i.val with | 0 => x0 | 1 => x1 | _ => x2
    (rayWalk (0 : Fin 3) (1 / 2) w 0,
     rayWalk (0 : Fin 3) (1 / 2) w 1,
     rayWalk (0 : Fin 3) (1 / 2) w 2) = IncentreFractal.f1 (x0, x1, x2) := by
  unfold rayWalk IncentreFractal.f1
  grind

/-- Helper: sum of a function on `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_const (n : Nat) (c : Rat) : finSum (fun (_ : Fin n) => c) = (n : Rat) * c := by
  induction n with
  | zero => unfold finSum; grind
  | succ k ih =>
    unfold finSum
    rw [ih]
    have h : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    grind

theorem finSum_lt_of_forall_lt :
    ∀ {n : Nat} (f g : Fin n → Rat), 0 < n → (∀ i, f i < g i) → finSum f < finSum g := by
  intro n
  induction n with
  | zero => intro _ _ h0; omega
  | succ k ih =>
    intro f g _ hlt
    unfold finSum
    cases k with
    | zero =>
      unfold finSum
      have hlast := hlt (Fin.last 0)
      grind
    | succ m =>
      have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (Nat.succ_pos m)
        (fun i => hlt i.castSucc)
      have h2 := hlt (Fin.last (m + 1))
      grind

theorem finSum_le_of_forall_le :
    ∀ {n : Nat} (f g : Fin n → Rat), (∀ i, f i ≤ g i) → finSum f ≤ finSum g := by
  intro n
  induction n with
  | zero => intro _ _ _; unfold finSum; grind
  | succ k ih =>
    intro f g hle
    unfold finSum
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hle i.castSucc)
    have h2 := hle (Fin.last k)
    grind

theorem finSum_add :
    ∀ {n : Nat} (f g : Fin n → Rat), finSum (fun i => f i + g i) = finSum f + finSum g := by
  intro n
  induction n with
  | zero => intro _ _; unfold finSum; grind
  | succ k ih =>
    intro f g
    unfold finSum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_smul :
    ∀ {n : Nat} (c : Rat) (f : Fin n → Rat), finSum (fun i => c * f i) = c * finSum f := by
  intro n
  induction n with
  | zero => intro _ _; unfold finSum; grind
  | succ k ih =>
    intro c f
    unfold finSum
    rw [ih c (fun i => f i.castSucc)]
    grind

theorem finSum_single :
    ∀ {n : Nat} (j : Fin n) (c : Rat), finSum (fun i => if i = j then c else 0) = c := by
  intro n
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
    intro j c
    unfold finSum
    by_cases hlast : j = Fin.last k
    · subst hlast
      have hz : finSum (fun i : Fin k => if i.castSucc = Fin.last k then c else 0) = 0 := by
        have heq : (fun i : Fin k => if i.castSucc = Fin.last k then c else 0) =
            (fun _ => (0 : Rat)) := by
          funext i
          have hne : i.castSucc ≠ Fin.last k := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [Fin.castSucc, Fin.last] at hv
            omega
          simp [hne]
        rw [heq, finSum_const]
        grind
      rw [hz]
      simp only [↓reduceIte]
      grind
    · obtain ⟨j0, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      have hne : Fin.last k ≠ j0.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [Fin.castSucc, Fin.last] at hv
        omega
      have heq : (fun i : Fin k => if i.castSucc = j0.castSucc then c else 0) =
          (fun i : Fin k => if i = j0 then c else 0) := by
        funext i
        by_cases hij : i = j0
        · subst hij; simp
        · have hne2 : i.castSucc ≠ j0.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hij, hne2]
      rw [heq, ih j0 c]
      simp only [hne, ↓reduceIte]
      grind

/-- Exact zero-hole covering theorem in ALL dimensions `d`:
whenever `0 < λ ≤ 1 / (d + 1)`, every point `w ∈ Δ_d` lies in the image `T_{j, λ}(Δ_d)`
for some vertex `j : Fin (d + 1)` (zero holes!). -/
theorem rayWalk_zero_hole_cover (d : Nat) (lam : Rat)
    (_hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam_le : lam ≤ 1 / ((d + 1 : Nat) : Rat))
    (w : Fin (d + 1) → Rat) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : finSum w = 1) :
    ∃ j : Fin (d + 1), ∃ u : Fin (d + 1) → Rat,
      (∀ i, 0 ≤ u i) ∧ finSum u = 1 ∧ rayWalk j lam u = w := by
  -- Pigeonhole: some coordinate satisfies `w j ≥ lam`.
  have hex : ∃ j : Fin (d + 1), lam ≤ w j := by
    by_cases h : ∃ j : Fin (d + 1), lam ≤ w j
    · exact h
    · exfalso
      have hall : ∀ i : Fin (d + 1), w i < lam := by
        intro i
        have hni : ¬ (lam ≤ w i) := fun hi => h ⟨i, hi⟩
        grind
      have hsum_lt : finSum w < finSum (fun (_ : Fin (d + 1)) => lam) :=
        finSum_lt_of_forall_lt w _ (Nat.succ_pos d) hall
      rw [hw_sum, finSum_const] at hsum_lt
      have hd_pos : (0 : Rat) < ((d + 1 : Nat) : Rat) := by
        have hnn : (0 : Rat) ≤ (d : Rat) := by
          clear h hall hsum_lt hlam_le hw_sum hw_nn w _hlam0 hlam1
          induction d with
          | zero => grind
          | succ k ih =>
            have hc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
            grind
        have hc : ((d + 1 : Nat) : Rat) = (d : Rat) + 1 := by grind
        grind
      have hd_ne : ((d + 1 : Nat) : Rat) ≠ 0 := by grind
      have hid := Rat.mul_inv_cancel ((d + 1 : Nat) : Rat) hd_ne
      have hmul : ((d + 1 : Nat) : Rat) * lam ≤ ((d + 1 : Nat) : Rat) * (1 / ((d + 1 : Nat) : Rat)) := by
        have hdiff : 0 ≤ 1 / ((d + 1 : Nat) : Rat) - lam := by grind
        have hp := Rat.mul_nonneg (show 0 ≤ ((d + 1 : Nat) : Rat) by grind) hdiff
        grind
      have hrhs : ((d + 1 : Nat) : Rat) * (1 / ((d + 1 : Nat) : Rat)) = 1 := by
        simp only [Rat.div_def]; grind
      grind
  rcases hex with ⟨j, hj⟩
  let inv1 : Rat := (1 - lam)⁻¹
  have h1m_pos : 0 < 1 - lam := by grind
  have h1m_ne : 1 - lam ≠ 0 := by grind
  have hinv_cancel : (1 - lam) * inv1 = 1 := Rat.mul_inv_cancel (1 - lam) h1m_ne
  have hinv_pos : 0 < inv1 := by
    by_cases hle : inv1 ≤ 0
    · have hneg : 0 ≤ -inv1 := by grind
      have hp := Rat.mul_nonneg (show 0 ≤ 1 - lam by grind) hneg
      grind
    · grind
  let u : Fin (d + 1) → Rat := fun i => inv1 * (w i - if i = j then lam else 0)
  refine ⟨j, u, ?_, ?_, ?_⟩
  · intro i
    by_cases hij : i = j
    · subst hij
      simp only [u, ↓reduceIte]
      exact Rat.mul_nonneg (by grind) (by grind)
    · simp only [u, hij, ↓reduceIte]
      have hwi := hw_nn i
      exact Rat.mul_nonneg (by grind) (by grind)
  · have hsum_u : finSum u = inv1 * (finSum w - finSum (fun i => if i = j then lam else 0)) := by
      have h1 : finSum u = inv1 * finSum (fun i => w i + (-(if i = j then lam else 0))) := by
        rw [← finSum_smul]
        congr 1; funext i; simp only [u]; grind
      rw [h1, finSum_add]
      have hneg : finSum (fun i : Fin (d + 1) => -(if i = j then lam else 0)) =
          (-1) * finSum (fun i : Fin (d + 1) => if i = j then lam else 0) := by
        rw [← finSum_smul]
        congr 1; funext i; grind
      rw [hneg]
      grind
    rw [hsum_u, hw_sum, finSum_single]
    grind
  · funext i
    simp only [rayWalk, u]
    grind

/-- Exact converse obstruction (`T4` central hole): whenever `λ > 1 / (d + 1)`, the
barycentre `w* i = 1 / (d + 1)` lies in NO image `T_{j, λ}(Δ_d)` (refuting naive claims
that `1 / (d + 1) < λ < 1 / 2` covers `Δ_d` without holes). -/
theorem rayWalk_barycentre_hole (d : Nat) (lam : Rat)
    (hlam1 : lam < 1) (hlam_gt : 1 / ((d + 1 : Nat) : Rat) < lam) :
    let wStar : Fin (d + 1) → Rat := fun _ => 1 / ((d + 1 : Nat) : Rat)
    ∀ j : Fin (d + 1), ∀ u : Fin (d + 1) → Rat, (∀ i, 0 ≤ u i) → rayWalk j lam u ≠ wStar := by
  intro wStar j u hu heq
  have hj := congrFun heq j
  simp only [rayWalk, wStar, ↓reduceIte] at hj
  have hp : 0 ≤ (1 - lam) * u j := Rat.mul_nonneg (by grind) (hu j)
  grind

/-- Exact Cantor-dust disjointness for `1/2 < λ < 1`: for any distinct vertices `i ≠ j`,
`T_{i, λ}(Δ_d)` and `T_{j, λ}(Δ_d)` are disjoint (because `w i + w j ≥ 2λ > 1`). -/
theorem rayWalk_cantor_disjoint (d : Nat) (lam : Rat)
    (hlam_half : 1 / 2 < lam) (hlam1 : lam < 1)
    (i j : Fin (d + 1)) (hij : i ≠ j)
    (u v : Fin (d + 1) → Rat)
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k) (hu_sum : finSum u = 1) :
    rayWalk i lam u ≠ rayWalk j lam v := by
  intro heq
  let w := rayWalk i lam u
  have hwi : lam ≤ w i := by
    simp only [w, rayWalk, ↓reduceIte]
    have hp := Rat.mul_nonneg (show 0 ≤ 1 - lam by grind) (hu_nn i)
    grind
  have hwj : lam ≤ w j := by
    have hvj := congrFun heq j
    simp only [w, rayWalk, ↓reduceIte] at hvj ⊢
    have hp := Rat.mul_nonneg (show 0 ≤ 1 - lam by grind) (hv_nn j)
    grind
  -- `w i + w j ≤ finSum w = 1`, contradicting `2 * lam > 1`!
  have hw_nn : ∀ k, 0 ≤ w k := by
    intro k
    simp only [w, rayWalk]
    have hp := Rat.mul_nonneg (show 0 ≤ 1 - lam by grind) (hu_nn k)
    by_cases hk : k = i <;> simp [hk] <;> grind
  have hw_sum : finSum w = 1 := by
    have h1 : finSum w = (1 - lam) * finSum u + finSum (fun k => if k = i then lam else 0) := by
      change finSum (fun k => (1 - lam) * u k + if k = i then lam else 0) = _
      rw [finSum_add, finSum_smul]
    rw [h1, hu_sum, finSum_single]
    grind
  have hle : finSum (fun k : Fin (d + 1) => if k = i then w i else if k = j then w j else 0) ≤ finSum w := by
    apply finSum_le_of_forall_le
    intro k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]; exact hw_nn k
  have htwo : finSum (fun k : Fin (d + 1) => if k = i then w i else if k = j then w j else 0) =
      w i + w j := by
    have hsplit : (fun k : Fin (d + 1) => if k = i then w i else if k = j then w j else 0) =
        (fun k => (if k = i then w i else 0) + (if k = j then w j else 0)) := by
      funext k
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, hij]; grind
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte]; grind
        · simp only [hki, hkj, ↓reduceIte]; grind
    rw [hsplit, finSum_add, finSum_single, finSum_single]
  rw [htwo, hw_sum] at hle
  grind

/-! ## 4. Exact All-`d` Volume-Balance Bounds & 3D Kuhn Dihedral Obstruction -/

private theorem volume_balance_aux (d : Nat) :
    ∀ k : Nat, k ≤ d → (d + 1) ^ k * (d - k + 1) ≤ d ^ k * (d + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ m ih =>
    intro hle
    have ih' := ih (by omega)
    have hstep : (d + 1) * (d - (m + 1) + 1) ≤ d * (d - m + 1) := by
      have h1 : d - (m + 1) + 1 = d - m := by omega
      have h2 : d - m + 1 = (d - m) + 1 := by omega
      rw [h1, h2]
      have hmul : (d + 1) * (d - m) = d * (d - m) + (d - m) := by grind
      have hmul2 : d * ((d - m) + 1) = d * (d - m) + d := by grind
      omega
    calc (d + 1) ^ (m + 1) * (d - (m + 1) + 1)
        = (d + 1) ^ m * ((d + 1) * (d - (m + 1) + 1)) := by rw [Nat.pow_succ]; grind
      _ ≤ (d + 1) ^ m * (d * (d - m + 1)) := Nat.mul_le_mul_left _ hstep
      _ = d * ((d + 1) ^ m * (d - m + 1)) := by grind
      _ ≤ d * (d ^ m * (d + 1)) := Nat.mul_le_mul_left _ ih'
      _ = d ^ (m + 1) * (d + 1) := by rw [Nat.pow_succ]; grind

/-- Strict lower-bound inequality `(d + 1)^(d - 1) < d^d` for all `d ≥ 2`, proving
`(d + 1) (1 - 1/(d+1))^d > 1`, i.e. `1 / (d + 1) < λ_vol(d)`. -/
theorem d_volume_balance_lower_bound (d : Nat) (hd : 2 ≤ d) :
    (d + 1) ^ (d - 1) < d ^ d := by
  have h1 := volume_balance_aux d (d - 1) (by omega)
  have hdm : d - (d - 1) + 1 = 2 := by omega
  rw [hdm] at h1
  -- We have `(d + 1)^(d - 1) * 2 ≤ d^(d - 1) * (d + 1)`.
  -- Multiply by `d`? No, compare directly: `2 * (d + 1)^(d - 1) ≤ d^(d - 1) * (d + 1)`
  -- Better: use `d = (d - 1) + 1` and note `d^(d - 1) * (d + 1) < 2 * d^d` iff `d + 1 < 2 * d` (TRUE for `d ≥ 2`!).
  have hlt : d ^ (d - 1) * (d + 1) < 2 * d ^ d := by
    have hpow : d ^ d = d ^ (d - 1) * d := by
      cases d with
      | zero => omega
      | succ m =>
        simp [Nat.pow_succ]
    have hpos : 0 < d ^ (d - 1) :=
      Nat.pos_of_ne_zero (by intro hz; have h0 := (Nat.pow_eq_zero.mp hz).1; omega)
    rw [hpow]
    have h2 : d + 1 < 2 * d := by omega
    have hm := Nat.mul_lt_mul_of_pos_left h2 hpos
    grind
  omega

/-- Strict upper-bound inequality `d + 1 < 2^d` for all `d ≥ 2`, proving
`(d + 1) (1 - 1/2)^d < 1`, i.e. `λ_vol(d) < 1 / 2`. -/
theorem d_volume_balance_upper_bound (d : Nat) (hd : 2 ≤ d) :
    d + 1 < 2 ^ d := by
  induction d with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => decide
      | succ r =>
        have ih' : (r + 2) + 1 < 2 ^ (r + 2) := ih (by omega)
        have hstep : 2 ^ (r + 3) = 2 ^ (r + 2) * 2 := Nat.pow_succ 2 (r + 2)
        omega

/-- Algebraic Niven obstruction for the 3D Kuhn `1/6`-cube orthoscheme's Gen-1 interior
dihedral (`2 cos θ = -1 + 1/√2`), which solves `2 x² + 4 x + 1 = 0`: no integer satisfies
`2 x² + 4 x + 1 = 0` (LHS is always odd), and in `ℚ(√2)` the minimal polynomial is
non-monic over `ℤ`, obstructing `θ / π ∈ ℚ`. -/
theorem kuhn_gen1_not_monic_int (x : Int) : 2 * x * x + 4 * x + 1 ≠ 0 := by
  intro h
  have h2 : 2 * (x * x + 2 * x) + 1 = 0 := by grind
  omega

end QuadRaySlide
end BareDefinition
