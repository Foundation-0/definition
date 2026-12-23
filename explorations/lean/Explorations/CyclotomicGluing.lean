import Explorations.S5HermitianUnitCerts

/-!
# Cyclotomic Gluing and Central-Involution Spinor Transfer

Zero-Mathlib formalization (`Init` only, standard Lean axioms only) of two integral group-ring
gluing bridges linking finite-group actions on `2T = SL_2(F_3) -> A_4` and cyclic `p`-groups
`Z[C_{p^a}]` to the Hermitian unit and `k = 3` Witt-carry phase-transition certificates in
`Explorations.S5HermitianUnitCerts`:

1. **Central-involution fiber-product gluing (`Z[C_2] = Z x_{F_2} Z`) and `2T -> A_4` spinor
   transfer (`4 == 4`).** Any central involution `z` splits `Z[G]` cleanly at every odd prime,
   while modulo `2` the `z = -1` sector descends to `F_2[G/<z>]`. On `2T = SL_2(F_3)`, the
   explicit isomorphism `SL_2(F_3) ~= Hurwitz_24` induces a `4`-dimensional primitive Hurwitz
   order lattice `O_Hurwitz = Z[1, i, j, (1 + i + j + k)/2]` whose reduction modulo `2` on
   `A_4 = 2T / {+-I}` has exact `F_2`-rank `4` (whereas the index-2 sublattice `Z[1, i, j, k]`
   collapses to `F_2`-rank `1`), annihilates all `16` projected order-3 coset indicators, and
   therefore identifies the `4`-dimensional `F_2`-quotient of the order-3 coset lattice
   (`rank = 8`, `corank = 12 - 8 = 4 == 4`).
2. **Rim-Milnor cyclotomic gluing Smith normal form certificates on `Z[C_{p^a}]`.** Exact
   unimodular certificates `U * U_inv = I`, `V * V_inv = I`, `U * Delta_N^r * V = diag` for
   `Delta_N^r = (T - I)^r` on `C_4, C_8, C_9` show that the top invariant factor exceeds the
   unglued cyclotomic ideal bound `ceil((r - 1) / phi(p^a))` by the gluing surplus `+(a - 1)`
   at `r = 2`, jumping across the `d_2 = 2 -> 3` threshold of the `k = 3` Witt-carry switch
   (`C_4` top factor `4 = 2^2` OFF vs `C_8` top factor `8 = 2^3` ON) and hitting `3^3 = 27`
   on `C_9` (`r = 4`), matching the `v_2 >= 8, v_3 >= 3` Brauer valuation floors in
   `S5HermitianUnitCerts`.
-/

namespace BareDefinition.CyclotomicGluing

open BareDefinition.S5HermitianUnitCerts

/-! ### 1. Universal Central-Involution Fiber-Product Gluing (`Z[C_2] = Z x_{F_2} Z`) -/

/-- Exact characteristic-2 congruence for central-involution splitting `e_+ = (1+z)/2`,
    `e_- = (1-z)/2`: every integer pair `(x, y)` satisfies `2 | ((x + y) - (x - y))`, and
    conversely every `(u, v)` with `2 | (u - v)` lifts to integers `(x, y)` with
    `u = x + y` and `v = x - y`. -/
theorem central_involution_fiber_product_gluing :
    (∀ x y : Int, (2 : Int) ∣ ((x + y) - (x - y))) ∧
    (∀ u v : Int, (2 : Int) ∣ (u - v) → ∃ x y : Int, x + y = u ∧ x - y = v) := by
  refine ⟨?_, ?_⟩
  · intro x y
    refine ⟨y, ?_⟩
    have h : (x + y) - (x - y) = y + y := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [Int.add_comm x y, Int.add_assoc, ← Int.add_assoc x (-x) y, Int.add_right_neg, Int.zero_add]
    rw [h, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
  · intro u v hdiv
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨v + k, k, ?_, ?_⟩
    · have hu : u = v + 2 * k := by
        have h1 := congrArg (fun t => t + v) hk
        simp only [Int.sub_eq_add_neg] at h1
        rw [Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
        rw [h1, Int.add_comm]
      rw [hu, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_assoc]
    · simp only [Int.sub_eq_add_neg]
      rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]

/-- Exact two-sided reconstruction of the fiber-product gluing map `(x, y) |-> (x + y, x - y)`:
    the map is injective on `Int x Int`, and on any `(u, v)` with `u - v = 2 * k` its exact
    integer inverse recovers `(x, y) = (v + k, k)` uniquely. -/
theorem central_involution_gluing_reconstruct :
    (∀ x1 y1 x2 y2 : Int, x1 + y1 = x2 + y2 → x1 - y1 = x2 - y2 → x1 = x2 ∧ y1 = y2) ∧
    (∀ x y : Int, ((x + y) + (x - y)) / 2 = x ∧ ((x + y) - (x - y)) / 2 = y) := by
  refine ⟨?_, ?_⟩
  · intro x1 y1 x2 y2 hadd hsub
    have hsum : (x1 + y1) + (x1 - y1) = (x2 + y2) + (x2 - y2) := by rw [hadd, hsub]
    have hclean : ∀ a b : Int, (a + b) + (a - b) = 2 * a := fun a b => by
      simp only [Int.sub_eq_add_neg]
      rw [Int.add_assoc, ← Int.add_assoc b a (-b), Int.add_comm b a, Int.add_assoc a b (-b),
        Int.add_right_neg, Int.add_zero, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [hclean, hclean] at hsum
    have hx : x1 = x2 := Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) hsum
    rw [hx] at hadd
    have hy : y1 = y2 := Int.add_left_cancel hadd
    exact ⟨hx, hy⟩
  · intro x y
    have hs : (x + y) + (x - y) = x * 2 := by
      simp only [Int.sub_eq_add_neg]
      rw [Int.add_assoc, ← Int.add_assoc y x (-y), Int.add_comm y x, Int.add_assoc x y (-y),
        Int.add_right_neg, Int.add_zero, show (2 : Int) = 1 + 1 from rfl, Int.mul_add, Int.mul_one]
    have hd : (x + y) - (x - y) = y * 2 := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [Int.add_comm x y, Int.add_assoc, ← Int.add_assoc x (-x) y, Int.add_right_neg,
        Int.zero_add, show (2 : Int) = 1 + 1 from rfl, Int.mul_add, Int.mul_one]
    rw [hs, hd, Int.mul_ediv_cancel x (by decide : (2 : Int) ≠ 0),
      Int.mul_ediv_cancel y (by decide : (2 : Int) ≠ 0)]
    exact ⟨rfl, rfl⟩

/-- Odd-prime blindness vs characteristic-2 transfer:
    (1) Modulo any odd `m = 2 * k + 1`, `2` has exact Bezout inverse `k + 1`
        (`2 * (k + 1) - (2 * k + 1) = 1`), so `e_+` and `e_-` split cleanly with zero gluing.
    (2) Modulo `2`, `x + y` and `x - y` have identical parity (`(x + y) % 2 = (x - y) % 2`),
        and any anti-symmetric integer function `f(z*g) = -f(g)` satisfies
        `f(z*g) % 2 = f(g) % 2`, descending to a well-defined `F_2`-vector on `G/<z>`. -/
theorem central_pair_odd_blind_mod2_transfer :
    (∀ k : Int, 2 * (k + 1) - (2 * k + 1) = 1) ∧
    (∀ x y : Int, (x + y) % 2 = (x - y) % 2) ∧
    (∀ a : Int, (-a) % 2 = a % 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    omega
  · intro x y
    omega
  · intro a
    omega

/-! ### 2. Exact `2T = SL_2(F_3) ~= Hurwitz_24` Isomorphism and `4 == 4` Transfer on `A_4` -/

/-- Doubled Hurwitz quaternion `(v0, v1, v2, v3)` representing `(v0 + v1*i + v2*j + v3*k) / 2`. -/
abbrev H4 := Int × Int × Int × Int

/-- Exact multiplication on doubled Hurwitz quaternions `(p * q) / 2`. -/
def hmul (p q : H4) : H4 :=
  let (a, b, c, d) := p
  let (e, f, g, h) := q
  ((a * e - b * f - c * g - d * h) / 2,
   (a * f + b * e + c * h - d * g) / 2,
   (a * g - b * h + c * e + d * f) / 2,
   (a * h + b * g - c * f + d * e) / 2)

/-- Squared norm of a doubled Hurwitz unit (`v0^2 + v1^2 + v2^2 + v3^2`, equal to `4`). -/
def hnormSq (p : H4) : Int :=
  let (a, b, c, d) := p
  a * a + b * b + c * c + d * d

/-- Explicit group isomorphism `SL_2(F_3) -> Hurwitz_24` (`matI -> 2`, `matIgen -> 2i`,
    `matJgen -> 2j`, `matRho -> (-1, -1, 1, 1)`). -/
def sl2ToHurwitz (g : M2) : H4 :=
  match g with

  | (0, 1, 2, 0) => (0, -2, 0, 0)
  | (0, 1, 2, 1) => (1, 1, 1, -1)
  | (0, 1, 2, 2) => (-1, 1, -1, 1)
  | (0, 2, 1, 0) => (0, 2, 0, 0)
  | (0, 2, 1, 1) => (1, -1, 1, -1)
  | (0, 2, 1, 2) => (-1, -1, -1, 1)
  | (1, 0, 0, 1) => (2, 0, 0, 0)
  | (1, 0, 1, 1) => (-1, 1, -1, -1)
  | (1, 0, 2, 1) => (-1, -1, 1, 1)
  | (1, 1, 0, 1) => (-1, -1, -1, -1)
  | (1, 1, 1, 2) => (0, 0, 2, 0)
  | (1, 1, 2, 0) => (1, 1, -1, 1)
  | (1, 2, 0, 1) => (-1, 1, 1, 1)
  | (1, 2, 1, 0) => (1, -1, -1, 1)
  | (1, 2, 2, 2) => (0, 0, 0, -2)
  | (2, 0, 0, 2) => (-2, 0, 0, 0)
  | (2, 0, 1, 2) => (1, 1, -1, -1)
  | (2, 0, 2, 2) => (1, -1, 1, 1)
  | (2, 1, 0, 2) => (1, -1, -1, -1)
  | (2, 1, 1, 1) => (0, 0, 0, 2)
  | (2, 1, 2, 0) => (-1, 1, 1, -1)
  | (2, 2, 0, 2) => (1, 1, 1, 1)
  | (2, 2, 1, 0) => (-1, -1, 1, -1)
  | (2, 2, 2, 1) => (0, 0, -2, 0)
  | _ => (0, 0, 0, 0)

/-- Primitive Hurwitz order `Z`-basis coordinates for `O_Hurwitz = Z[1, i, j, (1 + i + j + k)/2]`:
    maps doubled `(v0, v1, v2, v3)` to `((v0 - v3)/2, (v1 - v3)/2, (v2 - v3)/2, v3)`. -/
def primHurwitz (p : H4) : H4 :=
  let (a, b, c, d) := p
  ((a - d) / 2, (b - d) / 2, (c - d) / 2, d)

/-- Canonical `12` coset representatives of `A_4 = SL_2(F_3) / {+-I}` (in `sl2List` order). -/
def a4Reps : List M2 :=
  [(0, 1, 2, 0),
   (0, 1, 2, 1),
   (0, 1, 2, 2),
   (1, 0, 0, 1),
   (1, 0, 1, 1),
   (1, 0, 2, 1),
   (1, 1, 0, 1),
   (1, 1, 1, 2),
   (1, 1, 2, 0),
   (1, 2, 0, 1),
   (1, 2, 1, 0),
   (1, 2, 2, 2)]

/-- `4 x 12` `F_2` spinor projection matrix on `A_4` using the primitive Hurwitz `Z`-basis. -/
def hurwitzPrimMod2Rows : List (List Nat) :=
  [a4Reps.map fun g => ((primHurwitz (sl2ToHurwitz g)).1 % 2).toNat,
   a4Reps.map fun g => ((primHurwitz (sl2ToHurwitz g)).2.1 % 2).toNat,
   a4Reps.map fun g => ((primHurwitz (sl2ToHurwitz g)).2.2.1 % 2).toNat,
   a4Reps.map fun g => ((primHurwitz (sl2ToHurwitz g)).2.2.2 % 2).toNat]

/-- Naive `4 x 12` `F_2` reduction of doubled coordinates in the index-2 sublattice `Z[1, i, j, k]`. -/
def hurwitzDoubledMod2Rows : List (List Nat) :=
  [a4Reps.map fun g => ((sl2ToHurwitz g).1 % 2).toNat,
   a4Reps.map fun g => ((sl2ToHurwitz g).2.1 % 2).toNat,
   a4Reps.map fun g => ((sl2ToHurwitz g).2.2.1 % 2).toNat,
   a4Reps.map fun g => ((sl2ToHurwitz g).2.2.2 % 2).toNat]

/-- Explicit `4 x 4` `F_2`-inverse certifying `rank_{F_2}(hurwitzPrimMod2Rows) = 4`
    on columns `[0, 1, 3, 4]`. -/
def hurwitzCols4 : List Nat := [0, 1, 3, 4]
def hurwitzInv4 : List (List Nat) :=
  [[0, 1, 0, 1],
   [0, 0, 1, 0],
   [1, 0, 1, 0],
   [0, 0, 1, 1]]

/-- All `16` projected order-3 left-coset supports inside `A_4` (indexed by `a4Reps`). -/
def a4Order3Cosets16 : List (List Nat) :=
  [[0, 1, 2],
   [0, 4, 6],
   [0, 5, 9],
   [0, 8, 10],
   [1, 3, 10],
   [1, 5, 7],
   [1, 6, 11],
   [2, 3, 8],
   [2, 4, 11],
   [2, 7, 9],
   [3, 4, 5],
   [3, 6, 9],
   [4, 7, 10],
   [5, 8, 11],
   [6, 7, 8],
   [9, 10, 11]]

/-- `8` independent projected order-3 coset supports forming an `F_2`-basis of `pi(L_{(2,3)})`. -/
def a4Sub8Cosets : List (List Nat) :=
  [[0, 1, 2],
   [0, 4, 6],
   [0, 5, 9],
   [0, 8, 10],
   [1, 3, 10],
   [1, 5, 7],
   [1, 6, 11],
   [3, 4, 5]]

/-- `8` pivot columns and explicit `8 x 8` `F_2`-inverse certifying `rank_{F_2}(pi(L_{(2,3)})) = 8`. -/
def a4Sub8Cols : List Nat := [0, 1, 4, 5, 2, 3, 6, 9]
def a4Sub8Inv : List (List Nat) :=
  [[0, 0, 0, 1, 0, 0, 0, 0],
   [0, 1, 0, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 1, 1, 0, 1],
   [0, 1, 0, 1, 1, 0, 1, 1],
   [1, 1, 0, 0, 1, 1, 1, 1],
   [0, 1, 0, 1, 0, 1, 1, 1],
   [0, 1, 0, 1, 1, 1, 0, 1],
   [0, 1, 1, 0, 1, 0, 1, 1]]

def natAt (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

def matF2Mul (A B : List (List Nat)) : List (List Nat) :=
  A.map fun row =>
    (List.range (B.getD 0 []).length).map fun j =>
      ((List.range row.length).foldl (fun acc k => acc + natAt row k * natAt (B.getD k []) j) 0) % 2

def idMatNat (n : Nat) : List (List Nat) :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0

/-- Exact group isomorphism `2T = SL_2(F_3) ~= Hurwitz_24` certified on all `24 x 24 = 576` pairs:
    (1) Every element maps to a distinct Hurwitz unit of doubled squared norm `4`.
    (2) Exact homomorphism `sl2ToHurwitz (g * h) = hmul (sl2ToHurwitz g) (sl2ToHurwitz h)`.
    (3) Central involution `matZ` negates every image, and the real component equals `chi2a`.
    (4) Primitive Hurwitz coordinates are integral on all `24` elements and descend modulo `2`
        to `A_4 = SL_2(F_3) / {+-I}`. -/
theorem sl2f3_hurwitz_isomorphism_and_gram :
    (sl2List.length = 24) ∧
    (sl2List.all fun g => hnormSq (sl2ToHurwitz g) == 4) = true ∧
    (sl2List.all fun g => sl2List.all fun h =>
      (sl2ToHurwitz g == sl2ToHurwitz h) == (g == h)) = true ∧
    (sl2List.all fun g => sl2List.all fun h =>
      sl2ToHurwitz (mm3 g h) == hmul (sl2ToHurwitz g) (sl2ToHurwitz h)) = true ∧
    (sl2List.all fun g =>
      let (a, b, c, d) := sl2ToHurwitz g
      sl2ToHurwitz (mm3 matZ g) == (-a, -b, -c, -d) && a == chi2a g) = true ∧
    (sl2List.all fun g =>
      let (a, b, c, d) := sl2ToHurwitz g
      ((a - d) % 2 == 0) && ((b - d) % 2 == 0) && ((c - d) % 2 == 0) &&
      let p1 := primHurwitz (sl2ToHurwitz g)
      let p2 := primHurwitz (sl2ToHurwitz (mm3 matZ g))
      (p1.1 % 2 == p2.1 % 2) && (p1.2.1 % 2 == p2.2.1 % 2) &&
      (p1.2.2.1 % 2 == p2.2.2.1 % 2) && (p1.2.2.2 % 2 == p2.2.2.2 % 2)) = true := by
  decide

/-- Central-pair `4 == 4` transfer theorem on `2T = SL_2(F_3) -> A_4`:
    (1) Primitive Hurwitz spinor reduction `hurwitzPrimMod2Rows` has exact `F_2`-rank `4`
        (witnessed by `hurwitzInv4` on columns `[0, 1, 3, 4]`).
    (2) Naive index-2 doubled coordinates `hurwitzDoubledMod2Rows` collapse to `F_2`-rank `1`
        (all four rows coincide), showing why the primitive Hurwitz lattice `O_Hurwitz` is essential.
    (3) All `16` projected order-3 coset indicators of `A_4` are strictly `F_2`-orthogonal to
        all `4` rows of `hurwitzPrimMod2Rows`.
    (4) The `8` independent order-3 cosets `a4Sub8Cosets` have exact `F_2`-rank `8`
        (witnessed by `a4Sub8Inv` on `a4Sub8Cols`), so `corank_{F_2}(pi(L_{(2,3)})) = 12 - 8 = 4 == 4`
        matches the `4`-dimensional Hurwitz spinor quotient `(Z/2Z)^4` identically. -/
theorem sl2f3_central_pair_hurwitz_4_eq_4 :
    let sub4 := hurwitzPrimMod2Rows.map fun row => hurwitzCols4.map fun c => natAt row c
    let sub8 := a4Sub8Cosets.map fun coset => a4Sub8Cols.map fun c => if coset.contains c then 1 else 0
    (a4Reps.length = 12 ∧ a4Order3Cosets16.length = 16 ∧ 12 - 8 = 4) ∧
    (matF2Mul hurwitzInv4 sub4 == idMatNat 4) = true ∧
    (hurwitzDoubledMod2Rows.all fun r => r == hurwitzDoubledMod2Rows.getD 0 []) = true ∧
    (hurwitzPrimMod2Rows.all fun row =>
      a4Order3Cosets16.all fun coset =>
        (coset.foldl (fun acc c => acc + natAt row c) 0) % 2 == 0) = true ∧
    (a4Sub8Cosets.all fun c => a4Order3Cosets16.contains c) = true ∧
    (matF2Mul a4Sub8Inv sub8 == idMatNat 8) = true := by
  decide

/-! ### 3. Exact Integer Unimodular SNF Certificates for Rim-Milnor Cyclotomic Gluing -/

def intAt (xs : List Int) (i : Nat) : Int := xs.getD i 0

def matIntMul (A B : List (List Int)) : List (List Int) :=
  A.map fun row =>
    (List.range (B.getD 0 []).length).map fun j =>
      (List.range row.length).foldl (fun acc k => acc + intAt row k * intAt (B.getD k []) j) 0

def idMatInt (n : Nat) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0

def diagMatInt (d : List Int) : List (List Int) :=
  (List.range d.length).map fun i =>
    (List.range d.length).map fun j => if i == j then intAt d i else 0

/-- Augmentation operator `Delta_N = T - I` (`T e_j = e_{(j+1) mod N}`) on `Z[C_N]`. -/
def deltaMat (n : Nat) : List (List Int) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      let shift := if i == (j + 1) % n then (1 : Int) else 0
      let ident := if i == j then (1 : Int) else 0
      shift - ident

/-- Exact matrix power `M^r` over `Int`. -/
def matIntPow (n : Nat) (M : List (List Int)) : Nat → List (List Int)
  | 0 => idMatInt n
  | r + 1 => matIntMul (matIntPow n M r) M

/-- Checks that `U, V` are unimodular (`U * Ui = I`, `V * Vi = I`) and
    `U * Delta_n^r * V = diagMatInt diag`. -/
def checkSnfCert (n r : Nat) (U Ui V Vi : List (List Int)) (diag : List Int) : Bool :=
  (matIntMul U Ui == idMatInt n) &&
  (matIntMul V Vi == idMatInt n) &&
  (matIntMul (matIntMul U (matIntPow n (deltaMat n) r)) V == diagMatInt diag)


def c4_r2_U : List (List Int) :=
  [[1, 0, 0, 0],
   [2, 1, 0, 0],
   [3, 2, 1, 0],
   [1, 1, 1, 1]]

def c4_r2_Ui : List (List Int) :=
  [[1, 0, 0, 0],
   [-2, 1, 0, 0],
   [1, -2, 1, 0],
   [0, 1, -1, 1]]

def c4_r2_V : List (List Int) :=
  [[1, 0, -1, 1],
   [0, 1, -2, 1],
   [0, 0, 1, 1],
   [0, 0, 0, 1]]

def c4_r2_Vi : List (List Int) :=
  [[1, 0, 1, -2],
   [0, 1, 2, -3],
   [0, 0, 1, -1],
   [0, 0, 0, 1]]

def c8_r2_U : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [2, 1, 0, 0, 0, 0, 0, 0],
   [3, 2, 1, 0, 0, 0, 0, 0],
   [4, 3, 2, 1, 0, 0, 0, 0],
   [5, 4, 3, 2, 1, 0, 0, 0],
   [6, 5, 4, 3, 2, 1, 0, 0],
   [7, 6, 5, 4, 3, 2, 1, 0],
   [1, 1, 1, 1, 1, 1, 1, 1]]

def c8_r2_Ui : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [-2, 1, 0, 0, 0, 0, 0, 0],
   [1, -2, 1, 0, 0, 0, 0, 0],
   [0, 1, -2, 1, 0, 0, 0, 0],
   [0, 0, 1, -2, 1, 0, 0, 0],
   [0, 0, 0, 1, -2, 1, 0, 0],
   [0, 0, 0, 0, 1, -2, 1, 0],
   [0, 0, 0, 0, 0, 1, -1, 1]]

def c8_r2_V : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, -1, 1],
   [0, 1, 0, 0, 0, 0, -2, 1],
   [0, 0, 1, 0, 0, 0, -3, 1],
   [0, 0, 0, 1, 0, 0, -4, 1],
   [0, 0, 0, 0, 1, 0, -5, 1],
   [0, 0, 0, 0, 0, 1, -6, 1],
   [0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def c8_r2_Vi : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 1, -2],
   [0, 1, 0, 0, 0, 0, 2, -3],
   [0, 0, 1, 0, 0, 0, 3, -4],
   [0, 0, 0, 1, 0, 0, 4, -5],
   [0, 0, 0, 0, 1, 0, 5, -6],
   [0, 0, 0, 0, 0, 1, 6, -7],
   [0, 0, 0, 0, 0, 0, 1, -1],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def c8_r3_U : List (List Int) :=
  [[-1, 0, 0, 0, 0, 0, 0, 0],
   [-3, -1, 0, 0, 0, 0, 0, 0],
   [-6, -3, -1, 0, 0, 0, 0, 0],
   [-10, -6, -3, -1, 0, 0, 0, 0],
   [-15, -10, -6, -3, -1, 0, 0, 0],
   [10, 6, 3, 1, 0, 0, 1, 3],
   [-15, -8, -3, 0, 1, 0, -3, -8],
   [1, 1, 1, 1, 1, 1, 1, 1]]

def c8_r3_Ui : List (List Int) :=
  [[-1, 0, 0, 0, 0, 0, 0, 0],
   [3, -1, 0, 0, 0, 0, 0, 0],
   [-3, 3, -1, 0, 0, 0, 0, 0],
   [1, -3, 3, -1, 0, 0, 0, 0],
   [0, 1, -3, 3, -1, 0, 0, 0],
   [0, 0, 1, -3, 3, 5, 2, 1],
   [0, 0, 0, 1, -3, -8, -3, 0],
   [0, 0, 0, 0, 1, 3, 1, 0]]

def c8_r3_V : List (List Int) :=
  [[1, 0, 0, 0, 0, 1, 1, 1],
   [0, 1, 0, 0, 0, 3, 4, 1],
   [0, 0, 1, 0, 0, 6, 9, 1],
   [0, 0, 0, 1, 0, 10, 16, 1],
   [0, 0, 0, 0, 1, 15, 25, 1],
   [0, 0, 0, 0, 0, 1, 4, 1],
   [0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def c8_r3_Vi : List (List Int) :=
  [[1, 0, 0, 0, 0, -1, 3, -3],
   [0, 1, 0, 0, 0, -3, 8, -6],
   [0, 0, 1, 0, 0, -6, 15, -10],
   [0, 0, 0, 1, 0, -10, 24, -15],
   [0, 0, 0, 0, 1, -15, 35, -21],
   [0, 0, 0, 0, 0, 1, -4, 3],
   [0, 0, 0, 0, 0, 0, 1, -1],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def c8_r4_U : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [4, 1, 0, 0, 0, 0, 0, 0],
   [10, 4, 1, 0, 0, 0, 0, 0],
   [20, 10, 4, 1, 0, 0, 0, 0],
   [106, 81, 51, 22, 0, -9, 1, 36],
   [-8, -8, -6, -3, 0, 2, 2, -1],
   [16, 23, 20, 11, 0, -9, -12, -5],
   [1, 1, 1, 1, 1, 1, 1, 1]]

def c8_r4_Ui : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [-4, 1, 0, 0, 0, 0, 0, 0],
   [6, -4, 1, 0, 0, 0, 0, 0],
   [-4, 6, -4, 1, 0, 0, 0, 0],
   [1, -4, 6, -4, 9, 175, 30, 1],
   [0, 1, -4, 6, -22, -427, -73, 0],
   [0, 0, 1, -4, 19, 369, 63, 0],
   [0, 0, 0, 1, -6, -117, -20, 0]]

def c8_r4_V : List (List Int) :=
  [[1, 0, 0, 0, -1, -17, -19, 1],
   [0, 1, 0, 0, -4, -74, -96, 1],
   [0, 0, 1, 0, -10, -190, -255, 1],
   [0, 0, 0, 1, -20, -385, -524, 1],
   [0, 0, 0, 0, 1, 21, 29, 1],
   [0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 4, 1]]

def c8_r4_Vi : List (List Int) :=
  [[1, 0, 0, 0, 1, -4, 6, -4],
   [0, 1, 0, 0, 4, -15, 20, -10],
   [0, 0, 1, 0, 10, -36, 45, -20],
   [0, 0, 0, 1, 20, -70, 84, -35],
   [0, 0, 0, 0, 1, -35, 55, -21],
   [0, 0, 0, 0, 0, 3, -4, 1],
   [0, 0, 0, 0, 0, -1, 1, 0],
   [0, 0, 0, 0, 0, 1, 0, 0]]

def c9_r2_U : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 1, 0, 0, 0, 0, 0, 0, 0],
   [3, 2, 1, 0, 0, 0, 0, 0, 0],
   [4, 3, 2, 1, 0, 0, 0, 0, 0],
   [5, 4, 3, 2, 1, 0, 0, 0, 0],
   [6, 5, 4, 3, 2, 1, 0, 0, 0],
   [7, 6, 5, 4, 3, 2, 1, 0, 0],
   [8, 7, 6, 5, 4, 3, 2, 1, 0],
   [1, 1, 1, 1, 1, 1, 1, 1, 1]]

def c9_r2_Ui : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
   [-2, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, -2, 1, 0, 0, 0, 0, 0, 0],
   [0, 1, -2, 1, 0, 0, 0, 0, 0],
   [0, 0, 1, -2, 1, 0, 0, 0, 0],
   [0, 0, 0, 1, -2, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, -2, 1, 0, 0],
   [0, 0, 0, 0, 0, 1, -2, 1, 0],
   [0, 0, 0, 0, 0, 0, 1, -1, 1]]

def c9_r2_V : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, -1, 1],
   [0, 1, 0, 0, 0, 0, 0, -2, 1],
   [0, 0, 1, 0, 0, 0, 0, -3, 1],
   [0, 0, 0, 1, 0, 0, 0, -4, 1],
   [0, 0, 0, 0, 1, 0, 0, -5, 1],
   [0, 0, 0, 0, 0, 1, 0, -6, 1],
   [0, 0, 0, 0, 0, 0, 1, -7, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1]]

def c9_r2_Vi : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 1, -2],
   [0, 1, 0, 0, 0, 0, 0, 2, -3],
   [0, 0, 1, 0, 0, 0, 0, 3, -4],
   [0, 0, 0, 1, 0, 0, 0, 4, -5],
   [0, 0, 0, 0, 1, 0, 0, 5, -6],
   [0, 0, 0, 0, 0, 1, 0, 6, -7],
   [0, 0, 0, 0, 0, 0, 1, 7, -8],
   [0, 0, 0, 0, 0, 0, 0, 1, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1]]

def c9_r3_U : List (List Int) :=
  [[-1, 0, 0, 0, 0, 0, 0, 0, 0],
   [-3, -1, 0, 0, 0, 0, 0, 0, 0],
   [-6, -3, -1, 0, 0, 0, 0, 0, 0],
   [-10, -6, -3, -1, 0, 0, 0, 0, 0],
   [-15, -10, -6, -3, -1, 0, 0, 0, 0],
   [-21, -15, -10, -6, -3, -1, 0, 0, 0],
   [15, 10, 6, 3, 1, 0, 0, 1, 3],
   [-9, -5, -2, 0, 1, 1, 0, -2, -5],
   [1, 1, 1, 1, 1, 1, 1, 1, 1]]

def c9_r3_Ui : List (List Int) :=
  [[-1, 0, 0, 0, 0, 0, 0, 0, 0],
   [3, -1, 0, 0, 0, 0, 0, 0, 0],
   [-3, 3, -1, 0, 0, 0, 0, 0, 0],
   [1, -3, 3, -1, 0, 0, 0, 0, 0],
   [0, 1, -3, 3, -1, 0, 0, 0, 0],
   [0, 0, 1, -3, 3, -1, 0, 0, 0],
   [0, 0, 0, 1, -3, 3, 3, 2, 1],
   [0, 0, 0, 0, 1, -3, -5, -3, 0],
   [0, 0, 0, 0, 0, 1, 2, 1, 0]]

def c9_r3_V : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, 1, 0, 0, 0, 0, 3, 1, 1],
   [0, 0, 1, 0, 0, 0, 6, 3, 1],
   [0, 0, 0, 1, 0, 0, 10, 6, 1],
   [0, 0, 0, 0, 1, 0, 15, 10, 1],
   [0, 0, 0, 0, 0, 1, 21, 15, 1],
   [0, 0, 0, 0, 0, 0, 1, 3, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1]]

def c9_r3_Vi : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, -1, 3, -3],
   [0, 1, 0, 0, 0, 0, -3, 8, -6],
   [0, 0, 1, 0, 0, 0, -6, 15, -10],
   [0, 0, 0, 1, 0, 0, -10, 24, -15],
   [0, 0, 0, 0, 1, 0, -15, 35, -21],
   [0, 0, 0, 0, 0, 1, -21, 48, -28],
   [0, 0, 0, 0, 0, 0, 1, -3, 2],
   [0, 0, 0, 0, 0, 0, 0, 1, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1]]

def c9_r4_U : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 1, 0, 0, 0, 0, 0, 0, 0],
   [10, 4, 1, 0, 0, 0, 0, 0, 0],
   [20, 10, 4, 1, 0, 0, 0, 0, 0],
   [35, 20, 10, 4, 1, 0, 0, 0, 0],
   [35, 32, 25, 16, 7, 0, -3, 0, 11],
   [-10, -6, -3, -1, 0, 0, -1, -3, -6],
   [20, 28, 27, 20, 10, 0, -7, -8, 0],
   [1, 1, 1, 1, 1, 1, 1, 1, 1]]

def c9_r4_Ui : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
   [-4, 1, 0, 0, 0, 0, 0, 0, 0],
   [6, -4, 1, 0, 0, 0, 0, 0, 0],
   [-4, 6, -4, 1, 0, 0, 0, 0, 0],
   [1, -4, 6, -4, 1, 0, 0, 0, 0],
   [0, 1, -4, 6, -4, 19, 35, -13, 1],
   [0, 0, 1, -4, 6, -48, -88, 33, 0],
   [0, 0, 0, 1, -4, 42, 77, -29, 0],
   [0, 0, 0, 0, 1, -13, -24, 9, 0]]

def c9_r4_V : List (List Int) :=
  [[1, 0, 0, 0, 0, -1, -3, 9, 1],
   [0, 1, 0, 0, 0, -4, -18, 28, 1],
   [0, 0, 1, 0, 0, -10, -50, 65, 1],
   [0, 0, 0, 1, 0, -20, -105, 126, 1],
   [0, 0, 0, 0, 1, -35, -189, 217, 1],
   [0, 0, 0, 0, 0, 1, 7, -7, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 1, 2, 1]]

def c9_r4_Vi : List (List Int) :=
  [[1, 0, 0, 0, 0, 1, -4, 6, -4],
   [0, 1, 0, 0, 0, 4, -15, 20, -10],
   [0, 0, 1, 0, 0, 10, -36, 45, -20],
   [0, 0, 0, 1, 0, 20, -70, 84, -35],
   [0, 0, 0, 0, 1, 35, -120, 140, -56],
   [0, 0, 0, 0, 0, 1, -15, 21, -7],
   [0, 0, 0, 0, 0, 0, 1, -2, 1],
   [0, 0, 0, 0, 0, 0, -1, 1, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0]]

/-- Exact integer unimodular Smith normal form certificates for `Delta_N^r = (T - I)^r`
    on `Z[C_4]`, `Z[C_8]`, and `Z[C_9]`:
    - `C_4, r = 2`: `[1, 1, 4, 0]` (top factor `2^2`, gluing jump `+1` over unglued `2^1`).
    - `C_8, r = 2`: `[1, 1, 1, 1, 1, 1, 8, 0]` (top factor `2^3`, gluing jump `+2` over unglued `2^1`).
    - `C_8, r = 3`: `[1, 1, 1, 1, 1, 4, 16, 0]` (`sum v_2 = 6 = (3 - 1) * 3`).
    - `C_8, r = 4`: `[1, 1, 1, 1, 4, 4, 32, 0]` (`sum v_2 = 9 = (4 - 1) * 3`).
    - `C_9, r = 2`: `[1, 1, 1, 1, 1, 1, 1, 9, 0]` (top factor `3^2`, gluing jump `+1` over unglued `3^1`).
    - `C_9, r = 3`: `[1, 1, 1, 1, 1, 1, 9, 9, 0]` (`sum v_3 = 4 = (3 - 1) * 2`).
    - `C_9, r = 4`: `[1, 1, 1, 1, 1, 3, 9, 27, 0]` (top factor `3^3 = 27`, `sum v_3 = 6 = (4 - 1) * 2`). -/
theorem rim_milnor_cyclotomic_gluing_snf_certs :
    checkSnfCert 4 2 c4_r2_U c4_r2_Ui c4_r2_V c4_r2_Vi [1, 1, 4, 0] = true ∧
    checkSnfCert 8 2 c8_r2_U c8_r2_Ui c8_r2_V c8_r2_Vi [1, 1, 1, 1, 1, 1, 8, 0] = true ∧
    checkSnfCert 8 3 c8_r3_U c8_r3_Ui c8_r3_V c8_r3_Vi [1, 1, 1, 1, 1, 4, 16, 0] = true ∧
    checkSnfCert 8 4 c8_r4_U c8_r4_Ui c8_r4_V c8_r4_Vi [1, 1, 1, 1, 4, 4, 32, 0] = true ∧
    checkSnfCert 9 2 c9_r2_U c9_r2_Ui c9_r2_V c9_r2_Vi [1, 1, 1, 1, 1, 1, 1, 9, 0] = true ∧
    checkSnfCert 9 3 c9_r3_U c9_r3_Ui c9_r3_V c9_r3_Vi [1, 1, 1, 1, 1, 1, 9, 9, 0] = true ∧
    checkSnfCert 9 4 c9_r4_U c9_r4_Ui c9_r4_V c9_r4_Vi [1, 1, 1, 1, 1, 3, 9, 27, 0] = true := by
  decide

/-- Cross-seam bridge linking Rim-Milnor cyclotomic gluing SNF jumps directly to
    `S5HermitianUnitCerts`:
    (1) At `r = 2`, the `C_4` top invariant factor is `4 = 2^2` (`d_2 = 2`, where
        `s5_w_extension_k3_witt_switch_bridge` certifies `S_3(m^3) <= im(Q_3)` for every odd
        `2*m + 1`), while `C_8` jumps by the Rim-Milnor gluing surplus `+2` over unglued `2^1`
        to `8 = 2^3` (`d_2 = 3`, switching `S_3_bar` ON with exact cyclic order-4 kernel `2*t^2`).
    (2) On `C_9` at `r = 4`, the top factor `27 = 3^3` matches the universal `27 | D` floor
        (`sl2f3_v3_floor_universal`) and tight witness `D(M_min) = -(2^8 * 3^3)`
        (`tight_simultaneous_floor_witness_min_both`), while `8 * 32 = 256 = 2^8` matches the
        universal `256 | D` Brauer floor (`sl2f3_brauer_v2_floor_universal`). -/
theorem rim_milnor_gluing_k3_witt_switch_and_brauer_bridge (m : Int) :
    -- (1) SNF certificates for C_4 (top 4 = 2^2), C_8 (top 8 = 2^3, 32 = 2^5), C_9 (top 27 = 3^3)
    (checkSnfCert 4 2 c4_r2_U c4_r2_Ui c4_r2_V c4_r2_Vi [1, 1, 4, 0] = true ∧
     checkSnfCert 8 2 c8_r2_U c8_r2_Ui c8_r2_V c8_r2_Vi [1, 1, 1, 1, 1, 1, 8, 0] = true ∧
     checkSnfCert 9 4 c9_r4_U c9_r4_Ui c9_r4_V c9_r4_Vi [1, 1, 1, 1, 1, 3, 9, 27, 0] = true) ∧
    -- (2) C_4 top factor 4 = 2^2 (d_2 = 2 OFF) vs C_8 top factor 8 = 2^3 (d_2 = 3 ON) Witt switch
    (let u2 := 2 * m + 1
     (4 * 2 = 8 ∧ (2 * u2) * 2 + 4 * (-u2) = 0 ∧ u2 * 2 + (2 * u2) * (-u2) + 4 * (u2 * m) = 0) ∧
     (∀ x0 x1 x2 : Int, 8 * x0 = 0 → 14 * x0 + 8 * x1 = 2 → 7 * x0 + 14 * x1 + 8 * x2 = 1 → False) ∧
     (∀ x0 x1 x2 : Int, (2 : Int) ^ 3 * x0 = 0 → 7 * x0 + (2 : Int) ^ 3 * x1 = 0 →
       7 * x1 + (2 : Int) ^ 3 * x2 = (2 : Int) ^ (3 - 1) → False)) ∧
    -- (3) Exact divisibility match to universal Brauer/v_3 floors and tight M_min witness
    ((8 : Int) * 32 = 2 ^ 8 ∧ (27 : Int) = 3 ^ 3 ∧
     (-(2 ^ 8 * 3 ^ 3 : Int) % (8 * 32) = 0) ∧
     (-(2 ^ 8 * 3 ^ 3 : Int) % 27 = 0)) ∧
    -- (4) Tight M_min witness from S5HermitianUnitCerts attains both floors simultaneously
    ((-6 : Int) * ((-3) * (-3)) * (2 * 2 * 2) * (1 * 1 * 1 * 1) * ((-2) * (-2) * (-2) * (-2)) =
      -(2 ^ 8 * 3 ^ 3 : Int)) := by
  have hsnf := rim_milnor_cyclotomic_gluing_snf_certs
  have hk3 := BareDefinition.S5HermitianUnitCerts.s5_w_extension_k3_witt_switch_bridge m
  have hmin := BareDefinition.S5HermitianUnitCerts.tight_simultaneous_floor_witness_min_both
  exact ⟨⟨hsnf.1, hsnf.2.1, hsnf.2.2.2.2.2.2⟩,
         ⟨hk3.1.1, hk3.2.1, hk3.2.2.2⟩,
         by decide,
         hmin.2⟩

end BareDefinition.CyclotomicGluing
