/-
  Explorations/S3SeamCerts.lean

  Pure-Init Lean 4 (v4.36.0, zero Mathlib, no proof holes or custom axioms)
  certificates for the prismatic delta-ring cyclic-current seam, nested-cycle
  rational period quantization, canonical flat-vacua marginal incompatibility,
  and non-abelian exterior-power sign amplification:

  1. Prismatic delta-ideal property of (q^p - 1) versus distinguished
     cyclotomic quotient ([p]_q), ordered cyclic traversal currents before
     endpoint collapse, and exact W_2(F_p) path concatenation and composition
     laws (p = 2, 3, 5) with integral Frobenius-lift augmentation.
  2. Parity-trap separation at p = 2, untwisted abc non-additivity versus
     twisted cocycle vanishing, exact k = 2 and k = 6 augmented graph-Gram
     determinant costs, and centered S_3-equivariant traversal on C_3.
  3. Universal nested-cycle rational period compatibility and residue sieve,
     exact fractional-period quantization p'_3 = 20/3 + 8*m_3 with constant
     2-adic valuation and unbounded height, and incompatible-period emptiness.
  4. Levelwise flat-constant-vacua marginal incompatibility on pruned trees,
     and the SL_2(F_3) exterior-power negative control (-1 -> -4) plus
     group-averaging rank collapse on Hom (2 -> 0).
-/

namespace BareDefinition.S3SeamCerts

/-! ### Helper algebraic lemmas (pure Init, zero Classical.choice) -/

private theorem int_ring_cancel (a b : Int) (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (fun z => z + b) h
  rw [Int.sub_add_cancel, Int.zero_add] at h1
  exact h1

private theorem int_add_cancel_mid (a b : Int) : a + (b + -a) = b := by
  rw [Int.add_comm b (-a), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]

/-! ### Section 1: Prismatic delta-ideal, ordered cyclic current, and W_2(F_p) -/

/-- Over `Z[q]` with Frobenius lift `phi(q) = q^2`, `(q^2 - 1)` is an exact
    `delta_2`-ideal: `phi(q^2 - 1) - (q^2 - 1)^2 = 2 * (q^2 - 1)`. -/
theorem delta_ideal_q2_minus_1 (x : Int) :
    ((x * x) * (x * x) - 1) - (x * x - 1) * (x * x - 1) = 2 * (x * x - 1) := by
  have hmul : ∀ u : Int, (u * u - 1) - (u - 1) * (u - 1) = 2 * (u - 1) := by
    intro u
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    simp only [Int.mul_one, Int.one_mul, Int.two_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have h1 : u * u + -1 + (-(u * u) + u + (u + -1)) =
        (u * u + -(u * u)) + (u + -1 + (u + -1)) := by ac_rfl
    rw [h1, Int.add_right_neg, Int.zero_add]
  exact hmul (x * x)

/-- Over `Z[q]` with Frobenius lift `phi(q) = q^3`, `(q^3 - 1)` is an exact
    `delta_3`-ideal: `phi(q^3 - 1) - (q^3 - 1)^3 = 3 * q^3 * (q^3 - 1)`. -/
theorem delta_ideal_q3_minus_1 (x : Int) :
    let u := x * x * x
    (u * u * u - 1) - (u - 1) * (u - 1) * (u - 1) = 3 * u * (u - 1) := by
  dsimp only
  generalize x * x * x = u
  have h1 : (u - 1) * (u - 1) = u * u + -(2 * u) + 1 := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_one, Int.one_mul, Int.two_mul]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    ac_rfl
  have h2 : (u - 1) * (u - 1) * (u - 1) = u * u * u + -(3 * (u * u)) + 3 * u + -1 := by
    rw [h1, Int.mul_sub, Int.mul_one]
    simp only [Int.add_mul, Int.one_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have c21 : -(2 * u * u) + -(u * u) = -(3 * (u * u)) := by
      rw [Int.mul_assoc 2 u u, ← Int.neg_add]
      conv => lhs; arg 1; arg 2; rw [← Int.one_mul (u * u)]
      rw [← Int.add_mul]
      rfl
    have c12 : u + 2 * u = 3 * u := by
      conv => lhs; arg 1; rw [← Int.one_mul u]
      rw [← Int.add_mul]
      rfl
    have hr : u * u * u + -(2 * u * u) + u + (-(u * u) + 2 * u + -1) =
        u * u * u + (-(2 * u * u) + -(u * u)) + (u + 2 * u) + -1 := by ac_rfl
    rw [hr, c21, c12]
  rw [h2, Int.mul_sub, Int.mul_one, Int.mul_assoc 3 u u]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have hr : u * u * u + -1 + (-(u * u * u) + 3 * (u * u) + -(3 * u) + 1) =
      (u * u * u + -(u * u * u)) + (-1 + 1) + (3 * (u * u) + -(3 * u)) := by ac_rfl
  rw [hr, Int.add_right_neg, Int.add_left_neg, Int.zero_add, Int.zero_add]

/-- The cyclotomic quotient `([p]_q)` is NOT a `delta_p`-ideal for `p = 2, 3`:
    `delta_2(1 + x) = 1 - (1 + x)` and `delta_3(1 + x + x^2) = 1 - (1 + x^2 + x^3)(1 + x + x^2)`,
    so `delta_p([p]_x) = 1 mod [p]_x` (the distinguished prism unit condition). -/
theorem delta_cyclotomic_distinguished_p2_p3 (x : Int) :
    ((1 + x * x) - (1 + x) * (1 + x) = 2 * (1 - (1 + x))) ∧
    ((1 + x * x * x + x * x * x * x * x * x) - (1 + x + x * x) * (1 + x + x * x) * (1 + x + x * x) =
      3 * (1 - (1 + x * x + x * x * x) * (1 + x + x * x))) := by
  constructor
  · simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.two_mul, Int.sub_eq_add_neg, Int.neg_add]
    have hL : 1 + x * x + (-1 + -x + (-x + -(x * x))) = (1 + -1) + (x * x + -(x * x)) + (-x + -x) := by ac_rfl
    have hR : (2 : Int) + (-1 + -1 + (-x + -x)) = (1 + -1) + (1 + -1) + (-x + -x) := by
      rw [show (2 : Int) = 1 + 1 from rfl]; ac_rfl
    rw [hL, hR, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
  · -- Collect terms by power of x using Int.add_mul (no coefficient explosion)
    let x2 := x * x
    let x3 := x2 * x
    let x4 := x3 * x
    let x5 := x4 * x
    let x6 := x5 * x
    have hpow : x * x * x * x * x * x = x6 := rfl
    have h12 : ∀ a b c : Int, a * c + b * c = (a + b) * c := fun a b c => (Int.add_mul a b c).symm
    have hsq : (1 + x + x2) * (1 + x + x2) = 1 + 2 * x + 3 * x2 + 2 * x3 + x4 := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
      have hx2 : x * x = x2 := rfl
      have hx3a : x * x2 = x3 := by rw [Int.mul_comm x x2]
      have hx3b : x2 * x = x3 := rfl
      have hx4 : x2 * x2 = x4 := by dsimp only [x4, x3, x2]; ac_rfl
      rw [hx2, hx3a, hx3b, hx4]
      have hre : 1 + x + x2 + (x + x2 + x3) + (x2 + x3 + x4) =
          1 + (x + x) + (x2 + x2 + x2) + (x3 + x3) + x4 := by ac_rfl
      rw [hre]
      have c2 : ∀ z : Int, z + z = 2 * z := fun z => (Int.two_mul z).symm
      have c3 : ∀ z : Int, z + z + z = 3 * z := fun z => by
        rw [c2 z]; conv => lhs; arg 2; rw [← Int.one_mul z]
        rw [h12]; rfl
      rw [c2 x, c3 x2, c2 x3]
    have hcube : (1 + x + x2) * (1 + x + x2) * (1 + x + x2) =
        1 + 3 * x + 6 * x2 + 7 * x3 + 6 * x4 + 3 * x5 + x6 := by
      rw [hsq]
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
      have hx2 : x * x = x2 := rfl
      have m1 : 2 * x * x = 2 * x2 := by rw [Int.mul_assoc]
      have m2 : 3 * x2 * x = 3 * x3 := by rw [Int.mul_assoc]
      have m3 : 2 * x3 * x = 2 * x4 := by rw [Int.mul_assoc]
      have m4 : x4 * x = x5 := rfl
      have m5 : 2 * x * x2 = 2 * x3 := by rw [Int.mul_assoc, Int.mul_comm x x2]
      have m6 : 3 * x2 * x2 = 3 * x4 := by rw [Int.mul_assoc]; dsimp only [x4, x3, x2]; ac_rfl
      have m7 : 2 * x3 * x2 = 2 * x5 := by rw [Int.mul_assoc]; dsimp only [x5, x4, x3, x2]; ac_rfl
      have m8 : x4 * x2 = x6 := by dsimp only [x6, x5, x4, x3, x2]; ac_rfl
      rw [m1, m2, m3, m4, m5, m6, m7, m8]
      have hre : 1 + 2 * x + 3 * x2 + 2 * x3 + x4 + (x + 2 * x2 + 3 * x3 + 2 * x4 + x5) +
          (x2 + 2 * x3 + 3 * x4 + 2 * x5 + x6) =
          1 + (2 * x + 1 * x) + (3 * x2 + 2 * x2 + 1 * x2) +
          (2 * x3 + 3 * x3 + 2 * x3) + (1 * x4 + 2 * x4 + 3 * x4) +
          (1 * x5 + 2 * x5) + x6 := by
        simp only [Int.one_mul]; ac_rfl
      rw [hre]
      simp only [h12]
      rfl
    have hrhs : (1 + x2 + x3) * (1 + x + x2) =
        1 + x + 2 * x2 + 2 * x3 + 2 * x4 + x5 := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
      have hx3a : x2 * x = x3 := rfl
      have hx4a : x3 * x = x4 := rfl
      have hx4b : x2 * x2 = x4 := by dsimp only [x4, x3, x2]; ac_rfl
      have hx5a : x3 * x2 = x5 := by dsimp only [x5, x4, x3, x2]; ac_rfl
      rw [hx3a, hx4a, hx4b, hx5a]
      have hre : 1 + x2 + x3 + (x + x3 + x4) + (x2 + x4 + x5) =
          1 + x + (x2 + x2) + (x3 + x3) + (x4 + x4) + x5 := by ac_rfl
      rw [hre]
      simp only [← Int.two_mul]
    change (1 + x3 + x6) - (1 + x + x2) * (1 + x + x2) * (1 + x + x2) =
      3 * (1 - (1 + x2 + x3) * (1 + x + x2))
    rw [hcube, hrhs]
    have h7 : 7 * x3 = x3 + 6 * x3 := by
      conv => rhs; arg 1; rw [← Int.one_mul x3]
      rw [h12]; rfl
    rw [h7]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.mul_add, Int.mul_neg, Int.mul_one, ← Int.mul_assoc]
    have hL : 1 + x3 + x6 + (-1 + -(3 * x) + -(6 * x2) + (-x3 + -(6 * x3)) + -(6 * x4) + -(3 * x5) + -x6) =
        (1 + -1) + (x3 + -x3) + (x6 + -x6) + (-(3 * x) + -(6 * x2) + -(6 * x3) + -(6 * x4) + -(3 * x5)) := by ac_rfl
    have hR : 3 + (-3 + -(3 * x) + -(3 * 2 * x2) + -(3 * 2 * x3) + -(3 * 2 * x4) + -(3 * x5)) =
        (3 + -3) + (-(3 * x) + -(6 * x2) + -(6 * x3) + -(6 * x4) + -(3 * x5)) := by
      have c6 : (3 : Int) * 2 = 6 := rfl
      rw [c6]; ac_rfl
    rw [hL, hR, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg]
    simp only [Int.zero_add]

/-! #### Ordered cyclic traversal current on `Z[C_p]` and `F_p[C_p]` -/

def cycChain (p : Nat) (n : Int) : List Int :=
  let w := n.ediv (p : Int)
  let r := (n.emod (p : Int)).toNat
  (List.range p).map fun i => if i < r then w + 1 else w

def cycRot (xs : List Int) (s : Int) : List Int :=
  let k := xs.length
  if k = 0 then []
  else
    let shift := ((s.emod (k : Int)).toNat) % k
    (List.range k).map fun i => xs.getD ((i + k - shift) % k) 0

def cycMod (p : Nat) (xs : List Int) : List Nat :=
  xs.map fun c => (c.emod (p : Int)).toNat

def cycConvMod (p : Nat) (x y : List Nat) : List Nat :=
  (List.range p).map fun k =>
    let s := (List.range p).foldl (fun acc i => acc + x.getD i 0 * y.getD ((k + p - i) % p) 0) 0
    s % p

def cycConcatMod (p : Nat) (x y : List Nat) : List Nat :=
  let c := cycConvMod p x y
  (List.range p).map fun k =>
    (x.getD k 0 + y.getD k 0 + c.getD ((k + p - 1) % p) 0 + p - (c.getD k 0 % p)) % p

def cycComposeMod (p : Nat) (x y : List Nat) : List Nat :=
  let a := x.foldl (· + ·) 0 % p
  (List.range p).map fun k =>
    let s := (List.range p).foldl (fun acc j =>
      let idx := (k + p * p - (a * j) % p) % p
      acc + y.getD j 0 * x.getD idx 0) 0
    s % p

def wittDigitsMod (p : Nat) (x : List Nat) : Nat × Nat :=
  let a := x.foldl (· + ·) 0 % p
  let top := x.getD (p - 1) 0
  let fermat := (a ^ p - a) / p
  let b := (top + p * p - (fermat % p)) % p
  (a, b)

def wittAddMod (p : Nat) (u v : Nat × Nat) : Nat × Nat :=
  let (a, b) := u
  let (c, d) := v
  let carryNum : Int := ((a : Int) ^ p + (c : Int) ^ p - ((a + c : Int) ^ p))
  let carry : Int := carryNum.ediv (p : Int)
  ((a + c) % p, (((b + d : Int) + carry).emod (p : Int)).toNat)

def wittMulMod (p : Nat) (u v : Nat × Nat) : Nat × Nat :=
  let (a, b) := u
  let (c, d) := v
  ((a * c) % p, (a * d + c * b) % p)

def cycConvInt (p : Nat) (x y : List Int) : List Int :=
  (List.range p).map fun k =>
    (List.range p).foldl (fun acc i => acc + x.getD i 0 * y.getD ((k + p - i) % p) 0) 0

def cycPowInt (p : Nat) (x : List Int) : Nat → List Int
  | 0 => cycChain p 1
  | k + 1 => cycConvInt p x (cycPowInt p x k)

def checkWardRange (p : Nat) : Bool :=
  let m : Int := (p * p : Nat)
  let e0 := cycChain p 1
  (List.range (2 * p * p + 1)).all fun idx =>
    let n : Int := (idx : Int) - m
    let x := cycChain p n
    let lhs := (List.range p).map fun k => (cycRot x 1).getD k 0 - x.getD k 0
    let rhs := (List.range p).map fun k => (cycRot e0 n).getD k 0 - e0.getD k 0
    lhs == rhs

/-- Ward boundary `(q - 1) J_p(n) = q^n - 1` holds on `Z[C_p]` across `[-p^2, p^2]`
    for `p = 2, 3, 5`, while endpoint collapse `q^p - 1 = 0` forgets winding
    (`J_p(p) = N_p != J_p(0)`). -/
theorem cyclic_current_ward_boundary_p2_p3_p5 :
    checkWardRange 2 = true ∧
    checkWardRange 3 = true ∧
    checkWardRange 5 = true ∧
    cycChain 2 2 = [1, 1] ∧ cycChain 2 2 ≠ cycChain 2 0 ∧
    cycChain 3 3 = [1, 1, 1] ∧ cycChain 3 3 ≠ cycChain 3 0 ∧
    cycChain 5 5 = [1, 1, 1, 1, 1] ∧ cycChain 5 5 ≠ cycChain 5 0 := by
  decide

def distinctCount [BEq α] (xs : List α) : Nat :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).length

def cycloProjMod (p : Nat) (x : List Nat) : List Nat :=
  let top := x.getD (p - 1) 0
  (List.range (p - 1)).map fun i => (x.getD i 0 + p - top) % p

/-- Mod `p`, the unsplit cyclic current `J_p(n) mod p` takes `p^2` distinct values
    on `{0, ..., p^2 - 1}`, whereas specializing modulo the cyclotomic polynomial
    `[p]_q = (1, ..., 1)` collapses the period from `p^2` down to `p`. -/
theorem cyclotomic_specialization_collapses_period_p2_p3_p5 :
    distinctCount ((List.range 4).map fun (n : Nat) => cycMod 2 (cycChain 2 (n : Int))) = 4 ∧
    distinctCount ((List.range 4).map fun (n : Nat) => cycloProjMod 2 (cycMod 2 (cycChain 2 (n : Int)))) = 2 ∧
    distinctCount ((List.range 9).map fun (n : Nat) => cycMod 3 (cycChain 3 (n : Int))) = 9 ∧
    distinctCount ((List.range 9).map fun (n : Nat) => cycloProjMod 3 (cycMod 3 (cycChain 3 (n : Int)))) = 3 ∧
    distinctCount ((List.range 25).map fun (n : Nat) => cycMod 5 (cycChain 5 (n : Int))) = 25 ∧
    distinctCount ((List.range 25).map fun (n : Nat) => cycloProjMod 5 (cycMod 5 (cycChain 5 (n : Int)))) = 5 := by
  decide

def checkW2PathLaws (p : Nat) : Bool :=
  let m := p * p
  (List.range m).all fun n =>
    (List.range m).all fun r =>
      let x := cycMod p (cycChain p (n : Int))
      let y := cycMod p (cycChain p (r : Int))
      let ux := wittDigitsMod p x
      let uy := wittDigitsMod p y
      let pl := cycConcatMod p x y
      let tm := cycComposeMod p x y
      pl == cycMod p (cycChain p ((n + r : Nat) : Int)) &&
      wittDigitsMod p pl == wittAddMod p ux uy &&
      tm == cycMod p (cycChain p ((n * r : Nat) : Int)) &&
      wittDigitsMod p tm == wittMulMod p ux uy

/-- All `16` ordered pairs `(n, r) in {0..3}^2`: path concatenation and composition
    on `F_2[C_2]` recover exact `W_2(F_2)` addition and multiplication. -/
theorem witt_w2_path_laws_p2 : checkW2PathLaws 2 = true := by
  decide

/-- All `81` ordered pairs `(n, r) in {0..8}^2`: path concatenation and composition
    on `F_3[C_3]` recover exact `W_2(F_3)` addition and multiplication. -/
theorem witt_w2_path_laws_p3 : checkW2PathLaws 3 = true := by
  decide

/-- All `625` ordered pairs `(n, r) in {0..24}^2`: path concatenation and composition
    on `F_5[C_5]` recover exact `W_2(F_5)` addition and multiplication. -/
theorem witt_w2_path_laws_p5 : checkW2PathLaws 5 = true := by
  decide

def checkIntegralDeltaLattice (p : Nat) : Bool :=
  let m : Int := (p * p : Nat)
  let e0 := cycChain p 1
  (List.range (2 * p * p + 1)).all fun idx =>
    let n : Int := (idx : Int) - m
    let x := cycChain p n
    let xp := cycPowInt p x p
    let diff := (List.range p).map fun k => n * e0.getD k 0 - xp.getD k 0
    let divOk := diff.all fun z => z.emod (p : Int) == 0
    let aug := (diff.foldl (· + ·) 0).ediv (p : Int)
    let want := (n - n ^ p).ediv (p : Int)
    divOk && (aug == want)

/-- Integral Frobenius lift `phi(J_p(n)) = n * e_0` on `Z[C_p]` (`p = 2, 3`):
    `phi(J_p(n)) - J_p(n)^p` is entrywise divisible by `p`, with augmentation
    `(n - n^p) / p = -delta_p(n)`. -/
theorem integral_delta_lattice_lift_p2_p3 :
    checkIntegralDeltaLattice 2 = true ∧
    checkIntegralDeltaLattice 3 = true := by
  decide

/-! ### Section 2: Parity-trap separation, cocycle defect, and graph-Gram cost -/

def v2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n > 0 && n % 2 == 0 then 1 + v2Fuel f (n / 2) else 0

def v2Nat (n : Nat) : Nat := v2Fuel n n

/-- At `p = 2`, the uncollapsed currents `J_2(2) = (1,1)`, `J_2(8) = (4,4)`,
    `J_2(-6) = (-3,-3)` yield saturated image indices `(1, 4, 3)` with 2-adic
    orders `(0, 2, 0)`, cleanly separating `(1, 7, -8)` from `(1, -7, 6)`. -/
theorem p2_current_separates_parity_trap :
    cycChain 2 2 = [1, 1] ∧
    cycChain 2 8 = [4, 4] ∧
    cycChain 2 (-6) = [-3, -3] ∧
    v2Nat (2 / 2) = 0 ∧
    v2Nat (8 / 2) = 2 ∧
    v2Nat (6 / 2) = 0 := by
  decide

def listAdd (a b : List Int) : List Int :=
  (List.range a.length).map fun i => a.getD i 0 + b.getD i 0

/-- On `(2, 1, -3)`, `(1, 7, -8)`, and `(1, -7, 6)`, the untwisted sum
    `J_2(a) + J_2(b) + J_2(c)` does NOT vanish (cocycle defect `(1, -1)`),
    whereas the ordered twisted cocycle `J_2(a) + q^a J_2(b) + q^{a+b} J_2(c)`
    vanishes identically. -/
theorem abc_untwisted_defect_vs_twisted_cocycle :
    let defect := fun (a b c : Int) => listAdd (listAdd (cycChain 2 a) (cycChain 2 b)) (cycChain 2 c)
    let twisted := fun (a b c : Int) =>
      listAdd (listAdd (cycChain 2 a) (cycRot (cycChain 2 b) a)) (cycRot (cycChain 2 c) (a + b))
    defect 2 1 (-3) = [1, -1] ∧ twisted 2 1 (-3) = [0, 0] ∧
    defect 1 7 (-8) = [1, -1] ∧ twisted 1 7 (-8) = [0, 0] ∧
    defect 1 (-7) 6 = [1, -1] ∧ twisted 1 (-7) 6 = [0, 0] := by
  decide

/-- Universal `k = 2` augmented graph-Gram determinant `det(I_2 + M_2(n)^T M_2(n))`:
    equals `1 + n^2` for even `n = 2k` and `2 * (1 + n^2)` for odd `n = 2k + 1`. -/
theorem p2_graph_gram_exact_even_odd (k : Int) :
    (let n := 2 * k
     let diag := 1 + k * k + k * k
     let off := k * k + k * k
     diag * diag - off * off = 1 + n * n) ∧
    (let n := 2 * k + 1
     let c0 := k + 1
     let c1 := k
     let diag := 1 + c0 * c0 + c1 * c1
     let off := 2 * (c0 * c1)
     diag * diag - off * off = 2 * (1 + n * n)) := by
  constructor
  · dsimp only
    have hdiff : ∀ z : Int, (1 + z) * (1 + z) - z * z = 1 + 2 * z := by
      intro z
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.two_mul, Int.sub_eq_add_neg]
      have hre : 1 + z + (z + z * z) + -(z * z) = 1 + (z + z) + (z * z + -(z * z)) := by ac_rfl
      rw [hre, Int.add_right_neg, Int.add_zero]
    rw [Int.add_assoc 1 (k * k) (k * k), hdiff (k * k + k * k)]
    have h4 : 2 * (k * k + k * k) = (2 * k) * (2 * k) := by
      rw [Int.two_mul, Int.two_mul, Int.mul_add, Int.add_mul]
    rw [h4]
  · dsimp only
    have hsq : ∀ a b : Int,
        (1 + a * a + b * b) * (1 + a * a + b * b) - (2 * (a * b)) * (2 * (a * b)) =
        (1 + (a - b) * (a - b)) * (1 + (a + b) * (a + b)) := by
      intro a b
      have hfactor : ∀ u v : Int, u * u - v * v = (u - v) * (u + v) := by
        intro u v
        rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_comm v u]
        simp only [Int.sub_eq_add_neg]
        have hre : u * u + -(u * v) + (u * v + -(v * v)) =
            u * u + (-(u * v) + u * v) + -(v * v) := by ac_rfl
        rw [hre, Int.add_left_neg, Int.add_zero]
      rw [hfactor]
      have hL : 1 + a * a + b * b - 2 * (a * b) = 1 + (a - b) * (a - b) := by
        rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.two_mul, Int.mul_comm b a]
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
        ac_rfl
      have hR : 1 + a * a + b * b + 2 * (a * b) = 1 + (a + b) * (a + b) := by
        rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.two_mul, Int.mul_comm b a]
        ac_rfl
      rw [hL, hR]
    rw [hsq (k + 1) k]
    have hsub : (k + 1) - k = 1 := by
      rw [Int.add_comm k 1, Int.add_sub_cancel]
    have hadd : (k + 1) + k = 2 * k + 1 := by
      rw [Int.two_mul, Int.add_right_comm]
    rw [hsub, hadd, Int.one_mul]
    rfl

def graphGramMat (k : Nat) (n : Int) : List (List Int) :=
  let x := cycChain k n
  let rows := (List.range k).map fun (i : Nat) => cycRot x (i : Int)
  (List.range k).map fun i =>
    (List.range k).map fun j =>
      let dot := (List.range k).foldl (fun acc t =>
        acc + (rows.getD i []).getD t 0 * (rows.getD j []).getD t 0) 0
      if i == j then 1 + dot else dot

def detSmall : Nat → List (List Int) → Int
  | 0, _ => 1
  | 1, m => (m.getD 0 []).getD 0 0
  | s + 1, m =>
      match m with
      | [] => 1
      | r0 :: rest =>
          (List.range (s + 1)).foldl (fun acc j =>
            let c := r0.getD j 0
            if c == 0 then acc
            else
              let minor := rest.map fun row =>
                (row.take j) ++ (row.drop (j + 1))
              let term := c * detSmall s minor
              if j % 2 == 0 then acc + term else acc - term) 0

/-- On the common squarefree cycle `C_6` (`rad(2 * 1 * 3) = 6`), the augmented
    graph-Gram determinants for `(1, 2, -3)` are `(64, 320, 500)`, with product
    `10,240,000 = 102,400 * 100` (exponential `2^{k-d}` cost penalty over
    `prod (1 + n^2) = 100`). -/
theorem k6_graph_gram_penalty_witness :
    detSmall 6 (graphGramMat 6 1) = 64 ∧
    detSmall 6 (graphGramMat 6 2) = 320 ∧
    detSmall 6 (graphGramMat 6 (-3)) = 500 ∧
    64 * 320 * 500 = 102400 * ((1 + 1 * 1) * (1 + 2 * 2) * (1 + (-3) * (-3))) ∧
    64 ≥ (1 + 1) * 2 ^ 5 * 6 ^ 0 ∧
    320 ≥ (1 + 4) * 2 ^ 4 * 3 ^ 1 ∧
    500 ≥ (1 + 9) * 2 ^ 3 * 2 ^ 2 := by
  decide

def s3Perms : List (List Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def checkS3Centered : Bool :=
  (List.range 25).all fun idx =>
    let n : Int := (idx : Int) - 12
    let xc := cycRot (cycChain 3 n) (2 * (1 - n))
    let eps : Int := match (n.emod 3).toNat with | 0 => 0 | 1 => 1 | _ => -1
    let shapeOk := (xc.getD 1 0 == xc.getD 2 0) &&
                   (xc.getD 0 0 - xc.getD 1 0 == eps) &&
                   (xc.foldl (· + ·) 0 == n)
    let eqOk := s3Perms.all fun s =>
      (List.range 3).all fun i =>
        (List.range 3).all fun j =>
          (cycRot xc (i : Int)).getD j 0 == (cycRot xc ((s.getD i 0 : Nat) : Int)).getD (s.getD j 0) 0
    shapeOk && eqOk

/-- On `C_3`, the centered traversal current across `n in [-12, 12]` has an
    `S_3`-equivariant shift matrix matching the augmentation sign `n mod 3`. -/
theorem s3_centered_current_equivariance : checkS3Centered = true := by
  decide

/-! ### Section 3: Nested-cycle rational period matching and obstructions -/

/-- Universal nested-cycle compatibility law: if scaled flux `X = D * x` satisfies
    both `(c0 + x) / d1 - r1 / D = m` and `(c0 + x) / (q * d1) - r2 / D = m2`
    with `d1 != 0`, then `D * (m - q * m2) = q * r2 - r1`. -/
theorem nested_cycle_period_compatibility
    (D d1 q r1 r2 c0 X m m2 : Int) (hd1 : d1 ≠ 0)
    (h1 : D * c0 + X = d1 * r1 + D * d1 * m)
    (h2 : D * c0 + X = (q * d1) * r2 + D * (q * d1) * m2) :
    D * (m - q * m2) = q * r2 - r1 := by
  have heq : d1 * r1 + D * d1 * m = (q * d1) * r2 + D * (q * d1) * m2 := by
    rw [← h1, h2]
  have hfac : d1 * (D * (m - q * m2) - (q * r2 - r1)) = 0 := by
    have hL : d1 * (r1 + D * m) = d1 * r1 + D * d1 * m := by
      rw [Int.mul_add]; congr 1; ac_rfl
    have hR : d1 * (q * r2 + D * (q * m2)) = (q * d1) * r2 + D * (q * d1) * m2 := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    have hsub : d1 * (r1 + D * m) - d1 * (q * r2 + D * (q * m2)) = 0 := by
      rw [hL, hR, heq, Int.sub_self]
    have hpull : d1 * ((r1 + D * m) - (q * r2 + D * (q * m2))) = 0 := by
      rw [Int.mul_sub, hsub]
    have hrearr : (r1 + D * m) - (q * r2 + D * (q * m2)) =
        D * (m - q * m2) - (q * r2 - r1) := by
      rw [Int.mul_sub]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      ac_rfl
    rw [← hrearr]
    exact hpull
  have hzero : D * (m - q * m2) - (q * r2 - r1) = 0 := by
    cases Int.mul_eq_zero.mp hfac with
    | inl h => exact absurd h hd1
    | inr h => exact h
  exact int_ring_cancel _ _ hzero

/-- Exact fractional-period quantization for `(c0 = -8, d1 = 4, d2 = 8, theta1 = -1/3, theta2 = -1/6)`
    scaled by `D = 6`:
    (a) every `m3 : Int` with `X = 40 + 48 * m3` (`x = 20/3 + 8 * m3`) solves both cycles;
    (b) every odd `m = 2 * m3 + 1` fails the smaller cycle for all `m2 : Int`;
    (c) `3 * x = 20 + 24 * m3 = 4 * (5 + 6 * m3)` is always divisible by `4` and never by `8`
        (constant 2-adic valuation `2` across the unbounded family). -/
theorem torus_period_quantization_sieve (m3 : Int) :
    (let X := 40 + 48 * m3
     6 * (-8) + X = 4 * (-2) + 6 * 4 * (2 * m3) ∧
     6 * (-8) + X = 8 * (-1) + 6 * 8 * m3) ∧
    (∀ m2 : Int, (6 : Int) * ((2 * m3 + 1) - 2 * m2) ≠ 0) ∧
    ((20 + 24 * m3) % 4 = 0 ∧ (20 + 24 * m3) % 8 ≠ 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · have h1 : (6 : Int) * (-8) + (40 + 48 * m3) = -8 + 48 * m3 := by
      rw [← Int.add_assoc]; rfl
    have h2 : (4 : Int) * (-2) + 6 * 4 * (2 * m3) = -8 + 48 * m3 := by
      rw [show (4 : Int) * (-2) = -8 from rfl]
      rw [show (6 : Int) * 4 * (2 * m3) = (6 * 4 * 2) * m3 from by ac_rfl]
      rfl
    rw [h1, h2]
  · have h1 : (6 : Int) * (-8) + (40 + 48 * m3) = -8 + 48 * m3 := by
      rw [← Int.add_assoc]; rfl
    have h2 : (8 : Int) * (-1) + 6 * 8 * m3 = -8 + 48 * m3 := rfl
    rw [h1, h2]
  · intro m2 h0
    have hodd : (2 * m3 + 1) - 2 * m2 = 0 := by
      cases Int.mul_eq_zero.mp h0 with
      | inl h6 => exact absurd h6 (by decide)
      | inr hz => exact hz
    have hmod := congrArg (fun z : Int => z % 2) hodd
    have hre : (2 * m3 + 1) - 2 * m2 = 2 * (m3 - m2) + 1 := by
      rw [Int.mul_sub]
      simp only [Int.sub_eq_add_neg]
      ac_rfl
    rw [hre, Int.add_emod, Int.mul_emod_right] at hmod
    exact absurd hmod (by decide)
  · have h4 : 20 + 24 * m3 = 4 * (5 + 6 * m3) := by
      rw [Int.mul_add, ← Int.mul_assoc]; rfl
    rw [h4, Int.mul_emod_right]
  · intro h8
    have hre : 20 + 24 * m3 = 4 + 8 * (2 + 3 * m3) := by
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.add_assoc]; rfl
    rw [hre, Int.add_emod, Int.mul_emod_right] at h8
    exact absurd h8 (by decide)

/-- Incompatible rational periods (`theta1 = -1/3`, `theta2 = -1/4`, `q = 2`, `D = 12`):
    compatibility cocycle `q * r2 - r1 = -2` is not divisible by `12`, so NO
    integers `(m, m2)` exist solving both cycles. -/
theorem torus_incompatible_period_obstruction (m m2 : Int) :
    (12 : Int) * (m - 2 * m2) ≠ -2 := by
  intro h
  have hmod := congrArg (fun z : Int => z % 12) h
  rw [Int.mul_emod_right] at hmod
  exact absurd hmod (by decide)

/-! ### Section 4: Flat-vacua marginal incompatibility and SL_2(F_3) G3 negative control -/

def isPrefixNat : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefixNat as bs

/-- Canonical levelwise flat-constant vacua on the pruned binary prefix tree
    `L_1 = {[0], [1]}`, `L_2 = {[0,0], [0,1], [1,0]}`, `L_3 = {[0,0,0]}`: every
    level projector is idempotent (`|L| * (1/|L|)^2 = 1/|L|`) and the first
    transition is surjective, yet the first-bit masses `(1/2, 1/3, 0)` are
    pairwise distinct. -/
theorem flat_vacua_marginal_incompatibility :
    let l1 : List (List Nat) := [[0], [1]]
    let l2 : List (List Nat) := [[0, 0], [0, 1], [1, 0]]
    let l3 : List (List Nat) := [[0, 0, 0]]
    let n1 := l1.length
    let n2 := l2.length
    let n3 := l3.length
    n1 = 2 ∧ n2 = 3 ∧ n3 = 1 ∧
    (l1.all fun w => l2.any fun u => isPrefixNat w u) = true ∧
    let m1 := (l1.filter fun w => isPrefixNat [1] w).length
    let m2 := (l2.filter fun w => isPrefixNat [1] w).length
    let m3 := (l3.filter fun w => isPrefixNat [1] w).length
    m1 = 1 ∧ m2 = 1 ∧ m3 = 0 ∧
    m1 * n2 ≠ m2 * n1 ∧ m2 * n3 ≠ m3 * n2 ∧ m1 * n3 ≠ m3 * n1 := by
  decide

/-! #### Full 24-element binary tetrahedral group `SL_2(F_3)` (doubled Hurwitz quaternions) -/

abbrev Q4 := Int × Int × Int × Int

def qOne : Q4 := (2, 0, 0, 0)

def qMul (x y : Q4) : Q4 :=
  let (a, b, c, d) := x
  let (e, f, g, h) := y
  ((a * e - b * f - c * g - d * h) / 2,
   (a * f + b * e + c * h - d * g) / 2,
   (a * g - b * h + c * e + d * f) / 2,
   (a * h + b * g - c * f + d * e) / 2)

def q8List : List Q4 :=
  [(2, 0, 0, 0), (-2, 0, 0, 0),
   (0, 2, 0, 0), (0, -2, 0, 0),
   (0, 0, 2, 0), (0, 0, -2, 0),
   (0, 0, 0, 2), (0, 0, 0, -2)]

def halfSignList : List Q4 :=
  let s : List Int := [-1, 1]
  s.flatMap fun a => s.flatMap fun b => s.flatMap fun c => s.map fun d => (a, b, c, d)

def sl2f3List : List Q4 := q8List ++ halfSignList

def chiVal (g : Q4) : Int := g.1

def thetaVal (g : Q4) : Int :=
  if q8List.contains g then g.1 else -2 * g.1

/-- Newton symmetric polynomial `e_2(g) + e_4(g)` for rank-5 `W = 3 + rho`
    computed directly from power-sum traces `p_k = W(g^k)` on `SL_2(F_3)`. -/
def matterExtVal (rho : Q4 → Int) (g : Q4) : Int :=
  let w := fun x => 3 + rho x
  let g1 := g
  let g2 := qMul g1 g
  let g3 := qMul g2 g
  let g4 := qMul g3 g
  let p1 := w g1
  let p2 := w g2
  let p3 := w g3
  let p4 := w g4
  let e1 := p1
  let e2 := (e1 * p1 - p2) / 2
  let e3 := (e2 * p1 - e1 * p2 + p3) / 3
  let e4 := (e3 * p1 - e2 * p2 + e1 * p3 - p4) / 4
  e2 + e4

def innerSum (f h : Q4 → Int) (xs : List Q4) : Int :=
  xs.foldl (fun acc g => acc + f g * h g) 0

/-- `SL_2(F_3)` (`|G| = 24`) exterior-power negative control and averaging collapse:
    (a) `R_ch(3 + rho) = Lambda^2 + Lambda^4 = 7 + 4*rho` pointwise for `rho in {chi, Theta}`;
    (b) `<W_chi, chi> = +1 -> <R_ch(W_chi), chi> = +4`, while
        `<W_Theta, chi> = -1 -> <R_ch(W_Theta), chi> = -4` (4x amplification of virtual sign);
    (c) for genuine `A = chi` and `B = Theta + chi`, `<A, B>_{Q_8} = 2` (`16 / 8`),
        yet full `SL_2(F_3)` averaging kills `Hom` identically (`<A, B>_G = 0`). -/
theorem sl2f3_exterior_amplification_and_hom_kill :
    sl2f3List.length = 24 ∧
    (sl2f3List.all fun g => matterExtVal chiVal g == 7 + 4 * chiVal g) = true ∧
    (sl2f3List.all fun g => matterExtVal thetaVal g == 7 + 4 * thetaVal g) = true ∧
    innerSum (fun g => 3 + chiVal g) chiVal sl2f3List = 24 ∧
    innerSum (matterExtVal chiVal) chiVal sl2f3List = 96 ∧
    innerSum (fun g => 3 + thetaVal g) chiVal sl2f3List = -24 ∧
    innerSum (matterExtVal thetaVal) chiVal sl2f3List = -96 ∧
    innerSum chiVal (fun g => thetaVal g + chiVal g) q8List = 16 ∧
    innerSum chiVal (fun g => thetaVal g + chiVal g) sl2f3List = 0 := by
  decide

end BareDefinition.S3SeamCerts
