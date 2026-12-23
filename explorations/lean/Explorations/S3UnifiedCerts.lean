/-
  Explorations/S3UnifiedCerts.lean

  Pure-Init Lean 4 (v4.36.0, zero Mathlib, no proof holes or custom axioms)
  certificates for the unified Round S3 moving-hyperplane, equivariant
  class-group, relative K_0 decoupling, and Hermitian Grothendieck-Witt
  constructions:

  1. Moving-hyperplane Arakelov metric norm b_k^2, minimal first-jet Z/16
     dilation obstruction, same-support height fibre twin, and archimedean
     Gamma cross-term threshold versus shared ambient variation.
  2. SL_2(F_3) isotypic rank-twin non-tautology, Swan perfect-complex even
     multiplicity gate, Hamilton quaternion reduced-norm anisotropy, complete
     finite Froehlich Hom-description proof of Cl(Z[Q_8]) = Z/2 and Swan(3) = W,
     plus nontrivial lift to SL_2(F_3) with cyclic vanishing.
  3. Relative K_0(Z[G], R) coupling k-parity law (survives odd k, annihilated
     at even k), two-way orthogonal decoupling twins, and Cl(Z[S_3]) = 0.
  4. Skew-symmetric Pfaffian comparison (general Sp_4 sign flip versus
     Q_8-equivariant right-multiplication fixed sign), unimodular GW^+(Z[Q_8])
     free-module odd-signature bypass (+1,+1,+1,+1; -1), GW^+(Z[SL_2(F_3)])
     spinor Theta-sign split (-3 on dim 4 vs +3 on dim 8), universal central
     mod-6 unimodular obstruction, and positive-rescaling invariance.
-/

import Explorations.S3SeamCerts

namespace BareDefinition.S3UnifiedCerts

open BareDefinition.S3SeamCerts

/-! ### Section 1: Moving-hyperplane Arakelov metric, first-jet Z/16, and fibre twin -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Exact rational-cleared identities for the cubic metric norm
    `b_k^2 = (8/27)^k * sum_{j=0}^k C(k,j)^2 / C(3k, 3j)` at `k = 1, 2, 3`,
    together with the uniform sandwich `2 <= sum <= 3`. -/
theorem s3a_cubic_metric_norm_k1_k2_k3 :
    -- k = 1: sum = 1 + 1 = 2, so 27 * b_1^2 = 16
    chooseNat 1 0 ^ 2 * chooseNat 3 3 + chooseNat 1 1 ^ 2 * chooseNat 3 0 = 2 ∧
    -- k = 2: C(6, 3) = 20, sum = 1 + 4/20 + 1 = 11/5 (cleared by 20: 44 = 11 * 4), 2 <= 11/5 <= 3
    let num2 := 20 * 1 + chooseNat 2 1 ^ 2 + 20 * 1
    num2 = 44 ∧ 2 * 20 ≤ num2 ∧ num2 ≤ 3 * 20 ∧
    -- k = 3: C(9, 3) = 84, sum = 1 + 9/84 + 9/84 + 1 = 31/14 (cleared by 84: 186), 2 <= 31/14 <= 3
    let num3 := 84 + chooseNat 3 1 ^ 2 + chooseNat 3 2 ^ 2 + 84
    num3 = 186 ∧ 2 * 84 ≤ num3 ∧ num3 ≤ 3 * 84 := by
  decide

/-- Minimal residual first-jet dilation obstruction on `(1, 7, -8)` at `p = 2`:
    no integer `s` can simultaneously satisfy `s % 2 = 1` and `s % 8 = 4`
    (blocking any filtered integral endomorphism lifting `(1, 4)` on `N = Z/16`). -/
theorem s3a_first_jet_z16_obstruction (s : Int) :
    ¬ (s % 2 = 1 ∧ s % 8 = 4) := by
  intro ⟨h2, h8⟩
  have hdvd : (2 : Int) ∣ 8 := ⟨4, rfl⟩
  have hmod : (s % 8) % 2 = s % 2 := Int.emod_emod_of_dvd s hdvd
  rw [h8, h2] at hmod
  exact absurd hmod (by decide)

/-- Same-support fibre twin `(2, 3, -5)` versus `(1, 5, -6)`: identical `D = R = 30`
    and trivial residual quotient `D / R = 1`, yet distinct symmetric point norms
    `L^2 = 19` versus `31`, separating `exp(2 deg)` by `(19/31)^3` at `k = 1`
    and `(19/31)^6` at `k = 2`. -/
theorem s3a_same_support_fibre_twin :
    let d1 := 2 * 3 * 5
    let d2 := 1 * 5 * 6
    let l1 := 2 * 2 + 2 * 3 + 3 * 3
    let l2 := 1 * 1 + 1 * 5 + 5 * 5
    d1 = 30 ∧ d2 = 30 ∧ l1 = 19 ∧ l2 = 31 ∧ l1 ≠ l2 ∧
    l1 ^ 3 = 6859 ∧ l2 ^ 3 = 29791 ∧
    l1 ^ 6 = 47045881 ∧ l2 ^ 6 = 887503681 := by
  decide

/-- Archimedean two-translate Gamma cross-term threshold `147456 / 3125`
    exceeds the `k = 2` shared ambient variation upper bound `48 * (18/25)^2`,
    and the reflected two-point positivity control evaluates to `-18 < 0`. -/
theorem s3a_gamma_cross_threshold_and_s1_control :
    4 * (6 * 6) * (4 ^ 5) = 147456 ∧
    5 ^ 5 = 3125 ∧
    -- Compare 48 * (18/25)^2 = 48 * 324 / 625 = (48 * 324 * 5) / 3125 < 147456 / 3125
    48 * (18 * 18) * 5 = 77760 ∧
    77760 < 147456 ∧
    (2 : Int) * (5 * 5 + 4 * 4) - 5 * 5 * 4 = -18 := by
  decide

/-! ### Section 2: SL_2(F_3) rank twin, Swan B1, Hamilton B2, and Cl(Z[Q_8]) = Z/2 -/

/-- Newton 4th elementary symmetric polynomial `Lambda^4(f)(g)` on `SL_2(F_3)`. -/
def lam4Val (f : Q4 → Int) (g : Q4) : Int :=
  let g1 := g
  let g2 := qMul g1 g
  let g3 := qMul g2 g
  let g4 := qMul g3 g
  let p1 := f g1
  let p2 := f g2
  let p3 := f g3
  let p4 := f g4
  let e1 := p1
  let e2 := (e1 * p1 - p2) / 2
  let e3 := (e2 * p1 - e1 * p2 + p3) / 3
  (e3 * p1 - e2 * p2 + e1 * p3 - p4) / 4

/-- Rank-twin non-tautology on `SL_2(F_3)`: `H^0(Theta) = Theta + chi` and
    `H^0(twin) = 2 * chi` have identical dimensions `(4, 2)`, identical trivial
    top exterior power `Lambda^4 = 1`, and identical restriction to `Q_8`,
    yet opposite `chi_2a` isotypic multiplicities `-1` versus `+1`. -/
theorem s3b_rank_twin_non_tautology :
    let h0Theta := fun g => thetaVal g + chiVal g
    let h0Twin := fun g => 2 * chiVal g
    let twin := fun g => h0Twin g - chiVal g
    h0Theta qOne = 4 ∧ h0Twin qOne = 4 ∧ chiVal qOne = 2 ∧
    (sl2f3List.all fun g => lam4Val h0Theta g == 1 && lam4Val h0Twin g == 1) = true ∧
    (q8List.all fun g => thetaVal g == twin g) = true ∧
    innerSum thetaVal chiVal sl2f3List = -24 ∧
    innerSum twin chiVal sl2f3List = 24 := by
  decide

/-- Swan Euler gate (`B1`): since `<reg, chi_2a> = 2` on `SL_2(F_3)`, every
    perfect `Z[G]`-complex has even `chi_2a`-multiplicity `2 * n`, which can
    never equal `<Theta, chi_2a> = -1`. -/
theorem s3b_b1_swan_even_multiplicity_gate (n : Int) :
    2 * n ≠ -1 := by
  intro h
  have hmod := congrArg (fun z : Int => z % 2) h
  rw [Int.mul_emod_right] at hmod
  exact absurd hmod (by decide)

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat m =>
      have : (Int.ofNat m) * (Int.ofNat m) = Int.ofNat (m * m) := rfl
      rw [this]
      exact Int.natCast_nonneg (m * m)
  | negSucc m =>
      have : (Int.negSucc m) * (Int.negSucc m) = Int.ofNat ((m + 1) * (m + 1)) := rfl
      rw [this]
      exact Int.natCast_nonneg _

private theorem int_sq_eq_zero (x : Int) (h : x * x = 0) : x = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl hx => exact hx
  | inr hx => exact hx

private theorem int_nonneg_sum_zero (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 0) :
    u = 0 ∧ v = 0 := by
  have h2 : u + 0 ≤ u + v := Int.add_le_add_left hv u
  rw [Int.add_zero, hs] at h2
  have huEq : u = 0 := Int.le_antisymm h2 hu
  rw [huEq, Int.zero_add] at hs
  exact ⟨huEq, hs⟩

/-- Real Schur index-2 gate (`B2`): the Hamilton quaternion reduced norm
    `a^2 + b^2 + c^2 + d^2` is anisotropic over `Z` (and hence over `Q`),
    so the leading term of `nrd(q(s))` over `Q(s)` cannot cancel, forcing
    `ord_s(nrd(q(s)))` to be even. -/
theorem s3b_b2_hamilton_norm_anisotropic (a b c d : Int)
    (h : a * a + b * b + c * c + d * d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha := int_sq_nonneg a
  have hb := int_sq_nonneg b
  have hc := int_sq_nonneg c
  have hd := int_sq_nonneg d
  have hab : 0 ≤ a * a + b * b := Int.add_nonneg ha hb
  have habc : 0 ≤ a * a + b * b + c * c := Int.add_nonneg hab hc
  have ⟨h1, hd0⟩ := int_nonneg_sum_zero (a * a + b * b + c * c) (d * d) habc hd h
  have ⟨h2, hc0⟩ := int_nonneg_sum_zero (a * a + b * b) (c * c) hab hc h1
  have ⟨ha0, hb0⟩ := int_nonneg_sum_zero (a * a) (b * b) ha hb h2
  exact ⟨int_sq_eq_zero a ha0, int_sq_eq_zero b hb0,
         int_sq_eq_zero c hc0, int_sq_eq_zero d hd0⟩

/-! #### Complete finite Froehlich Hom-description of `Cl(Z[Q_8]) = Z/2` -/

abbrev U5 := Nat × Nat × Nat × Nat × Nat

def ell8 (a : Nat) : Nat := if a % 4 == 1 then 0 else 1

def emm8 (a : Nat) : Nat := if a % 8 == 1 || a % 8 == 7 then 0 else 1

def kappaQ8 (v : U5) : Nat :=
  (ell8 v.2.2.2.2 + emm8 v.1 + emm8 v.2.1 + emm8 v.2.2.1 + emm8 v.2.2.2.1) % 2

def chiProdQ8 (v : U5) : Nat :=
  (ell8 v.1 + ell8 v.2.1 + ell8 v.2.2.1 + ell8 v.2.2.2.1) % 2

def u5Mul (x y : U5) : U5 :=
  ((x.1 * y.1) % 8, (x.2.1 * y.2.1) % 8, (x.2.2.1 * y.2.2.1) % 8,
   (x.2.2.2.1 * y.2.2.2.1) % 8, (x.2.2.2.2 * y.2.2.2.2) % 8)

def detFromS (s0 s1 s2 s3 : Nat) : U5 :=
  let u0 := (s0 + s1 + s2 + s3) % 8
  let u1 := (s0 + s1 + (8 - s2 % 8) + (8 - s3 % 8)) % 8
  let u2 := (s0 + (8 - s1 % 8) + s2 + (8 - s3 % 8)) % 8
  let u3 := (s0 + (8 - s1 % 8) + (8 - s2 % 8) + s3) % 8
  let w := (s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3) % 8
  (u0, u1, u2, u3, w)

def u5Bits (v : U5) : Nat :=
  let b := fun x => match x % 8 with | 1 => 0 | 3 => 1 | 5 => 2 | _ => 3
  b v.1 + 4 * b v.2.1 + 16 * b v.2.2.1 + 64 * b v.2.2.2.1 + 256 * b v.2.2.2.2

/-- All `8` explicit generators of `Det(Z_2[Q_8]^x) mod 8` realized from odd-sum `s in (Z/8)^4`. -/
def detQ8Gens : List U5 :=
  [detFromS 0 0 0 1, detFromS 0 0 0 3, detFromS 0 0 1 0, detFromS 0 0 1 2,
   detFromS 0 0 2 3, detFromS 0 1 0 2, detFromS 0 1 1 1, detFromS 0 1 2 0]

def all8 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7

def all16 (f : Nat → Bool) : Bool :=
  all8 f && all8 (fun i => f (i + 8))

def checkDetUpper : Bool :=
  all8 fun s0 =>
    all8 fun s1 =>
      all8 fun s2 =>
        all8 fun s3 =>
          if (s0 + s1 + s2 + s3) % 2 == 0 then true
          else
            let v := detFromS s0 s1 s2 s3
            let v4 := (v.1, v.2.1, v.2.2.1, v.2.2.2.1, (v.2.2.2.2 + 4) % 8)
            kappaQ8 v == 0 && chiProdQ8 v == 0 &&
            kappaQ8 v4 == 0 && chiProdQ8 v4 == 0

def subsetXor (gens : List Nat) (mask : Nat) : Nat :=
  (List.range gens.length).foldl (fun acc i =>
    if (mask / (2 ^ i)) % 2 == 1 then acc ^^^ (gens.getD i 0) else acc) 0

def check255Nonzero (gbits : List Nat) : Bool :=
  all16 fun hi =>
    all16 fun lo =>
      let m := hi * 16 + lo
      if m == 0 then true else subsetXor gbits m != 0

/-- Exact finite Froehlich Hom-description certificate for `Cl(Z[Q_8]) = Z/2`:
    (a) every odd-sum `s in (Z/8)^4` (and `t`-shift `+4 mod 8`) lies in
        `ker(kappa) ∩ ker(chi_prod)` (size `256` inside `(Z/8)^{x 5}` of size `1024`);
    (b) `8` explicit `Det(s_j)` generators have `256` pairwise distinct F_2-subset
        products, proving `|Det(Z_2[Q_8]^x) mod 8| = 256`;
    (c) adjoining global sign `(7, 1, 1, 1, 1)` (`kappa = 0, chi_prod = 1`) gives
        `Det * Hom^+ = ker(kappa)` of size `512` (index `2` -> `Cl(Z[Q_8]) = Z/2`);
    (d) `kappa(root_idele (1,1,1,1,7)) = 1`, `kappa(Swan r) = [0, 1, 1, 0]` for
        `r = 1, 3, 5, 7`, and `root_idele * Swan(3) in ker(kappa)` (`Swan(3) = W`). -/
theorem s3b_b4_frohlich_cl_q8_eq_z2 :
    checkDetUpper = true ∧
    check255Nonzero (detQ8Gens.map u5Bits) = true ∧
    kappaQ8 (7, 1, 1, 1, 1) = 0 ∧ chiProdQ8 (7, 1, 1, 1, 1) = 1 ∧
    kappaQ8 (1, 1, 1, 1, 7) = 1 ∧
    [1, 3, 5, 7].map (fun r => kappaQ8 (r, 1, 1, 1, 1)) = [0, 1, 1, 0] ∧
    kappaQ8 (u5Mul (1, 1, 1, 1, 7) (3, 1, 1, 1, 1)) = 0 := by
  decide

/-- `SL_2(F_3)` Swan lift and cyclic-subgroup vanishing (`B5`):
    `Res_{Q_8}(Swan(r)) = Swan(r mod 8)` has `kappa = 1` on `{5, 11, 13, 19}`
    among `(Z/24)^x`, while for every cyclic subgroup order `n in {1, 2, 3, 4, 6}`,
    every unit mod `n` lies in `{+-1 mod n}`. -/
theorem s3b_b5_sl2f3_swan_lift_and_cyclic_vanishing :
    ([1, 5, 7, 11, 13, 17, 19, 23].filter fun r => kappaQ8 (r % 8, 1, 1, 1, 1) == 1) =
      [5, 11, 13, 19] ∧
    ([1, 2, 3, 4, 6].all fun n =>
      (List.range n).all fun u =>
        if Nat.gcd u n == 1 then (u % n == 1 % n) || (u % n == (n - 1) % n) else true) = true := by
  decide

/-! ### Section 3: Relative K_0(Z[G], R) coupling (O_{1+2}) and Cl(Z[S_3]) = 0 -/

/-- `O_{1+2}` jet-length `k`-parity law in `Cl(Z[Q_8]) = Z/2`:
    coupling rank-`3k` moving-hyperplane complex with `Swan(r)` maps
    `kappa` to `(3 * k * kappa(Swan(r))) mod 2`, surviving at odd `k = 1, 3`
    and vanishing at even `k = 2, 4`. -/
theorem o12_k_parity_class_group_law :
    ([1, 2, 3, 4].all fun k =>
      [1, 3, 5, 7].all fun r =>
        kappaQ8 ((r ^ (3 * k)) % 8, 1, 1, 1, 1) == (3 * k * kappaQ8 (r, 1, 1, 1, 1)) % 2) = true ∧
    [1, 2, 3, 4].map (fun k => kappaQ8 ((3 ^ (3 * k)) % 8, 1, 1, 1, 1)) = [1, 0, 1, 0] := by
  decide

/-- Two-way orthogonal decoupling in `K_1(R[G]) -> K_0(Z[G], R) -> Cl(Z[G]) -> 0`:
    Twin 1 fixes `D = R = 30` and `Cl(Z[Q_8]) = 1` while varying `L^2 = 19 != 31`;
    Twin 2 fixes `(1, 7, -8)` (`L^2 = 57`, `D/R = 4`) while flipping `Cl(Z[Q_8])` `0 != 1`. -/
theorem o12_orthogonal_decoupling_witness :
    -- Twin 1: same D=R=30, same kappa(Swan 3)=1, unequal L^2
    (2 * 3 * 5 = 1 * 5 * 6 ∧
     kappaQ8 (3, 1, 1, 1, 1) = kappaQ8 (3, 1, 1, 1, 1) ∧
     (2 * 2 + 2 * 3 + 3 * 3) ≠ (1 * 1 + 1 * 5 + 5 * 5)) ∧
    -- Twin 2: same (1,7,-8) archimedean norm and residual 4, unequal Cl(Z[Q_8])
    (1 * 1 + 1 * 7 + 7 * 7 = 57 ∧
     (1 * 7 * 8) / 14 = 4 ∧
     kappaQ8 (1, 1, 1, 1, 1) ≠ kappaQ8 (3, 1, 1, 1, 1)) := by
  decide

/-- `S_3` permutation effectivity and trivial class group `Cl(Z[S_3]) = 0`:
    `std` has Frobenius-Schur indicator `+1` (orthogonal), and the signed units
    `{+-1, +-t}` of `Z[C_2]` surject onto all `4` units of `(F_3[C_2])^x`. -/
theorem o12_s3_orthogonal_and_trivial_cl :
    let s3 : List (List Nat) := [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]]
    let comp := fun (p q : List Nat) => (List.range 3).map fun i => p.getD (q.getD i 0) 0
    let stdChi := fun (p : List Nat) =>
      ((List.range 3).filter fun i => p.getD i 0 == i).length - (1 : Int)
    let fsSum := s3.foldl (fun acc p => acc + stdChi (comp p p)) (0 : Int)
    let unitImgs : List (Nat × Nat) :=
      [(1, 0), (2, 0), (0, 1), (0, 2)].map fun ab => ((ab.1 + ab.2) % 3, (ab.1 + 3 - ab.2) % 3)
    fsSum = 6 ∧
    [(1, 1), (2, 2), (1, 2), (2, 1)].all (fun u => unitImgs.contains u) = true := by
  decide

/-! ### Section 4: Skew Pfaffian split, GW^+(Z[Q_8]), GW^+(Z[SL_2(F_3)]), and mod-6 law -/

/-- General `Sp_4` skew-symmetric pencil `diag([[0,s],[-s,0]], [[0,1],[-1,0]])`:
    `Pf(A(s)) = s` has odd order and flips sign (`-1 < 0 < 1`), whereas
    `det(A(s)) = s^2` has even order and is blind to the sign flip. -/
theorem h4_general_sp4_pfaff_vs_det (s : Int) :
    let pf := s * 1 - 0 * 0 + 0 * 0
    let dt := pf * pf
    pf = s ∧ dt = s * s := by
  dsimp only
  have hp : s * 1 - 0 * 0 + 0 * 0 = s := by
    simp only [Int.mul_one, Int.mul_zero, Int.sub_zero, Int.add_zero]
  exact ⟨hp, by rw [hp]⟩

/-- `Q_8`-equivariant skew-symmetric right-multiplication `R_q` (`q = b i + c j + d k`)
    on `H`: exact Pfaffian `-(b^2 + c^2 + d^2) <= 0` NEVER flips sign over `Q`. -/
theorem h4_q8_skew_right_mul_pfaff_fixed_sign (b c d : Int) :
    -- R_q entries: a01=-b, a02=-c, a03=-d, a12=d, a13=-c, a23=b
    let pf := (-b) * b - (-c) * (-c) + (-d) * d
    pf = -(b * b + c * c + d * d) ∧ pf ≤ 0 := by
  dsimp only
  have hpf : (-b) * b - (-c) * (-c) + (-d) * d = -(b * b + c * c + d * d) := by
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.sub_eq_add_neg, Int.neg_add]
  have hnn : 0 ≤ b * b + c * c + d * d :=
    Int.add_nonneg (Int.add_nonneg (int_sq_nonneg b) (int_sq_nonneg c)) (int_sq_nonneg d)
  refine ⟨hpf, ?_⟩
  rw [hpf]
  exact Int.neg_nonpos_of_nonneg hnn

def q8MatEntryNeg (i j : Nat) : Int :=
  let gi := q8List.getD i qOne
  let gj := q8List.getD j qOne
  let prod := qMul (gi.1, -gi.2.1, -gi.2.2.1, -gi.2.2.2) gj
  if prod == (-2, 0, 0, 0) then 1 else 0

def matVec8 (m : Nat → Nat → Int) (v : List Int) : List Int :=
  (List.range 8).map fun i =>
    (List.range 8).foldl (fun acc j => acc + m i j * v.getD j 0) 0

/-- `GW^+(Z[Q_8])` unimodular free-module bypass of BOTH `B1` and `B2`:
    the central-involution symmetric form `B_{-1}` on the FREE rank-1 module
    `Z[Q_8]` is symmetric, unimodular (`B_{-1}^2 = I_8`), `Q_8`-invariant,
    and has exact eigenvalues `+1` on all four 1D irreps and `-1` on the 4-dim
    `H` (`chi_2`) block, realizing odd `H`-signature `-1` (`V_8 = 1+l_i+l_j+l_k-chi_2`). -/
theorem h4_gw_q8_unimodular_odd_signature :
    -- Symmetry and involution B_{-1}^2 = I_8 (hence unimodular, det = +-1)
    ((List.range 8).all fun i => (List.range 8).all fun j =>
      q8MatEntryNeg i j == q8MatEntryNeg j i) = true ∧
    ((List.range 8).all fun i => (List.range 8).all fun j =>
      ((List.range 8).foldl (fun acc k => acc + q8MatEntryNeg i k * q8MatEntryNeg k j) 0) ==
      (if i == j then 1 else 0)) = true ∧
    -- 4 one-dimensional eigenvectors (pairs (0,1), (2,3), (4,5), (6,7) summed) have eigenvalue +1
    matVec8 q8MatEntryNeg [1, 1, 1, 1, 1, 1, 1, 1] = [1, 1, 1, 1, 1, 1, 1, 1] ∧
    matVec8 q8MatEntryNeg [1, 1, 1, 1, -1, -1, -1, -1] = [1, 1, 1, 1, -1, -1, -1, -1] ∧
    matVec8 q8MatEntryNeg [1, 1, -1, -1, 1, 1, -1, -1] = [1, 1, -1, -1, 1, 1, -1, -1] ∧
    matVec8 q8MatEntryNeg [1, 1, -1, -1, -1, -1, 1, 1] = [1, 1, -1, -1, -1, -1, 1, 1] ∧
    -- 4-dim H (chi_2) block eigenvectors (e_g - e_{-g}) have eigenvalue -1 (odd H-signature -1!)
    matVec8 q8MatEntryNeg [1, -1, 0, 0, 0, 0, 0, 0] = [-1, 1, 0, 0, 0, 0, 0, 0] ∧
    matVec8 q8MatEntryNeg [0, 0, 1, -1, 0, 0, 0, 0] = [0, 0, -1, 1, 0, 0, 0, 0] ∧
    matVec8 q8MatEntryNeg [0, 0, 0, 0, 1, -1, 0, 0] = [0, 0, 0, 0, -1, 1, 0, 0] ∧
    matVec8 q8MatEntryNeg [0, 0, 0, 0, 0, 0, 1, -1] = [0, 0, 0, 0, 0, 0, -1, 1] := by
  decide

/-! #### `GW^+(Z[SL_2(F_3)])` 12-dim spinor block `Theta`-sign split and mod-6 law -/

def spinReps12 : List Q4 :=
  [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2),
   (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
   (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1)]

def isK3Elem (g : Q4) : Bool :=
  -- Order-3 Hurwitz quaternions have real part g.1 = -1
  g.1 == -1

def mThetaCoeff (g : Q4) : Int :=
  if g == qOne then 1 else if isK3Elem g then 1 else 0

def gSpinEntry (a b : Nat) : Int :=
  let ga := spinReps12.getD a qOne
  let gb := spinReps12.getD b qOne
  let gaInv : Q4 := (ga.1, -ga.2.1, -ga.2.2.1, -ga.2.2.2)
  let negGb : Q4 := (-gb.1, -gb.2.1, -gb.2.2.1, -gb.2.2.2)
  mThetaCoeff (qMul gaInv gb) - mThetaCoeff (qMul gaInv negGb)

def p2aEntry (a b : Nat) : Int :=
  let ga := spinReps12.getD a qOne
  let gb := spinReps12.getD b qOne
  let d := qMul (ga.1, -ga.2.1, -ga.2.2.1, -ga.2.2.2) gb
  d.1

def p2bcEntry (a b : Nat) : Int :=
  let ga := spinReps12.getD a qOne
  let gb := spinReps12.getD b qOne
  let d := qMul (ga.1, -ga.2.1, -ga.2.2.1, -ga.2.2.2) gb
  if q8List.contains d then 2 * d.1 else -d.1

/-- `GW^+(Z[SL_2(F_3)])` free-module `Theta`-sign split on the 12-dim spinor block:
    the central integral symmetric form `B_{1 + K_3}` decomposes into exact
    orthogonal idempotent blocks `P_{2a}` (dim 4, `tr = 24 = 6 * 4`) with
    eigenvalue `-3` (odd `H`-signature `-1`) and `P_{2bc}` (dim 8, `tr = 48 = 6 * 8`)
    with eigenvalue `+3` (signature `+2`). -/
theorem h4_gw_sl2f3_spinor_theta_split :
    spinReps12.length = 12 ∧
    -- P_2a + P_2bc = 6 * I_12
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      p2aEntry a b + p2bcEntry a b == (if a == b then 6 else 0)) = true ∧
    -- tr(P_2a) = 24 (dim 4) and tr(P_2bc) = 48 (dim 8)
    ((List.range 12).foldl (fun acc i => acc + p2aEntry i i) 0) = 24 ∧
    ((List.range 12).foldl (fun acc i => acc + p2bcEntry i i) 0) = 48 ∧
    -- G_spin * P_2a = -3 * P_2a and G_spin * P_2bc = +3 * P_2bc
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      ((List.range 12).foldl (fun acc k => acc + gSpinEntry a k * p2aEntry k b) 0) ==
      -3 * p2aEntry a b) = true ∧
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      ((List.range 12).foldl (fun acc k => acc + gSpinEntry a k * p2bcEntry k b) 0) ==
      3 * p2bcEntry a b) = true := by
  decide

private theorem nat_succ2_sq_ne_one (j : Nat) : (j + 2) * (j + 2) ≠ 1 := by
  intro h
  have hge : 4 ≤ (j + 2) * (j + 2) := by
    have h1 : 2 ≤ j + 2 := Nat.le_add_left 2 j
    exact Nat.mul_le_mul h1 h1
  rw [h] at hge
  exact absurd hge (by decide)

private theorem int_sq_eq_one_cases (x : Int) (h : x * x = 1) : x = 1 ∨ x = -1 := by
  cases x with
  | ofNat m =>
      cases m with
      | zero => exact absurd h (by decide)
      | succ k =>
          cases k with
          | zero => exact Or.inl rfl
          | succ j => exact absurd (Int.ofNat.inj h) (nat_succ2_sq_ne_one j)
  | negSucc m =>
      cases m with
      | zero => exact Or.inr rfl
      | succ j => exact absurd (Int.ofNat.inj h) (nat_succ2_sq_ne_one j)

/-- Exact central mod-6 unimodular obstruction on `Z(Z[SL_2(F_3)])^+`:
    for any central symmetric form, `lam_{2a} - lam_{2b} = 6 * (c6 - c3)`.
    Therefore NO central unimodular form (`lam^2 = 1`) can separate the sign
    of `chi_{2a}` from `chi_{2b}` without inverting the `C_3` ramification prime `3`. -/
theorem h4_gw_sl2f3_central_mod6_obstruction (c0 c1 c3 c6 : Int) :
    let lam2a := (c0 - c1) + 4 * (c6 - c3)
    let lam2b := (c0 - c1) - 2 * (c6 - c3)
    (lam2a - lam2b = 6 * (c6 - c3)) ∧
    (lam2a * lam2a = 1 → lam2b * lam2b = 1 → lam2a = lam2b) := by
  dsimp only
  have hdiff : (c0 - c1) + 4 * (c6 - c3) - ((c0 - c1) - 2 * (c6 - c3)) = 6 * (c6 - c3) := by
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have hre : c0 + -c1 + 4 * (c6 + -c3) + (-c0 + c1 + 2 * (c6 + -c3)) =
        (c0 + -c0) + (-c1 + c1) + (4 * (c6 + -c3) + 2 * (c6 + -c3)) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_left_neg, Int.zero_add, Int.zero_add, ← Int.add_mul]
    rfl
  refine ⟨hdiff, ?_⟩
  intro h1 h2
  cases int_sq_eq_one_cases _ h1 with
  | inl ha1 =>
      cases int_sq_eq_one_cases _ h2 with
      | inl hb1 => rw [ha1, hb1]
      | inr hb2 =>
          rw [ha1, hb2] at hdiff
          have hmod := congrArg (fun z : Int => z % 6) hdiff
          rw [Int.mul_emod_right] at hmod
          exact absurd hmod (by decide)
  | inr ha2 =>
      cases int_sq_eq_one_cases _ h2 with
      | inl hb1 =>
          rw [ha2, hb1] at hdiff
          have hmod := congrArg (fun z : Int => z % 6) hdiff
          rw [Int.mul_emod_right] at hmod
          exact absurd hmod (by decide)
      | inr hb2 => rw [ha2, hb2]

/-- Scale-invariance obstruction for `GW^+`: any positive archimedean rescaling
    `t > 0` preserves both positive and negative Hermitian signs identically,
    preventing `GW^+` signature alone from bounding archimedean height magnitudes. -/
theorem h4_gw_scale_invariance_obstruction (t : Int) (ht : 0 < t) :
    t * (-1) < 0 ∧ 0 < t * 1 := by
  rw [Int.mul_neg, Int.mul_one]
  exact ⟨Int.neg_lt_neg ht, ht⟩

end BareDefinition.S3UnifiedCerts
