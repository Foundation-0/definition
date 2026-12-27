import Definition.AdelicSlope

/-!
# The local index is concave in the depth

Raising the depth by one digit adds `depthStep` to the local index. The kernel
solutions modulo `π ^ (n + 1)` shrink as `n` grows, so their reductions modulo
`π` shrink too. By `truncatedIndex_add_sub` the step is the volume of that
reduction up to a constant. Hence the steps never increase.

Everything here holds for every bare integral structure and integral matrix.
-/

namespace DepthSpectrum

open BareDefinition

variable {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}

/-- The increment of the local index from depth `n` to depth `n + 1`. -/
def depthStep (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (n : Nat) : Rat :=
  L.truncatedIndex t S (n + 1) - L.truncatedIndex t S n

/-- The kernel solutions at depth `m`: `Y m = lat S m ∩ t⁻¹ B_m`. -/
def kernelLattice (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι)
    (S : R.Obj ι) (m : Nat) : P.Obj ι :=
  P.infComap (L.lat S m) t (P.ball κ (m : Int))

/-- The kernel solutions at depth `m` reduced modulo `π`: `Y m + B_1`. -/
def kernelDigit (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι)
    (S : R.Obj ι) (m : Nat) : P.Obj ι :=
  P.sup (kernelLattice L t S m) (P.ball ι ((1 : Nat) : Int))

variable (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)

/-- The step is the volume of `Y (n + 1) + B_1` up to a constant independent of `n`. -/
theorem depthStep_eq (ht : L.integral t) (n : Nat) :
    depthStep L t S n =
      P.val (kernelDigit L t S (n + 1)) - P.val (L.lat (R.infKer S t) 1) := by
  have h := L.truncatedIndex_add_sub t S ht 1 n
  rw [Nat.add_comm 1 n] at h
  exact h

theorem kernelLattice_antitone {n m : Nat} (h : n ≤ m) :
    P.le (kernelLattice L t S m) (kernelLattice L t S n) :=
  P.infComap_mono (L.lat_antitone S h) (P.ball_antitone (by omega))

theorem kernelDigit_antitone {n m : Nat} (h : n ≤ m) :
    P.le (kernelDigit L t S m) (kernelDigit L t S n) :=
  P.mapSup_mono (kernelLattice_antitone L t S h) (P.le_refl _)

/-- **Universal concavity**, in general form: later steps are never larger. -/
theorem depthStep_antitone_le (ht : L.integral t) {n m : Nat} (h : n ≤ m) :
    depthStep L t S m ≤ depthStep L t S n := by
  have hv := P.val_mono (kernelDigit_antitone L t S (Nat.succ_le_succ h))
  rw [depthStep_eq L t S ht, depthStep_eq L t S ht]
  grind

/-- **Universal concavity**: consecutive steps never increase. -/
theorem depthStep_antitone (ht : L.integral t) (n : Nat) :
    depthStep L t S (n + 1) ≤ depthStep L t S n :=
  depthStep_antitone_le L t S ht (Nat.le_succ n)

/-- Every step lies between `0` and the dimension of the image. -/
theorem depthStep_bounds (ht : L.integral t) (n : Nat) :
    0 ≤ depthStep L t S n ∧ depthStep L t S n ≤ R.val (R.map t S) :=
  L.truncatedIndex_succ_sub_le t S ht n

/-- **Plateau law**: two consecutive steps agree exactly when the kernel solutions at the two
depths have the same reduction modulo `π`. -/
theorem depthStep_eq_iff (ht : L.integral t) (n : Nat) :
    depthStep L t S (n + 1) = depthStep L t S n ↔
      P.sup (P.infComap (L.lat S (n + 2)) t (P.ball κ ((n + 2 : Nat) : Int)))
          (P.ball ι ((1 : Nat) : Int)) =
        P.sup (P.infComap (L.lat S (n + 1)) t (P.ball κ ((n + 1 : Nat) : Int)))
          (P.ball ι ((1 : Nat) : Int)) := by
  show _ ↔ kernelDigit L t S (n + 2) = kernelDigit L t S (n + 1)
  rw [depthStep_eq L t S ht, depthStep_eq L t S ht]
  constructor
  · intro h
    exact P.eq_of_val_le (kernelDigit_antitone L t S (Nat.le_succ (n + 1))) (by grind)
  · intro h
    rw [h]

/-- Once a step vanishes the index is constant from that depth on. -/
theorem depthStep_zero_implies_saturated (ht : L.integral t) {n : Nat}
    (h0 : depthStep L t S n = 0) :
    ∀ m, n ≤ m → L.truncatedIndex t S m = L.truncatedIndex t S n := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.le.dest hm
  clear hm
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := depthStep_antitone_le L t S ht (Nat.le_add_right n k)
    have h2 := (depthStep_bounds L t S ht (n + k)).1
    rw [h0] at h1
    have h3 : depthStep L t S (n + k) = 0 := by grind
    unfold depthStep at h3
    rw [← Nat.add_assoc]
    grind

/-! ## Finite sums of places -/

/-- The increment of the weighted index over a finite list of places. -/
def totalDepthStep (places : List (WeightedPlace R)) {ι κ : M.Arity} (t : M.Mat κ ι)
    (S : R.Obj ι) (n : Nat) : Rat :=
  totalTruncatedIndex places t S (n + 1) - totalTruncatedIndex places t S n

theorem totalDepthStep_nil (n : Nat) :
    totalDepthStep ([] : List (WeightedPlace R)) t S n = 0 := by
  simp only [totalDepthStep, totalTruncatedIndex]
  grind

theorem totalDepthStep_cons (p : WeightedPlace R) (ps : List (WeightedPlace R)) (n : Nat) :
    totalDepthStep (p :: ps) t S n =
      p.weight * depthStep p.L t S n + totalDepthStep ps t S n := by
  simp only [totalDepthStep, totalTruncatedIndex, depthStep]
  grind

/-- Concavity over any finite list of places, in general form. -/
theorem totalDepthStep_antitone_le (places : List (WeightedPlace R)) {ι κ : M.Arity}
    (t : M.Mat κ ι) (S : R.Obj ι) (ht : allIntegral places t) {n m : Nat} (h : n ≤ m) :
    totalDepthStep places t S m ≤ totalDepthStep places t S n := by
  induction places with
  | nil => rw [totalDepthStep_nil, totalDepthStep_nil]; exact Rat.le_refl
  | cons p ps ih =>
    have hp := depthStep_antitone_le p.L t S (ht p (List.Mem.head ps)) h
    have hw : 0 ≤ p.weight := Rat.le_of_lt p.weight_pos
    have hmul := Rat.mul_le_mul_of_nonneg_left hp hw
    have hrest := ih (fun q hq => ht q (List.Mem.tail p hq))
    rw [totalDepthStep_cons, totalDepthStep_cons]
    grind

/-- Concavity of the weighted index over any finite list of places. -/
theorem totalDepthStep_antitone (places : List (WeightedPlace R)) {ι κ : M.Arity}
    (t : M.Mat κ ι) (S : R.Obj ι) (ht : allIntegral places t) (n : Nat) :
    totalDepthStep places t S (n + 1) ≤ totalDepthStep places t S n :=
  totalDepthStep_antitone_le places t S ht (Nat.le_succ n)

end DepthSpectrum
