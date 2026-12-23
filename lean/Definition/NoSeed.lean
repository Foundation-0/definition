import Definition.Premodule

/-!
# L-01 "NO SEED": the four-point game on `Fin 4` over `Int`

Lead L-01 (`docs/data/leads.json`): produce a concrete multiplicative, restriction-monotone
functional on `TensorClass ℤ (Fin 4)` whose wire metric breaks the four-point condition of tree
metrics,

`d(0,2) + d(1,3) > max (d(0,1) + d(2,3)) (d(0,3) + d(1,2))`,

replacing the 33 files of `New.Seed` by an explicit witness (`New/Seed/Main.lean:116` upstream).
The kill gate: show that every known Strassen spectral point (slice rank, quantum functionals,
support functionals) fails to separate over `ℤ`.

This module is the exact discrete four-point game on four points `0, 1, 2, 3` over `Int`:

1. `Tree4` and `Violates4` (section 1): the tree condition and its strict failure for a wire
   metric `d : Fin 4 → Fin 4 → Int`. Theorem `violates4_iff` rewrites the failure as
   `max (S0123) (S0312) < S0231`.
2. **Cut metrics** (section 2): a bipartition of `{0, 1, 2, 3}` gives the one-edge tree metric
   `cutMetric S` (`0` on the same side, `1` across). Every cut metric is a metric
   (`cutMetric_metric`) and satisfies the tree condition (`tree4_cutMetric`).
3. **The 4-cycle metric** (section 3): the sum `c4Dist` of the two cut metrics of the cuts
   `{0,1} | {2,3}` and `{0,3} | {1,2}`. It is a metric (`c4Dist_metric`), takes the values
   `(d01, d02, d03, d12, d13, d23) = (1, 2, 1, 1, 2, 1)` (`c4Dist_values`), and breaks the tree
   condition (`c4Dist_violates4`: `4 > 2`). `two_cut_metrics_not_tree` records the structural
   fact: a sum of two tree metrics need not be a tree metric. This is the wire metric of the
   product of the rank functionals across the two cuts, the candidate that upstream
   `New/Seed/Tensor/Functional.lean` rules out as a functional because it is not monotone.
4. **The two-vertex network family** (section 4): `rankDist w` is the wire metric of the
   two-vertex network with weights `w` (wires `0, 1` at one vertex, wires `2, 3` at the other).
   Theorem `rankDist_tree4`: every member of this family satisfies the tree condition (in fact
   `S0231 = S0312` identically), so no violation can come from the shape of a two-vertex
   network alone. The `C_4`-tie example at weights `(4, 2, 3, 3)` is
   `rankDist_tie_w423312312`.
5. **A warning on the diagonal reduction** (section 5): on a metric the tree condition is *not*
   equivalent to the single comparison `d01 + d23 ≤ d03 + d12`; `tree4_not_diag_comparison`
   exhibits a valid metric with `Tree4` true and `d01 + d23 > d03 + d12`.

What this module does NOT do: it does not construct a multiplicative restriction-monotone
functional with a strict violation (the sighting half of L-01 stays open), and it does not
formalize the asymptotic restriction relation of `New.Seed.Tensor` or the spectral points. The
field report `hunt/reports/2026-12-23--L-01--cmd-nizam.md` states the boundary.
-/

namespace BareDefinition.NoSeed

/-! ### 1. The four-point game on `Fin 4` -/

/-- A wire metric on the four points `0, 1, 2, 3`. -/
abbrev WireMetric4 := Fin 4 → Fin 4 → Int

/-- The pairing sum `d(0,1) + d(2,3)`. -/
def sum0123 (d : WireMetric4) : Int := d 0 1 + d 2 3

/-- The pairing sum `d(0,2) + d(1,3)` (the diagonal pairing). -/
def sum0231 (d : WireMetric4) : Int := d 0 2 + d 1 3

/-- The pairing sum `d(0,3) + d(1,2)`. -/
def sum0312 (d : WireMetric4) : Int := d 0 3 + d 1 2

/-- The tree (Buneman) four-point condition for the diagonal pairing:
`S0231 ≤ max S0123 S0312`. -/
def Tree4 (d : WireMetric4) : Prop := sum0231 d ≤ max (sum0123 d) (sum0312 d)

/-- The strict four-point violation required by lead L-01. -/
def Violates4 (d : WireMetric4) : Prop := ¬ Tree4 d

/-- The violation in strict-inequality form. -/
theorem violates4_iff (d : WireMetric4) :
    Violates4 d ↔ max (sum0123 d) (sum0312 d) < sum0231 d :=
  Int.not_le

/-- A finite metric on the four points: zero diagonal, symmetry, triangle inequality. -/
def IsMetric4 (d : WireMetric4) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ (∀ i j k, d i k ≤ d i j + d j k)

/-! ### 2. Cut metrics: the one-edge tree metrics on `Fin 4` -/

/-- The one-edge tree metric of a bipartition `S`: `0` on the same side, `1` across. -/
def cutMetric (S : Fin 4 → Bool) (p q : Fin 4) : Int :=
  if S p = S q then 0 else 1

theorem cutMetric_tri (a b c : Bool) :
    (if a = c then (0 : Int) else 1) ≤
      (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> decide

theorem cutMetric_metric (S : Fin 4 → Bool) : IsMetric4 (cutMetric S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    show (if S i = S i then (0 : Int) else 1) = 0
    exact ite_eq_left rfl
  · intro i j
    unfold cutMetric
    by_cases h : S i = S j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · have h' : S j ≠ S i := fun e => h e.symm
      rw [ite_eq_right h, ite_eq_right h']
  · intro i j k
    exact cutMetric_tri (S i) (S j) (S k)

/-- The Boolean core of `tree4_cutMetric`: four sides of a bipartition. -/
theorem cutMetric_tree4_bool (a0 a1 a2 a3 : Bool) :
    (if a0 = a2 then (0 : Int) else 1) + (if a1 = a3 then 0 else 1) ≤
      max ((if a0 = a1 then 0 else 1) + (if a2 = a3 then 0 else 1))
          ((if a0 = a3 then 0 else 1) + (if a1 = a2 then 0 else 1)) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide

/-- Every cut metric satisfies the tree condition. -/
theorem tree4_cutMetric (S : Fin 4 → Bool) : Tree4 (cutMetric S) :=
  cutMetric_tree4_bool (S 0) (S 1) (S 2) (S 3)

/-- The sum of two metrics is a metric. -/
theorem isMetric4_add {d e : WireMetric4} (hd : IsMetric4 d) (he : IsMetric4 e) :
    IsMetric4 (fun p q => d p q + e p q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    show d i i + e i i = 0
    rw [hd.1 i, he.1 i]
    omega
  · intro i j
    show d i j + e i j = d j i + e j i
    rw [hd.2.1 i j, he.2.1 i j]
  · intro i j k
    show d i k + e i k ≤ (d i j + e i j) + (d j k + e j k)
    have h1 := hd.2.2 i j k
    have h2 := he.2.2 i j k
    omega

/-! ### 3. The 4-cycle metric as the sum of two cut metrics -/

/-- The cut `{0, 1} | {2, 3}`. -/
def cutA : Fin 4 → Bool := fun p => decide (p.val < 2)

/-- The cut `{0, 3} | {1, 2}`. -/
def cutB : Fin 4 → Bool := fun p => decide (p.val = 0 ∨ p.val = 3)

/-- The 4-cycle metric: the sum of the two cut metrics `cutA` and `cutB`. -/
def c4Dist (p q : Fin 4) : Int := cutMetric cutA p q + cutMetric cutB p q

/-- The six distances of `c4Dist`: `d01 = d03 = d12 = d23 = 1`, `d02 = d13 = 2`. -/
theorem c4Dist_values :
    c4Dist 0 1 = 1 ∧ c4Dist 0 2 = 2 ∧ c4Dist 0 3 = 1 ∧
    c4Dist 1 2 = 1 ∧ c4Dist 1 3 = 2 ∧ c4Dist 2 3 = 1 := by
  decide

/-- The 4-cycle metric is a metric. -/
theorem c4Dist_metric : IsMetric4 c4Dist :=
  isMetric4_add (cutMetric_metric cutA) (cutMetric_metric cutB)

/-- The 4-cycle metric strictly breaks the tree four-point condition:
`d(0,2) + d(1,3) = 4 > 2 = max (d(0,1) + d(2,3)) (d(0,3) + d(1,2))`. -/
theorem c4Dist_violates4 : Violates4 c4Dist := by
  rw [violates4_iff]
  have h := c4Dist_values
  unfold sum0123 sum0231 sum0312
  omega

/-- A sum of two tree metrics need not be a tree metric: the two cut metrics are tree
metrics, their sum `c4Dist` is not. -/
theorem two_cut_metrics_not_tree :
    ∃ S T : Fin 4 → Bool,
      Tree4 (cutMetric S) ∧ Tree4 (cutMetric T) ∧
      ¬ Tree4 (fun p q => cutMetric S p q + cutMetric T p q) :=
  ⟨cutA, cutB, tree4_cutMetric cutA, tree4_cutMetric cutB, c4Dist_violates4⟩

/-! ### 4. The two-vertex network family -/

/-- Wire metric of the two-vertex network with weights `w`: wires `0, 1` meet one vertex and
wires `2, 3` meet the other. Distances inside a pair are single weights; across the two
vertices they add. -/
def rankDist (w : Fin 4 → Int) : WireMetric4 :=
  fun i j =>
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then w 0
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then w 2
    else w i + w j

theorem rankDist_01 (w : Fin 4 → Int) : rankDist w 0 1 = w 0 := by simp [rankDist]
theorem rankDist_23 (w : Fin 4 → Int) : rankDist w 2 3 = w 2 := by simp [rankDist]
theorem rankDist_02 (w : Fin 4 → Int) : rankDist w 0 2 = w 0 + w 2 := by simp [rankDist]
theorem rankDist_13 (w : Fin 4 → Int) : rankDist w 1 3 = w 1 + w 3 := by simp [rankDist]
theorem rankDist_03 (w : Fin 4 → Int) : rankDist w 0 3 = w 0 + w 3 := by simp [rankDist]
theorem rankDist_12 (w : Fin 4 → Int) : rankDist w 1 2 = w 1 + w 2 := by simp [rankDist]

/-- **Two-vertex networks are tree-like**: every member of the family satisfies the tree
condition, for every weight vector `w` (no sign restriction needed). -/
theorem rankDist_tree4 (w : Fin 4 → Int) : Tree4 (rankDist w) := by
  have hEq : sum0231 (rankDist w) = sum0312 (rankDist w) := by
    unfold sum0231 sum0312
    rw [rankDist_02, rankDist_13, rankDist_03, rankDist_12]
    omega
  unfold Tree4
  rw [hEq]
  exact Int.le_max_right _ _

/-- The family is tree-exact at the `C_4` metric (weights `(4, 2, 3, 3)`):
`S0231 = S0312 = 12` while `S0123 = 7`. -/
theorem rankDist_tie_w423312312 :
    sum0123 (rankDist (fun i : Fin 4 =>
      match i.val with | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 3 | _ => 0)) = 7 ∧
    sum0231 (rankDist (fun i : Fin 4 =>
      match i.val with | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 3 | _ => 0)) = 12 ∧
    sum0312 (rankDist (fun i : Fin 4 =>
      match i.val with | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 3 | _ => 0)) = 12 := by
  decide

/-! ### 5. A warning on the diagonal reduction -/

/-- A valid metric on `Fin 4` with `Tree4` true and `d01 + d23 > d03 + d12`, so the tree
condition is not equivalent to the single comparison `d01 + d23 ≤ d03 + d12`. Values:
`d01 = 4, d02 = 2, d03 = 3, d12 = 3, d13 = 2, d23 = 4`. -/
def diagCounter : WireMetric4 := fun i j =>
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 4
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 3
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 4
  else 0

theorem diagCounter_metric : IsMetric4 diagCounter := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

theorem diagCounter_tree4 : Tree4 diagCounter := by
  unfold Tree4 sum0123 sum0231 sum0312
  decide

theorem diagCounter_not_diag : ¬ sum0123 diagCounter ≤ sum0312 diagCounter := by
  unfold sum0123 sum0312
  decide

/-- The diagonal reduction fails on metrics: there is a metric with `Tree4` true and
`d01 + d23 > d03 + d12`. -/
theorem tree4_not_diag_comparison :
    ∃ d : WireMetric4, IsMetric4 d ∧ Tree4 d ∧ ¬ sum0123 d ≤ sum0312 d :=
  ⟨diagCounter, diagCounter_metric, diagCounter_tree4, diagCounter_not_diag⟩

end BareDefinition.NoSeed
