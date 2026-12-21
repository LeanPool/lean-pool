/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2

/-!
# Attempt-count coefficients and finite rates

The conditional mass is the probability of a terminal event given exactly
`k` attempts. For a fixed label, the incoming transition either stays at the
target or comes from its successful left neighbor.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Incoming successful rates minus outgoing successful rates at the target. -/
@[expose] noncomputable def forwardRates {N : ℕ} (p : Config N → ℝ) (x : Config N) : ℝ := by
  classical
  exact ∑ i : Fin N,
    ((if attemptLeft x i = x then 0 else p (attemptLeft x i)) -
      (if attempt x i = x then 0 else p x))

open Classical in
/-- The probability of an event after exactly `k` independent uniform attempts. -/
@[expose] noncomputable def attemptCountMass {N : ℕ} [Nonempty (Fin N)] (y : Config N)
    (A : Set (Config N)) (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin k => (PMF.uniformOfFintype (Fin N)).toMeasure).real
    ((fun labels => (List.ofFn labels).foldl attempt y) ⁻¹' A)

open Classical in
theorem attemptCountMass_nonneg {N : ℕ} [Nonempty (Fin N)] (y : Config N)
    (A : Set (Config N)) (k : ℕ) : 0 ≤ attemptCountMass y A k :=
  measureReal_nonneg

open Classical in
theorem attemptCountMass_le_one {N : ℕ} [Nonempty (Fin N)] (y : Config N)
    (A : Set (Config N)) (k : ℕ) : attemptCountMass y A k ≤ 1 :=
  measureReal_le_one

open Classical in
/-- The full preimage of a target under a single attempted label has at most
one unchanged predecessor and one distinct predecessor. -/
theorem attempt_preimage_singleton {N : ℕ} (x : Config N) (i : Fin N) :
    (fun z => attempt z i) ⁻¹' ({x} : Set (Config N)) =
      (if attempt x i = x then {x} else ∅) ∪
        (if attemptLeft x i = x then ∅ else {attemptLeft x i}) := by
  classical
  ext z
  change attempt z i = x ↔ z ∈
    (if attempt x i = x then {x} else ∅) ∪
      (if attemptLeft x i = x then ∅ else {attemptLeft x i})
  by_cases h : z = x
  · subst z
    by_cases hleft : attemptLeft x i = x
    · simp [hleft]
    · simp [hleft, Ne.symm hleft]
  · have hin := attempt_eq_iff_attemptLeft_eq z x i
    by_cases hleft : attemptLeft x i = x
    · simp [h, hleft] at hin ⊢
      exact fun ha => h (hin.mp ha).symm
    · simpa [h, hleft, eq_comm] using hin

open Classical in
/-- Subtracting the uniform attempt clock cancels the blocked self-loops. -/
theorem forwardRates_eq_sum_attempts {N : ℕ} (p : Config N → ℝ) (x : Config N) :
    forwardRates p x =
      (∑ i : Fin N, ((if attempt x i = x then p x else 0) +
        (if attemptLeft x i = x then 0 else p (attemptLeft x i)))) - (N : ℝ) * p x := by
  classical
  have hsum : (∑ _ : Fin N, p x) = (N : ℝ) * p x := by simp
  rw [← hsum, ← Finset.sum_sub_distrib]
  unfold forwardRates
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : attempt x i = x
  · simp only [h, ite_true, sub_zero]
    ring
  · simp [h]

end KPZDirectedLandscape.TASEP
