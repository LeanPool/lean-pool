/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Attempt
import LeanPool.KPZDirectedLandscape.TASEP.Config.Order
import Mathlib.Probability.ConditionalProbability

/-! The incoming and outgoing obstruction tests identify the two labels of a
single adjacent pair. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem tasep_attemptLeft_blocked_iff {N : ℕ} (x : Config N) (i : Fin N) :
    attemptLeft x i = x ↔ ∃ j : Fin N, i.val + 1 = j.val ∧ x.val i - 1 = x.val j := by
  have hblock : attemptLeft x i = x ↔
      ¬ StrictAnti (Function.update x.val i (x.val i - 1)) := by
    unfold attemptLeft
    dsimp only
    split_ifs with h
    · simp only [h, not_true_eq_false, iff_false]
      intro heq
      have hv := congrArg (fun z : Config N => z.val i) heq
      change Function.update x.val i (x.val i - 1) i = x.val i at hv
      rw [Function.update_self] at hv
      omega
    · simp only [h, not_false_eq_true]
  rw [hblock, tasep_strictAnti_update_left_iff]
  push Not
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have h := x.property (show i < j from Fin.lt_def.mpr (by omega))
  omega

open Classical in
theorem tasep_attempt_blocked_iff {N : ℕ} (x : Config N) (i : Fin N) :
    attempt x i = x ↔ ∃ j : Fin N, j.val + 1 = i.val ∧ x.val j - 1 = x.val i := by
  have hblock : attempt x i = x ↔
      ¬ StrictAnti (Function.update x.val i (x.val i + 1)) := by
    unfold attempt
    dsimp only
    split_ifs with h
    · simp only [h, not_true_eq_false, iff_false]
      intro heq
      have hv := congrArg (fun z : Config N => z.val i) heq
      change Function.update x.val i (x.val i + 1) i = x.val i at hv
      rw [Function.update_self] at hv
      omega
    · simp only [h, not_false_eq_true]
  rw [hblock, tasep_strictAnti_update_right_iff]
  push Not
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have h := x.property (show j < i from Fin.lt_def.mpr (by omega))
  omega

open Classical in
theorem tasep_attemptLeft_val_of_ne {N : ℕ} (x : Config N) (i : Fin N)
    (h : attemptLeft x i ≠ x) :
    (attemptLeft x i).val = Function.update x.val i (x.val i - 1) := by
  unfold attemptLeft at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · rfl
  · exact (h rfl).elim

end KPZDirectedLandscape.TASEP
