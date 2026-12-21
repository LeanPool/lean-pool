/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Conditional.Inversion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Inclusion-exclusion for signed configuration weights

Interchanging the two sums makes the coefficient of each configuration
a Boolean inclusion-exclusion sum.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The signed sum of void weights equals the total weight of configurations
containing the test set. -/
theorem conditional_sum_void_weights {γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Finset γ) (w : Finset γ → ℝ) :
    (∑ B ∈ A.powerset, (-1 : ℝ) ^ B.card *
      ∑ S ∈ Finset.univ.powerset with Disjoint S B, w S) =
      ∑ S ∈ Finset.univ.powerset with A ⊆ S, w S := by
  calc
    _ = ∑ B ∈ A.powerset, ∑ S ∈ Finset.univ.powerset,
          (if Disjoint S B then (-1 : ℝ) ^ B.card else 0) * w S := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h : Disjoint S B <;> simp [h]
    _ = ∑ S ∈ Finset.univ.powerset, ∑ B ∈ A.powerset,
          (if Disjoint S B then (-1 : ℝ) ^ B.card else 0) * w S := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_filter, conditional_sum_disjoint_signs]
      by_cases h : A ⊆ S <;> simp [h]

end KPZDirectedLandscape.TASEP
