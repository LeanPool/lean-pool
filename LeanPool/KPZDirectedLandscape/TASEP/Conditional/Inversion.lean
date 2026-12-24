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
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Boolean inclusion-exclusion coefficients

Each site in the test set contributes one factor. A site outside the
configuration contributes zero after cancellation of its two choices.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The signed sum over subsets of the test set disjoint from a configuration
is the indicator that the test set is contained in the configuration. -/
theorem conditional_sum_disjoint_signs {γ : Type*} [DecidableEq γ] (A S : Finset γ) :
    (∑ B ∈ A.powerset with Disjoint S B, (-1 : ℝ) ^ B.card) =
      if A ⊆ S then 1 else 0 := by
  let f (a : γ) : ℝ := if a ∈ S then 0 else -1
  have hterms (B : Finset γ) :
      (∏ b ∈ B, f b) = if Disjoint S B then (-1 : ℝ) ^ B.card else 0 := by
    by_cases h : Disjoint S B
    · rw [ite_eq_left h, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun b hb => ite_eq_right (h.notMem_of_mem_right_finset hb)
    · rw [ite_eq_right h]
      obtain ⟨b, hbS, hbB⟩ := Finset.not_disjoint_iff.mp h
      exact Finset.prod_eq_zero hbB (ite_eq_left hbS)
  have hprod :
      (∑ B ∈ A.powerset, ∏ b ∈ B, f b) = ∏ a ∈ A, (f a + 1) := by
    simpa only [Finset.prod_const_one, mul_one] using
      (Finset.prod_add f (fun _ => 1) A).symm
  simp_rw [Finset.sum_filter, ← hterms]
  rw [hprod]
  by_cases h : A ⊆ S
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun a ha => by simp [f, h ha]
  · rw [ite_eq_right h]
    obtain ⟨a, ha, haS⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero ha (by simp [f, haS])

end KPZDirectedLandscape.TASEP
