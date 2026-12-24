/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals

/-! Telescoping the anchored sum at adjacent integer sites. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private theorem sum_Ioc_from_pred (f : ℤ → ℝ) {z a : ℤ} (h : z ≤ a) :
    ∑ w ∈ Finset.Ioc (z - 1) a, f w = f z + ∑ w ∈ Finset.Ioc z a, f w := by
  have hins : Finset.Ioc (z - 1) a = insert z (Finset.Ioc z a) := by
    ext w
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hins, Finset.sum_insert (Finset.left_notMem_Ioc)]

private theorem sum_Ioc_to_succ (f : ℤ → ℝ) {z a : ℤ} (h : a < z) :
    ∑ w ∈ Finset.Ioc a z, f w = f z + ∑ w ∈ Finset.Ioc a (z - 1), f w := by
  have hins : Finset.Ioc a z = insert z (Finset.Ioc a (z - 1)) := by
    ext w
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hins, Finset.sum_insert]
  simp only [Finset.mem_Ioc]
  omega

private theorem anchored_sum_of_le {z a : ℤ} (f : ℤ → ℝ) (h : z ≤ a) :
    anchoredDifferenceInverse a f z = ∑ w ∈ Finset.Ioc z a, f w := by
  rcases h.lt_or_eq with hlt | rfl
  · rw [anchoredDifferenceInverse, ite_eq_right hlt.not_ge]
  · rw [anchoredDifferenceInverse_apply_anchor, Finset.Ioc_self, Finset.sum_empty]

/-- The anchored sum solves the backward-difference equation at every integer site. -/
theorem anchoredDifferenceInverse_sub (a : ℤ) (f : ℤ → ℝ) (z : ℤ) :
    anchoredDifferenceInverse a f (z - 1) - anchoredDifferenceInverse a f z = f z := by
  by_cases h : a < z
  · have hpred : a ≤ z - 1 := by omega
    rw [anchoredDifferenceInverse, ite_eq_left hpred, anchoredDifferenceInverse, ite_eq_left h.le,
      sum_Ioc_to_succ f h, neg_sub_neg]
    exact add_sub_cancel_right _ _
  · have hle : z ≤ a := le_of_not_gt h
    have hpred : z - 1 ≤ a := by omega
    rw [anchored_sum_of_le f hpred, anchored_sum_of_le f hle, sum_Ioc_from_pred f hle]
    exact add_sub_cancel_right _ _

end KPZDirectedLandscape.TASEP
