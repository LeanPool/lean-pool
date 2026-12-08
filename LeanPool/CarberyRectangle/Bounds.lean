/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Upper
public import LeanPool.CarberyRectangle.LowerExtremal

/-! # Two-sided bounds for the extremal rectangle area -/

public section
namespace Carbery
open Set MeasureTheory Real

/-- The main theorem of *Nontrivial bounds for Carbery's rectangle problem*. -/
theorem rectangle_bounds :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ α : ℝ, 0 < α → α < δ →
      α ^ 2 / (2 * Real.log (1 / α) + Real.log (Real.log (1 / α)) + C) ≤ extremalArea α ∧
      extremalArea α ≤ C * α ^ 2 / Real.log (Real.log (Real.log (1 / α))) := by
  refine ⟨100000, by norm_num, smallDensity, smallDensity_pos, smallDensity_le_one, ?_⟩
  intro α ha hsmall
  have hL := (small_logs ha hsmall).1
  constructor
  · apply le_trans _ (lower_extremal ha (hsmall.le.trans smallDensity_le_one) hL)
    have hlog := Real.log_nonneg hL
    exact div_le_div_of_nonneg_left (sq_nonneg α) (by linarith) (by linarith)
  · obtain ⟨E, hopen, hsub, hvol, hM⟩ := upper_open ha hsmall
    have h := extremalArea_le hopen.measurableSet.nullMeasurableSet
      (hsub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    rw [hvol] at h
    exact h.trans hM

end Carbery
