/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Supporting slopes for the reduced cost

A supporting slope exists throughout the real chart, including where the
slope cost is only one-sided differentiable. At a differentiability point
the derivative supplies the supporting slope in regularity.tex, line 179.
-/

public section

open CurvatureVariance Set

namespace FPPLattice

theorem reg_exists_supporting_slope (μ : PtNorm 1) (t : ℝ) :
    ∃ b : ℝ, ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u := by
  have hc := slopeCost_convexOn μ
  have ht : t ∈ interior (univ : Set ℝ) := by rw [interior_univ]; exact mem_univ t
  refine ⟨derivWithin (slopeCost μ) (Ioi t) t, fun u => ?_⟩
  rcases lt_trichotomy u t with hut | rfl | htu
  · have hs := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ _) ht hut).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hut)] at hs
    linarith only [hs]
  · simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := hc.rightDeriv_le_slope_of_mem_interior ht (mem_univ _) htu
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htu)] at hs
    linarith only [hs]

theorem reg_deriv_supporting_slope (μ : PtNorm 1) {t : ℝ}
    (ht : DifferentiableAt ℝ (slopeCost μ) t) (u : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (u - t) ≤ slopeCost μ u := by
  have hc := slopeCost_convexOn μ
  rcases lt_trichotomy u t with hut | rfl | htu
  · have hs := hc.slope_le_deriv (mem_univ _) (mem_univ _) hut ht
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hut)] at hs
    linarith only [hs]
  · simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := hc.deriv_le_slope (mem_univ _) (mem_univ _) htu ht
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htu)] at hs
    linarith only [hs]

end FPPLattice
