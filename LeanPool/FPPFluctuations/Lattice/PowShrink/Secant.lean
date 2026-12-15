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
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import Mathlib.Tactic.Linarith

/-! Lower bounds on the outward secants of the derivative windows. -/

public section

namespace FPPLattice

open CurvatureVariance

/-- A tangent at the midpoint controls the remainder at the far endpoint. -/
theorem pow_shrink_tangent_ge_deriv_gap (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (s v : ℝ) :
    (deriv (slopeCost μ) (s + v / 2) - deriv (slopeCost μ) s) * (v / 2) ≤
      slopeCost μ (s + v) - slopeCost μ s - deriv (slopeCost μ) s * v := by
  have hmid := reg_deriv_supporting_slope μ (hd s) (s + v / 2)
  have hend := reg_deriv_supporting_slope μ (hd (s + v / 2)) (s + v)
  rw [show s + v / 2 - s = v / 2 by ring] at hmid
  rw [show s + v - (s + v / 2) = v / 2 by ring] at hend
  nlinarith only [hmid, hend]

/-- A derivative increase on the outward half of either side gives a linear second-difference bound.
-/
theorem pow_shrink_secondDiff_ge_of_deriv_gap (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (s v k : ℝ) (hv : 0 ≤ v)
    (hgap : k ≤ deriv (slopeCost μ) (s + v / 2) - deriv (slopeCost μ) s ∨
      k ≤ deriv (slopeCost μ) s - deriv (slopeCost μ) (s - v / 2)) :
    k * v / 4 ≤ secondDiff μ s v := by
  rw [secondDiff]
  rcases hgap with h | h
  · have hp := pow_shrink_tangent_ge_deriv_gap μ hd s v
    have hm := reg_deriv_supporting_slope μ (hd s) (s - v)
    rw [sub_sub_cancel_left, mul_neg] at hm
    have hk := mul_le_mul_of_nonneg_right h (div_nonneg hv (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [hp, hm, hk]
  · have hm := pow_shrink_tangent_ge_deriv_gap μ hd s (-v)
    have hp := reg_deriv_supporting_slope μ (hd s) (s + v)
    rw [add_sub_cancel_left] at hp
    rw [← sub_eq_add_neg, neg_div, ← sub_eq_add_neg, mul_neg, ← neg_sub] at hm
    have hk := mul_le_mul_of_nonneg_right h (div_nonneg hv (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [hp, hm, hk]

end FPPLattice
