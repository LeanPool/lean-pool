/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Angular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extend the tangent lower bound from a fixed scaled offset to all larger offsets. -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem loc_profileK_linear (μ : PtNorm 1) {s t A c p : ℝ} (hs : 0 < s)
    (hQ : 0 < scaleR μ s t) (hA : 0 < A)
    (hE : c * A ^ p * scaleR μ s t ≤ profileE μ t s A)
    {b : ℝ} (hb : 0 < b)
    (hplus : b * secondDiff μ t (A * scaleU μ s t) ≤
      regTangent μ t (deriv (slopeCost μ) t) (A * scaleU μ s t))
    (hminus : b * secondDiff μ t (A * scaleU μ s t) ≤
      regTangent μ t (deriv (slopeCost μ) t) (-(A * scaleU μ s t))) :
    ∀ y : ℝ, A * scaleW μ s t ≤ |y| →
      (b * c * A ^ (p - 1)) * (|y| / scaleW μ s t) ≤ profileK μ t s y / scaleR μ s t := by
  intro y hy
  let W := scaleW μ s t
  let Q := scaleR μ s t
  let a := A * W
  let e := regTangent μ t (deriv (slopeCost μ) t)
  have hW : 0 < W := by dsimp [W, scaleW]; positivity
  have ha : 0 < a := mul_pos hA hW
  have hy₀ : 0 < |y| := ha.trans_le hy
  have hα : 0 < a / |y| := div_pos ha hy₀
  have hα₁ : a / |y| ≤ 1 := (div_le_one hy₀).2 hy
  have hrad : a / s = A * scaleU μ s t := by unfold a W scaleW scaleU; ring
  have he : b * secondDiff μ t (A * scaleU μ s t) ≤ e (a / |y| * (y / s)) := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h, show a / y * (y / s) = a / s by field_simp [abs_pos.mp hy₀],
        hrad]
      exact hplus
    · rw [abs_of_neg h, show a / -y * (y / s) = -(a / s) by field_simp [h.ne],
        hrad]
      exact hminus
  have h := he.trans (profileCost_regTangent_contract μ t (deriv (slopeCost μ) t)
    (y / s) hα.le hα₁)
  have hL : b * c * A ^ p ≤ a / |y| * (profileK μ t s y / Q) := by
    have h₀ := mul_le_mul_of_nonneg_left hE hb.le
    change b * (c * A ^ p * Q) ≤ b * (s * secondDiff μ t (A * scaleU μ s t)) at h₀
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hQ).2
    calc
      b * c * A ^ p * Q ≤ s * (b * secondDiff μ t (A * scaleU μ s t)) := by
        simpa only [mul_assoc, mul_left_comm] using h₀
      _ ≤ s * (a / |y| * e (y / s)) := mul_le_mul_of_nonneg_left h hs.le
      _ = a / |y| * profileK μ t s y := by unfold profileK e; ring
  have hh : A ^ (p - 1) * A = A ^ p := calc
    _ = A ^ (p - 1) * A ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hA, sub_add_cancel]
  have heq : (b * c * A ^ (p - 1) * (|y| / W)) * (a / |y|) = b * c * A ^ p := by
    unfold a
    calc
      _ = b * c * (A ^ (p - 1) * A) * ((|y| / W) * (W / |y|)) := by ring
      _ = b * c * A ^ p := by rw [hh, div_mul_div_cancel₀ hW.ne', div_self hy₀.ne', mul_one]
  apply le_of_mul_le_mul_right _ hα
  rw [heq, mul_comm _ (a / |y|)]
  exact hL

end FPPCurvature
