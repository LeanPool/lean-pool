/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-! # A smooth one-sided test with uniformly bounded derivative -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.Envelope
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K : Set Y} {U : Set X} {φ : X → Y → ℝ} {a : X → Y} {x : X}

open scoped ContDiff
namespace Glue

theorem smooth : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff (n:=⊤)

theorem slope (x : ℝ) : deriv expNegInvGlue x = (x⁻¹)^2 * expNegInvGlue x := by
  simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x).deriv

theorem nonneg (x : ℝ) : 0 ≤ deriv expNegInvGlue x := by
  rw [slope]
  exact mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg x)

theorem positive {x : ℝ} (p : 0 < x) : 0 < deriv expNegInvGlue x := by
  rw [slope]
  exact mul_pos (by positivity) (expNegInvGlue.pos_of_pos p)

theorem bounded (x : ℝ) : |expNegInvGlue x| ≤ 1 := by
  rw [abs_of_nonneg (expNegInvGlue.nonneg x)]
  rcases le_or_gt x 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos h]; exact zero_le_one
  simp [expNegInvGlue,h.not_ge,h.le]

theorem slope_bound : ∃ M, ∀ t, |deriv expNegInvGlue t| ≤ M := by
  obtain ⟨C,j⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 1,fun t => ?_⟩
  rcases le_or_gt t 0 with p|p
  · simp [slope,expNegInvGlue.zero_of_nonpos p]
  rcases le_or_gt t 1 with q|q
  · exact (j t ⟨p.le,q⟩).trans (le_max_left _ _)
  rw [slope,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ q.le))).trans ((bounded t).trans (le_max_right _ _))

theorem estimate {x δ : ℝ} (h : x ≤ δ) : expNegInvGlue x ≤ δ^2 * deriv expNegInvGlue x := by
  rcases le_or_gt x 0 with i|i
  · rw [expNegInvGlue.zero_of_nonpos i]
    exact mul_nonneg (sq_nonneg _) (nonneg x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ i.le h 2) (nonneg x))
  rw [slope,← mul_assoc,← mul_pow,mul_inv_cancel₀ i.ne',one_pow,one_mul]

end Glue

end
end LiYau.Envelope
