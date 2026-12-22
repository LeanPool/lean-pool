/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Sheaves.Presheaf

/-! # A smooth increasing test of the positive part and its primitive -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
namespace DiffusionSymbol
namespace Comparison

/-- A smooth transition from zero to the identity ramp. -/
def ramp (r : ℝ) := r * Real.smoothTransition r
/-- The primitive of the smoothed ramp, normalized at zero. -/
def potential (r : ℝ) := ∫ a in (0:ℝ)..r, ramp a

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  contDiff_id.mul Real.smoothTransition.contDiff

theorem ramp_zero {r : ℝ} (h : r ≤ 0) : ramp r = 0 := by
  simp [ramp,Real.smoothTransition.zero_of_nonpos h]

theorem ramp_nonneg (r : ℝ) : 0 ≤ ramp r := by
  rcases le_total r 0 with h|h
  · exact (ramp_zero h).ge
  exact mul_nonneg h (Real.smoothTransition.nonneg _)

theorem ramp_deriv (r : ℝ) : Real.smoothTransition r ≤ deriv ramp r := by
  rcases lt_or_ge r 0 with h|h
  · have a : ramp =ᶠ[𝓝 r] fun _ => 0 :=
      (gt_mem_nhds h).mono fun _ m => ramp_zero m.le
    rw [a.deriv_eq,deriv_const,Real.smoothTransition.zero_of_nonpos h.le]
  have z := (hasDerivAt_id' r).fun_mul
    ((show ContDiff ℝ ∞ Real.smoothTransition from
      Real.smoothTransition.contDiff).differentiable (by simp) r).hasDerivAt
  change _ ≤ deriv (fun x => x * Real.smoothTransition x) r
  rw [z.deriv,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg h Real.smoothTransition.monotone.deriv_nonneg)

theorem potential_has (r : ℝ) : HasDerivAt potential (ramp r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (ramp_smooth.continuous.intervalIntegrable _ _)
    (ramp_smooth.continuous.stronglyMeasurableAtFilter _ _)
    ramp_smooth.continuous.continuousAt

theorem potential_cont : Continuous potential := continuous_iff_continuousAt.mpr
  fun r => (potential_has r).continuousAt

theorem potential_zero {r : ℝ} (h : r ≤ 0) : potential r = 0 := by
  rw [potential,intervalIntegral.integral_symm,intervalIntegral.integral_of_le h]
  rw [neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact ramp_zero hy.2

theorem potential_mono : Monotone potential := by
  apply monotone_of_deriv_nonneg (fun x => (potential_has x).differentiableAt)
  intro x
  rw [(potential_has x).deriv]
  exact ramp_nonneg _

theorem potential_nonneg (r : ℝ) : 0 ≤ potential r := by
  rcases le_total r 0 with h|h
  · exact (potential_zero h).ge
  exact (potential_zero le_rfl).ge.trans (potential_mono h)

theorem potential_pos {r : ℝ} (h : 0 < r) : 0 < potential r := by
  apply intervalIntegral.integral_pos h
    ramp_smooth.continuous.continuousOn (fun x _ => ramp_nonneg x)
  exact ⟨r,right_mem_Icc.mpr h.le,mul_pos h (Real.smoothTransition.pos_of_pos h)⟩

end Comparison
end DiffusionSymbol
end
end LiYau
