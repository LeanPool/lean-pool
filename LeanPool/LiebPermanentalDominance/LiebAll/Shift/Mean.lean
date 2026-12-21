/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic.Linarith

/-! # A mean-square estimate for the phase of a complex shift -/

public section
namespace Lieb.Shift
open MeasureTheory Real Set

/-- Lebesgue measure restricted to one full phase period. -/
@[expose] noncomputable def arc : Measure ℝ := volume.restrict (Ioc 0 (2*π))

instance : IsFiniteMeasure arc := by unfold arc; infer_instance

/-- The unit complex factor associated with the phase angle t. -/
@[expose] noncomputable def phase := circleMap 0 1

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by simp [phase]

theorem arc_const (a : ℝ) : ∫ _t, a ∂arc = 2*π*a := by
  simp [arc, Measure.real, Real.volume_Ioc, pi_pos.le]

theorem phase_int {E : Type} [NormedAddCommGroup E] (f : ℂ → E) (hf : Continuous f) :
    Integrable (fun t => f (phase t)) arc := by
  apply ContinuousOn.integrableOn_Icc (a := 0) (b := 2*π) _ |>.mono_set Ioc_subset_Icc_self
  exact (hf.comp (continuous_circleMap _ _)).continuousOn

theorem mean (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hz : f 0 = 1) :
    2*π ≤ ∫ t, ‖f (phase t)‖^2 ∂arc := by
  have h : DiffContOnCl ℂ f (Metric.ball 0 |(1:ℝ)|) := hf.diffContOnCl
  have he := h.circleAverage
  rw [circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le, hz] at he
  have he' : ∫ t, f (phase t) ∂arc = ((2*π : ℝ) : ℂ) := by
    rw [inv_smul_eq_iff₀ two_pi_pos.ne'] at he
    simpa only [Complex.real_smul, mul_one, arc, phase] using he
  have hi := phase_int _ hf.continuous
  have hr : ∫ t, (f (phase t)).re ∂arc = 2*π :=
    (integral_re hi).trans (congrArg Complex.re he')
  have hir : Integrable (fun t => (f (phase t)).re) arc := hi.re
  have hle := integral_mono ((hir.const_mul (2:ℝ)).sub (integrable_const (1:ℝ)))
    (phase_int (fun z => ‖f z‖^2) (hf.continuous.norm.pow 2)) (fun t => by
      change 2 * (f (phase t)).re - 1 ≤ ‖f (phase t)‖^2
      rw [Complex.sq_norm, Complex.normSq_apply]
      linarith [sq_nonneg ((f (phase t)).re - 1), sq_nonneg (f (phase t)).im])
  change (∫ t, 2 * (f (phase t)).re - 1 ∂arc) ≤ _ at hle
  rw [integral_sub (hir.const_mul _) (integrable_const _), integral_const_mul, hr, arc_const] at hle
  linarith

end Lieb.Shift
