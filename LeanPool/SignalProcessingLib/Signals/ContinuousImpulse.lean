/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The continuous step and the Dirac impulse

The unit step is right-continuous. The impulse is a measure. Its relation to
the derivative of the step is tested against compactly supported `C¹` functions.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory

noncomputable section

/-- Unit step with `u(0) = 1`. -/
def ctStep : CTSignal ℝ := fun t => if 0 ≤ t then 1 else 0

/-- Unit point mass at time `a`. -/
def ctImpulse (a : ℝ) : Measure ℝ := Measure.dirac a

@[simp] theorem ctStep_zero : ctStep 0 = 1 := by simp [ctStep]

/-- Sampling the step at positive spacing preserves the value at the jump. -/
theorem sample_ctStep {τ : ℝ} (hτ : 0 < τ) (n : ℤ) :
    sample τ ctStep n = if 0 ≤ n then 1 else 0 := by
  simp [sample, ctStep, mul_nonneg_iff_of_pos_right hτ]

/-- Sifting works also for complex-valued and Banach-space-valued test signals. -/
theorem ctImpulse_sift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (x : CTSignal V) (a : ℝ) :
    (∫ t, x t ∂ctImpulse a) = x a :=
  integral_dirac x a

/-- The translated step is the cumulative mass of the translated impulse. -/
theorem ctStep_cumulative (a t : ℝ) :
    (ctImpulse a).real (Set.Iic t) = shift a ctStep t := by
  by_cases h : a ≤ t <;>
    simp [Measure.real, ctImpulse, Set.indicator, shift, ctStep,
      sub_nonneg, h]

/-- Weak derivative identity at an arbitrary jump. The sign comes from integration by parts. -/
theorem ctStep_weak_derivative (a : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    -(∫ t, shift a ctStep t * deriv φ t) = ∫ t, φ t ∂ctImpulse a := by
  have hi : (fun t => shift a ctStep t * deriv φ t) = (Set.Ici a).indicator (deriv φ) := by
    funext t
    by_cases h : a ≤ t <;> simp [shift, ctStep, Set.indicator, sub_nonneg, h]
  rw [hi, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    HasCompactSupport.integral_Ioi_deriv_eq hφ hc, ctImpulse_sift, neg_neg]

end

end SignalProcessingLib
