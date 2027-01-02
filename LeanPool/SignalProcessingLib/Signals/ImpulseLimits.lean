/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Pulses
public import LeanPool.SignalProcessingLib.Signals.EnergyTransforms
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Approximating the Dirac measure

The rectangle starts at `a`, has width `ε > 0` and area one. Its integrals against
continuous tests converge to the action of a Dirac measure. Its squared norm
diverges. The two statements concern different notions of convergence.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Unit-area rectangle for positive widths. -/
def impulseApprox (a ε : ℝ) : CTSignal ℝ := ε⁻¹ • shift a (ctPulse ε)

theorem pulse_integral (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (φ : CTSignal ℝ) :
    (∫ t, shift a (ctPulse ε) t * φ t) = ∫ t in a..a + ε, φ t := by
  have he : (fun t => shift a (ctPulse ε) t * φ t) =
      (Set.Ico a (a + ε)).indicator φ := by
    funext t
    simp only [shift, ctPulse, Set.indicator, Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add,
      add_comm ε a, ite_mul, one_mul, zero_mul]
  rw [he, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hε)]

theorem impulseApprox_test (a : ℝ) {ε : ℝ} (hε : 0 < ε) (φ : CTSignal ℝ) :
    (∫ t, impulseApprox a ε t * φ t) = ε⁻¹ * ∫ t in a..a + ε, φ t := by
  simp only [impulseApprox, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, pulse_integral a hε.le]

theorem impulseApprox_area (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ t, impulseApprox a ε t) = 1 := by
  simpa [intervalIntegral.integral_const, hε.ne'] using
    impulseApprox_test a hε (fun _ => 1)

theorem impulseApprox_energy (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasCTEnergy (impulseApprox a ε) ε⁻¹ := by
  have he := ((ctPulse_energy hε.le).shifted a).scaled ε⁻¹
  rw [Real.norm_eq_abs, sq_abs, show (ε⁻¹) ^ 2 * ε = ε⁻¹ by field_simp] at he
  exact he

/-- The energy of a unit-area rectangular approximation eventually exceeds any budget. -/
theorem impulseApprox_energy_unbounded (a B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E, HasCTEnergy (impulseApprox a ε) E ∧ B < E := by
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually
    (eventually_gt_atTop B)] with ε hε hB
  exact ⟨ε⁻¹, impulseApprox_energy a hε, hB⟩

/-- Weak convergence tested against any continuous real function. The test need
not be globally integrable since the approximants have compact support. -/
theorem impulseApprox_weak (a : ℝ) {φ : CTSignal ℝ} (hφ : Continuous φ) :
    Tendsto (fun ε => ∫ t, impulseApprox a ε t * φ t) (𝓝[>] 0)
      (𝓝 (∫ t, φ t ∂ctImpulse a)) := by
  rw [ctImpulse_sift]
  have hd : HasDerivAt (fun b => ∫ t in a..b, φ t) (φ a) a :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [impulseApprox_test a hε, intervalIntegral.integral_same, sub_zero, smul_eq_mul]

/-- A pulse has one positive and one negative jump in its distributional derivative. -/
theorem shifted_pulse_weak_derivative (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    -(∫ t, shift a (ctPulse ε) t * deriv φ t) =
      (∫ t, φ t ∂ctImpulse a) - ∫ t, φ t ∂ctImpulse (a + ε) := by
  rw [pulse_integral a hε, ctImpulse_sift, ctImpulse_sift,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hφ.differentiable one_ne_zero t).hasDerivAt)
      ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _), neg_sub]

end

end SignalProcessingLib
