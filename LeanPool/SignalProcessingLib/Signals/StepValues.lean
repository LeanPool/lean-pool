/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.ImpulseLimits
public import LeanPool.SignalProcessingLib.Signals.Sampling

/-!
# Values at jumps

Lebesgue integration and weak differentiation ignore the chosen point value.
A point mass and an aligned sample see it. Finite-width pulses approaching the
jump from different sides need not agree on a discontinuous test.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- A unit step with an explicitly selected value at the origin. -/
def stepWith (c : ℝ) : CTSignal ℝ := fun t => if t = 0 then c else ctStep t

theorem stepWith_one : stepWith 1 = ctStep := by
  funext t
  by_cases ht : t = 0 <;> simp [stepWith, ht]

theorem stepWith_ae (c : ℝ) : stepWith c =ᵐ[volume] ctStep := by
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with t ht
  simp [stepWith, ht]

theorem stepWith_weak_derivative (c : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    -(∫ t, stepWith c t * deriv φ t) = φ 0 := by
  have he : (fun t => stepWith c t * deriv φ t) =ᵐ[volume]
      (fun t => ctStep t * deriv φ t) := by
    filter_upwards [stepWith_ae c] with t ht
    rw [ht]
  rw [integral_congr_ae he]
  simpa only [shift_zero, ctImpulse_sift] using ctStep_weak_derivative 0 hφ hc

theorem stepWith_dirac (c : ℝ) : (∫ t, stepWith c t ∂ctImpulse 0) = c := by
  rw [ctImpulse_sift]
  simp [stepWith]

theorem sample_stepWith_zero (c τ : ℝ) : sample τ (stepWith c) 0 = c := by
  simp [sample, stepWith]

/-- An impulse approximation to the right of the jump sees the right-hand value. -/
theorem right_rectangle_step {ε : ℝ} (hε : 0 < ε) :
    (∫ t, impulseApprox 0 ε t * ctStep t) = 1 := by
  have he : (fun t => impulseApprox 0 ε t * ctStep t) = impulseApprox 0 ε := by
    funext t
    by_cases ht : 0 ≤ t
    · simp [ctStep, ht]
    · simp [impulseApprox, ctPulse, Set.indicator, ht]
  rw [he, impulseApprox_area 0 hε]

/-- A reflected rectangle gives zero against the same step, despite having the
same weak limit on continuous tests. -/
theorem left_rectangle_step {ε : ℝ} (_hε : 0 < ε) :
    (∫ t, impulseApprox (-ε) ε t * ctStep t) = 0 := by
  have he (t : ℝ) : impulseApprox (-ε) ε t * ctStep t = 0 := by
    by_cases ht : 0 ≤ t
    · simp [impulseApprox, shift, ctPulse, Set.indicator, not_lt.mpr ht]
    · simp [ctStep, ht]
  simp only [he, integral_zero]

/-- Continuous tests give the same weak limit from the left and the right. -/
theorem left_rectangle_weak {φ : CTSignal ℝ} (hφ : Continuous φ) :
    Tendsto (fun ε => ∫ t, impulseApprox (-ε) ε t * φ t) (𝓝[>] 0) (𝓝 (φ 0)) := by
  have hd : HasDerivAt (fun b => ∫ t in (0 : ℝ)..b, φ t) (φ 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  have hn : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using ((continuous_neg.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact neg_ne_zero.mpr (show 0 < ε from hε).ne'
  refine (hd.tendsto_slope_zero.comp hn).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [impulseApprox_test (-ε) hε, neg_add_cancel, intervalIntegral.integral_symm 0 (-ε)]
  simp [Function.comp_apply]

/-- Derive the absolute Jacobian of a scaled impulse by passing to the limit
from ordinary rectangles. Negative time scales are included. -/
theorem scaled_impulseApprox_weak {c : ℝ} (hc : c ≠ 0) {φ : CTSignal ℝ} (hφ : Continuous φ) :
    Tendsto (fun ε => ∫ t, impulseApprox 0 ε (c * t) * φ t) (𝓝[>] 0)
      (𝓝 (φ 0 / |c|)) := by
  have h := (impulseApprox_weak 0 (φ := fun t => φ (t / c))
    (hφ.comp (continuous_id.div_const c))).const_mul |c⁻¹|
  rw [ctImpulse_sift, zero_div, abs_inv, inv_mul_eq_div] at h
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  have he := Measure.integral_comp_mul_left (fun t => impulseApprox 0 ε t * φ (t / c)) c
  simpa only [mul_div_cancel_left₀ _ hc, smul_eq_mul, abs_inv] using he.symm

end

end SignalProcessingLib
