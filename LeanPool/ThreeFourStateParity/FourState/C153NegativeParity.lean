/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153Eq21
/-! # Exact negative-parity formula and limit for the literal C153 process -/

@[expose] public section

noncomputable section
open scoped lp NNReal Topology Matrix.Norms.Operator
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- The exact point z = −1 of the original unit circle. -/
theorem parity_point_norm : ‖(-1 : ℂ)‖ = 1 := by simp

/-- Parity is a Fourier observation of the original integer mass, not a
replacement sign-testing law. -/
def parityFourier (f : Mass) : ℂ := massFourier (-1) parity_point_norm f

/-- The printed q=(M−h)/(M+h) at h=s and M=s³. -/
def parityQ (s : ℝ≥0) : ℝ :=
  (((s ^ 3 : ℝ≥0) : ℝ) - (s : ℝ)) / attemptRate s

/-- Exact fast time-one parity factor in D.4. -/
def fastParityFactor (s : ℝ≥0) : ℝ :=
  parityQ s ^ 2 + (1 - parityQ s ^ 2) * Real.exp (-attemptRate s)

theorem parityQ_eq {s : ℝ≥0} (hs : 0 < s) :
    parityQ s = 1 - 2 * familyP s := by
  have ha : 0 < attemptRate s := by unfold attemptRate; positivity
  unfold parityQ familyP
  change _ = 1 - 2 * ((s : ℝ) / attemptRate s)
  field_simp [ha.ne']
  unfold attemptRate
  ring

theorem fastParityFactor_eq_reset {s : ℝ≥0} (hs : 0 < s) :
    fastParityFactor s = (1 - 4 * familyU s) + 4 * familyU s * Real.exp (-attemptRate s) := by
  rw [fastParityFactor, parityQ_eq hs, familyU]
  ring

/-- The slow time-one observation has the exact negative parity of D.4.
Both slow exponents agree at this endpoint. -/
theorem slow_timeOne_parity :
    parityFourier (slowLaw 1) = (-(Real.exp (-Real.pi)) : ℂ) := by
  have h₁ : Complex.exp ((Real.pi : ℂ) * (Complex.I - 1)) =
      -((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    rw [mul_sub, mul_one, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I,
      neg_one_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  have h₂ : Complex.exp ((Real.pi : ℂ) * (Complex.I - 1) - 2 * (Real.pi : ℂ) * Complex.I) =
      -((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (Complex.I - 1) - 2 * (Real.pi : ℂ) * Complex.I =
      -((Real.pi : ℂ) * Complex.I) + (-(Real.pi : ℂ)) by ring,
      Complex.exp_add, Complex.exp_neg_pi_mul_I, neg_one_mul, Complex.ofReal_exp,
      Complex.ofReal_neg]
  unfold parityFourier
  rw [slowLaw_physical_spectra 1 parity_point_norm Complex.I_ne_zero Complex.I_sq]
  simp only [slowEta, slowLead, NNReal.coe_one, Complex.ofReal_one, one_mul, add_neg_cancel,
    zero_div, zero_sub, h₁, h₂]
  ring

/-- The actual reset law, at the literal z=−1, has exactly the printed
fast factor, using its nonvanishing root w=1. -/
theorem fast_timeOne_parity {s : ℝ≥0} (hs : 0 < s) :
    parityFourier (fastLaw s (s ^ 3) 1) = (fastParityFactor s : ℂ) := by
  have h := fastLaw_physical_spectra hs (pow_pos hs 3) 1 (z := -1) (w := 1)
    parity_point_norm one_ne_zero (by norm_num)
  change parityFourier (fastLaw s (s ^ 3) 1) =
    (1 + fastEta (familyP s) (-1) 1) *
      Complex.exp (((1 : ℝ≥0) : ℝ) * fastLead (attemptRate s) 1) -
      fastEta (familyP s) (-1) 1 *
        Complex.exp (((1 : ℝ≥0) : ℝ) * (fastLead (attemptRate s) 1 - (attemptRate s : ℂ) * 1)) at h
  rw [h, fastParityFactor_eq_reset hs]
  simp [fastEta, fastLead, familyU]
  ring

/-- Characteristic value p₁,ₛ(−1) of the actual stationary process from
(22), exactly the law used in the upper and lower TV theorems. -/
def timeOneParity (s : ℝ≥0) : ℂ := parityFourier (jointLaw s 1)

theorem timeOneParity_eq_observed_generator {s : ℝ≥0} (hs : 0 < s) :
    timeOneParity s =
      jointObserve (familyP s) (NormedSpace.exp (fourStateGenerator s (-1))) := by
  unfold timeOneParity parityFourier
  simpa only [NNReal.coe_one, Complex.ofReal_one, one_smul] using
    jointLaw_fourier_eq22 hs 1 parity_point_norm

/-- Exact stationary four-state parity at every positive s. The additional
independent Poisson channel mentioned later in D.4 is not used here. -/
theorem timeOneParity_eq {s : ℝ≥0} (hs : 0 < s) :
    timeOneParity s = ((-Real.exp (-Real.pi) * fastParityFactor s : ℝ) : ℂ) := by
  rw [timeOneParity, parityFourier, jointLaw, fourier_conv parity_point_norm]
  change parityFourier (slowLaw 1) * parityFourier (fastLaw s (s ^ 3) 1) = _
  rw [slow_timeOne_parity, fast_timeOne_parity hs, Complex.ofReal_mul, Complex.ofReal_neg]

theorem fastParityFactor_pos {s : ℝ≥0} (hs : 0 < s) : 0 < fastParityFactor s := by
  have hp₀ : 0 < familyP s := by rw [familyP_eq hs]; positivity
  have hp₁ : familyP s < 1 := by
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    rw [familyP_eq hs]
    apply (div_lt_one (by positivity)).mpr
    linarith [sq_pos_of_pos hsR]
  have hu : 0 < familyU s := mul_pos hp₀ (sub_pos.mpr hp₁)
  have hu' : 0 ≤ 1 - 4 * familyU s := by unfold familyU; nlinarith [sq_nonneg (familyP s - 1 / 2)]
  rw [fastParityFactor_eq_reset hs]
  exact add_pos_of_nonneg_of_pos hu' (by positivity)

theorem timeOneParity_negative {s : ℝ≥0} (hs : 0 < s) : (timeOneParity s).re < 0 := by
  rw [timeOneParity_eq hs, Complex.ofReal_re]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (fastParityFactor_pos hs)

theorem fastParityFactor_limit : Tendsto fastParityFactor atTop (𝓝 1) := by
  have hsr : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ha : Tendsto attemptRate atTop atTop :=
    tendsto_atTop_mono (fun s ↦ le_add_of_nonneg_right (by positivity)) hsr
  have hE := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ha)
  have hU := familyU_limit.const_mul 4
  have h := (hU.const_sub 1).add (hU.mul hE)
  simp only [mul_zero, sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with s hs
  exact (fastParityFactor_eq_reset ((by norm_num : (0 : ℝ≥0) < 1).trans_le hs)).symm

/-- The exact D.4 negative-parity limit for the original four-state
stationary process, in the complex-valued Fourier transform. -/
theorem theorem6_negative_parity_limit :
    Tendsto timeOneParity atTop (𝓝 (-(Real.exp (-Real.pi) : ℂ))) := by
  have h := (fastParityFactor_limit.const_mul (-Real.exp (-Real.pi)))
  simp only [mul_one] at h
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  rw [Complex.ofReal_neg] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with s hs
  exact (timeOneParity_eq ((by norm_num : (0 : ℝ≥0) < 1).trans_le hs)).symm

/-- The same exact limit literally in the observed exponential of (22). -/
theorem theorem6_negative_parity_limit_eq22 :
    Tendsto (fun s : ℝ≥0 ↦
      jointObserve (familyP s) (NormedSpace.exp (fourStateGenerator s (-1)))) atTop
      (𝓝 (-(Real.exp (-Real.pi) : ℂ))) := by
  apply theorem6_negative_parity_limit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with s hs
  exact timeOneParity_eq_observed_generator ((by norm_num : (0 : ℝ≥0) < 1).trans_le hs)

end C153.SharpWitness
