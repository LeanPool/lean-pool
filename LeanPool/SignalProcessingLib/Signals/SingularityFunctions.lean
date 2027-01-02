/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Jumps
public import LeanPool.SignalProcessingLib.Systems.CTConvolution

/-!
# Singularity functions in continuous time

Successive weak differentiation relates the unit parabolic, unit ramp, unit
step, Dirac impulse, and unit doublet. Running integrals realized via
convolution with `ctStep` invert the chain from step to ramp to parabolic.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- The unit doublet at `a`, acting on `C¹` test functions as `-φ'(a)`. -/
def ctDoublet (a : ℝ) : CTSignal ℝ → ℝ := fun φ => -deriv φ a

/-- The unit ramp starting at `a`. -/
def ctRamp (a : ℝ) : CTSignal ℝ := switchedLine a 0 1

/-- The unit parabolic function `(1/2)(t - a)²` for `t ≥ a`. -/
def ctParabolic (a : ℝ) : CTSignal ℝ :=
  (Set.Ici a).indicator (fun t => (1 / 2 : ℝ) * (t - a) ^ 2)

/-- Action of the second distributional derivative on compactly supported `C²` tests. -/
def HasWeakSecondDerivative (x : CTSignal ℝ) (D : CTSignal ℝ → ℝ) : Prop :=
  ∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    Integrable (fun t => x t * deriv (deriv φ) t) ∧
      (∫ t, x t * deriv (deriv φ) t) = D φ

/-- The weak derivative of the unit parabolic is the unit ramp. -/
theorem ctParabolic_weak_derivative (a : ℝ) :
    HasWeakDerivative (ctParabolic a) (fun φ => ∫ t, ctRamp a t * φ t) := by
  intro φ hφ hc
  let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (t - a) ^ 2
  let g' : ℝ → ℝ := fun t => t - a
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    have h1 : HasDerivAt (fun u => (u - a) ^ 2) (2 * (t - a) ^ 1 * 1) t :=
      ((hasDerivAt_id' t).sub_const a).pow 2
    convert h1.const_mul (1 / 2 : ℝ) using 1
    dsimp only [g']
    ring
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg' : Continuous g' := by fun_prop
  have hi : Integrable (g * deriv φ) :=
    (hg.mul (hφ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hc.deriv.mul_left
  have hj : Integrable (g' * φ) :=
    (hg'.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hzero : Tendsto (g * φ) (𝓝[>] a) (𝓝 (0 : ℝ)) := by
    have ha : (g * φ) a = 0 := by simp [g]
    rw [← ha]
    exact ((hg.mul hφ.continuous).continuousAt).continuousWithinAt
  have htop : Tendsto (g * φ) atTop (𝓝 0) := by
    have hw : HasCompactSupport (g * φ) := hc.mul_left
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hw
    exact (hw.filter_mono atTop_le_cocompact).tendsto
  have he := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ => hd t) (fun t _ => (hφ.differentiable one_ne_zero t).hasDerivAt)
    hi.integrableOn hj.integrableOn hzero htop
  have hfun : (fun t => ctParabolic a t * deriv φ t) = (Set.Ici a).indicator (g * deriv φ) := by
    funext t
    simp only [ctParabolic, Set.indicator, g, ite_mul, zero_mul, Pi.mul_apply]
  have hramp : (fun t => ctRamp a t * φ t) = (Set.Ici a).indicator (g' * φ) := by
    funext t
    simp only [ctRamp, switchedLine, Set.indicator, g', zero_add, one_mul, ite_mul, zero_mul,
      Pi.mul_apply]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  refine ⟨hi.indicator measurableSet_Ici, ?_⟩
  dsimp only
  rw [hramp, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  simp only [Pi.mul_apply] at he ⊢
  linarith

/-- The weak derivative of the unit ramp is the shifted unit step. -/
theorem ctRamp_weak_derivative (a : ℝ) :
    HasWeakDerivative (ctRamp a) (fun φ => ∫ t, shift a ctStep t * φ t) := by
  intro φ hφ hc
  obtain ⟨hi, he⟩ := ramp_derivative a φ hφ hc
  refine ⟨hi, he.trans ?_⟩
  dsimp only
  have hind : (fun t => shift a ctStep t * φ t) = (Set.Ici a).indicator φ := by
    funext t
    by_cases h : a ≤ t <;> simp [shift, ctStep, Set.indicator, sub_nonneg, h]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- The second weak derivative of the unit step is the unit doublet. -/
theorem ctStep_weak_second_derivative (a : ℝ) :
    HasWeakSecondDerivative (shift a ctStep) (ctDoublet a) := by
  intro φ hφ hc
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2
  have hc1 : HasCompactSupport (deriv φ) := hc.deriv
  have he := ctStep_weak_derivative a hφ1 hc1
  have hi : Integrable (fun t => shift a ctStep t * deriv (deriv φ) t) := by
    have hind : (fun t => shift a ctStep t * deriv (deriv φ) t) =
        (Set.Ici a).indicator (deriv (deriv φ)) := by
      funext t
      by_cases h : a ≤ t <;> simp [shift, ctStep, Set.indicator, sub_nonneg, h]
    rw [hind]
    exact ((hφ1.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc1.deriv).indicator
      measurableSet_Ici
  refine ⟨hi, ?_⟩
  have hs := ctImpulse_sift (deriv φ) a
  rw [ctDoublet]
  linarith

/-- Convolving two unit steps produces the unit ramp. -/
theorem hasCTConv_ctStep_ctStep : HasCTConv ctStep ctStep (ctRamp 0) := by
  intro t
  have hcas := hasCTConvAt_of_causal
    (x := ctStep) (h := ctStep)
    (fun τ hτ => by simp [ctStep, not_le.mpr hτ])
    (fun τ hτ => by simp [ctStep, not_le.mpr hτ]) t
  by_cases ht : 0 ≤ t
  · have hval : ∀ τ ∈ Set.Icc 0 t, ctStep τ * ctStep (t - τ) = 1 := by
      intro τ hτ
      simp only [Set.mem_Icc] at hτ
      simp [ctStep, hτ.1, sub_nonneg.mpr hτ.2]
    have hi_on : IntegrableOn (fun τ => ctStep τ * ctStep (t - τ)) (Set.Icc 0 t) := by
      refine (integrableOn_const measure_Icc_lt_top.ne).congr_fun
        (fun τ hτ => (hval τ hτ).symm) measurableSet_Icc
    refine ⟨(hcas.2 ht).1.mp hi_on, ?_⟩
    rw [(hcas.2 ht).2, setIntegral_congr_fun measurableSet_Icc hval,
      setIntegral_const, Real.volume_real_Icc_of_le ht, sub_zero, smul_eq_mul, mul_one]
    simp [ctRamp, switchedLine, ht]
  · have hlt : t < 0 := lt_of_not_ge ht
    have hramp : ctRamp 0 t = 0 := by simp [ctRamp, switchedLine, not_le.mpr hlt]
    rw [hramp]
    exact hcas.1 hlt

/-- Convolving the unit ramp with the unit step produces the unit parabolic. -/
theorem hasCTConv_ctRamp_ctStep : HasCTConv (ctRamp 0) ctStep (ctParabolic 0) := by
  intro t
  have hcas := hasCTConvAt_of_causal
    (x := ctRamp 0) (h := ctStep)
    (fun τ hτ => by simp [ctRamp, switchedLine, not_le.mpr hτ])
    (fun τ hτ => by simp [ctStep, not_le.mpr hτ]) t
  by_cases ht : 0 ≤ t
  · have hval : ∀ τ ∈ Set.Icc 0 t, ctRamp 0 τ * ctStep (t - τ) = τ := by
      intro τ hτ
      simp only [Set.mem_Icc] at hτ
      simp [ctRamp, switchedLine, ctStep, hτ.1, sub_nonneg.mpr hτ.2]
    have hi_on : IntegrableOn (fun τ => ctRamp 0 τ * ctStep (t - τ)) (Set.Icc 0 t) := by
      refine (ContinuousOn.integrableOn_Icc continuous_id.continuousOn).congr_fun
        (fun τ hτ => (hval τ hτ).symm) measurableSet_Icc
    refine ⟨(hcas.2 ht).1.mp hi_on, ?_⟩
    rw [(hcas.2 ht).2, setIntegral_congr_fun measurableSet_Icc hval,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht, integral_id]
    simp only [ctParabolic, Set.indicator, Set.mem_Ici, ht, ↓reduceIte, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  · have hlt : t < 0 := lt_of_not_ge ht
    have hpar : ctParabolic 0 t = 0 := by simp [ctParabolic, Set.indicator, not_le.mpr hlt]
    rw [hpar]
    exact hcas.1 hlt

end

end SignalProcessingLib
