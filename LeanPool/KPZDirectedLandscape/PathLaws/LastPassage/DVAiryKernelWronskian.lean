/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryOneTimeKernelDerivatives
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourODE
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # DV airy kernel wronskian -/

@[expose] public section

namespace PathLaws
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

private theorem airy_deriv (x : ℝ) :
    HasDerivAt physicalAiryProfile (deriv physicalAiryProfile x) x := by
  have h := (hasDerivAt_airyContour_physical x).2.2
  change HasDerivAt physicalAiryProfile _ x at h
  rw [h.deriv]
  exact h

private theorem airy_ode (x : ℝ) :
    HasDerivAt (deriv physicalAiryProfile) (x * physicalAiryProfile x) x := by
  exact (hasDerivAt_deriv_airyContour_physical x).2.2.2

private theorem decay (f : ℝ → ℝ) (C : ℝ)
    (hf : ∀ x, |f x| ≤ C * Real.exp (-x)) : Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards with x
    simpa only [Real.norm_eq_abs] using hf x
  · simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

private theorem profile_decay : Tendsto physicalAiryProfile atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := physicalAiryProfile_exp_bound.2.2
  exact decay _ C h

private theorem derivative_decay : Tendsto (deriv physicalAiryProfile) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := physicalAiryProfile_deriv_exp_bound.2.2
  exact decay _ C h

private theorem weighted_profile_decay :
    Tendsto (fun x => x * physicalAiryProfile x) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := physicalAiryProfile_exp_bound.2.2
  refine squeeze_zero_norm' (a := fun x : ℝ => C * x * Real.exp (-x)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left (h x) hx
  · have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
    convert ht using 1
    · ext x; simp only [pow_one]; ring
    · simp only [mul_zero]

private theorem kernel_zero (x y : ℝ) : physicalAirySpectralKernel 0 x y =
    ∫ u in Ioi 0, physicalAiryProfile (x + u) * physicalAiryProfile (y + u) := by
  simp only [physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
    Real.exp_zero, one_mul]

/-- Dauvergne–Virág §5, Lemmas 5.1–5.2 give count-moment bounds. This
Wronskian identity is an analytic derivation from the Airy ODE and decay. -/
theorem physical_airy_kernel_wronskian (x y : ℝ) (hxy : x ≠ y) :
    IntegrableOn (fun u => physicalAiryProfile (x + u) * physicalAiryProfile (y + u)) (Ioi 0) ∧
    physicalAirySpectralKernel 0 x y =
      (physicalAiryProfile x * deriv physicalAiryProfile y -
        deriv physicalAiryProfile x * physicalAiryProfile y) / (x - y) := by
  let A := physicalAiryProfile
  let W := fun u : ℝ => deriv A (x + u) * A (y + u) - A (x + u) * deriv A (y + u)
  have hi := (physicalAirySpectralKernel_zero_derivatives x y).1
  refine ⟨hi, ?_⟩
  -- Differentiate the shifted Wronskian and cancel its first derivative terms.
  have hd (u : ℝ) : HasDerivAt W ((x-y) * (A (x+u) * A (y+u))) u := by
    have hx := (airy_deriv (x+u)).comp u ((hasDerivAt_id u).const_add x)
    have hy := (airy_deriv (y+u)).comp u ((hasDerivAt_id u).const_add y)
    have hdx := (airy_ode (x+u)).comp u ((hasDerivAt_id u).const_add x)
    have hdy := (airy_ode (y+u)).comp u ((hasDerivAt_id u).const_add y)
    convert (hdx.mul hy).sub (hx.mul hdy) using 1
    · ext t; rfl
    · dsimp [A, Function.comp_def]; ring
  -- Both factors decay at the upper endpoint.
  have ht : Tendsto W atTop (𝓝 0) := by
    have hx : Tendsto (fun u : ℝ => x + u) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (b - x)] with u hu
      linarith
    have hy : Tendsto (fun u : ℝ => y + u) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (b - y)] with u hu
      linarith
    simpa only [W, A, Function.comp_def, mul_zero, sub_zero] using
      ((derivative_decay.comp hx).mul (profile_decay.comp hy)).sub
        ((profile_decay.comp hx).mul (derivative_decay.comp hy))
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) (hi.const_mul (x-y)) ht
  rw [integral_const_mul] at hint
  rw [kernel_zero]
  dsimp [W, A] at hint
  simp only [add_zero, zero_sub] at hint
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).2
  linarith

/-- Dauvergne–Virág §5, Lemmas 5.1–5.2 give count-moment bounds. This
diagonal energy identity is a separate analytic derivation from the Airy ODE. -/
theorem physical_airy_kernel_diagonal (x : ℝ) :
    IntegrableOn (fun u => physicalAiryProfile (x + u) ^ 2) (Ioi 0) ∧
    physicalAirySpectralKernel 0 x x =
      deriv physicalAiryProfile x ^ 2 - x * physicalAiryProfile x ^ 2 := by
  let A := physicalAiryProfile
  let E := fun u : ℝ => deriv A (x+u)^2 - (x+u)*A (x+u)^2
  have hi : IntegrableOn (fun u => A (x+u)^2) (Ioi 0) := by
    simpa only [pow_two] using (physicalAirySpectralKernel_zero_derivatives x x).1
  refine ⟨hi, ?_⟩
  -- The ODE gives the derivative of the diagonal energy.
  have hd (u : ℝ) : HasDerivAt E (-(A (x+u)^2)) u := by
    have hx := (airy_deriv (x+u)).comp u ((hasDerivAt_id u).const_add x)
    have hdx := (airy_ode (x+u)).comp u ((hasDerivAt_id u).const_add x)
    convert (hdx.pow 2).sub (((hasDerivAt_id u).const_add x).mul (hx.pow 2)) using 1
    · ext t; rfl
    · dsimp [A, Function.comp_def]; ring
  -- Exponential decay also kills the linear factor in the energy.
  have ht : Tendsto E atTop (𝓝 0) := by
    have hx : Tendsto (fun u : ℝ => x + u) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (b - x)] with u hu
      linarith
    have h := ((derivative_decay.comp hx).pow 2).sub
      ((weighted_profile_decay.comp hx).mul (profile_decay.comp hx))
    convert h using 1
    · ext t; dsimp [E, A, Function.comp_def]; ring
    · norm_num
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hi.neg ht
  rw [integral_neg] at hint
  rw [kernel_zero]
  dsimp [E, A] at hint
  simp only [add_zero, zero_sub] at hint
  simp only [pow_two] at hint ⊢
  linarith

end
end PathLaws
