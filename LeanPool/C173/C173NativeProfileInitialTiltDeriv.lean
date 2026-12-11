/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173PosteriorPhysicalSegment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! # Exact normalized one-sided Gibbs tangent against bounded initial tests -/
@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace C173.Call47

variable {X : Type*} [MeasurableSpace X] {Q : Measure X} [IsProbabilityMeasure Q]

private theorem native_one_sided_exp_integral (β F : X → ℝ) (hβm : Measurable β)
    (hβ : ∀ x, 0 ≤ β x) (hβi : Integrable β Q) (hFm : Measurable F)
    {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    HasDerivWithinAt (fun t ↦ ∫ x, F x*Real.exp (-(t*β x)) ∂Q)
      (∫ x, F x*(-β x) ∂Q) (Ici 0) 0 := by
  let E (t : ℝ) (x : X) := Real.exp (-(t*β x))
  let F₀ (t : ℝ) (x : X) := F x*E t x
  let F₁ (t : ℝ) (x : X) := (F x*(-β x))*E t x
  have hNonneg (t : ℝ) (x : X) : 0 ≤ E t x := Real.exp_nonneg _
  have hLe (t : ℝ) (ht : t ∈ Ici 0) (x : X) : E t x ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hβ x)))
  have he (t : ℝ) : Measurable (E t) := ((hβm.const_mul t).neg.exp)
  have hFi (t : ℝ) (ht : t ∈ Ici 0) : Integrable (F₀ t) Q := by
    refine (integrable_const C).mono' (hFm.mul (he t)).aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro x
    change ‖F x*E t x‖ ≤ C
    rw [norm_mul,Real.norm_of_nonneg (hNonneg t x)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hLe t ht x)).trans (hC x)
  have hD (x : X) (t : ℝ) : HasDerivWithinAt (fun z ↦ F₀ z x) (F₁ t x) (Ici 0) t := by
    have hd :=
      (((hasDerivAt_id t).mul_const (β x)).neg.exp.const_mul (F x)).hasDerivWithinAt (s := Ici 0)
    apply hd.congr_deriv
    change F x * (Real.exp (-(t*β x)) * -(1*β x)) = (F x*(-β x))*Real.exp (-(t*β x))
    ring
  have hBound (t : ℝ) (ht : t ∈ Ici 0) (x : X) : ‖F₁ t x‖ ≤ C*β x := by
    change ‖(F x*(-β x))*E t x‖ ≤ C*β x
    rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (hβ x),Real.norm_of_nonneg (hNonneg t x)]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (hβ x)) (hLe t ht x)).trans
      (mul_le_mul_of_nonneg_right (hC x) (hβ x))
  have h := hasDerivWithinAt_integral_on_segment_of_derivative_bound
    (convex_Ici (0:ℝ)) (mem_Ici.mpr le_rfl : (0:ℝ) ∈ Ici 0) hFi (hβi.const_mul C)
    (Eventually.of_forall fun x t ht ↦ ⟨hD x t,hBound t ht x⟩)
  simpa only [F₀,F₁,E,zero_mul,neg_zero,Real.exp_zero,mul_one] using h

/-- The normalized right Gibbs derivative is the exact signed covariance of the
bounded test and the nonnegative axis potential. Normalization is not kept
fixed while taking the derivative. -/
theorem native_positive_tilt_bounded_deriv (β F : X → ℝ)
    (hβm : Measurable β) (hβ : ∀ x, 0 ≤ β x) (hβi : Integrable β Q)
    (hFm : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    HasDerivWithinAt (fun t ↦ (∫ x, F x*Real.exp (-(t*β x)) ∂Q) /
      (∫ x, Real.exp (-(t*β x)) ∂Q))
      ((∫ x, F x*(-β x) ∂Q) + (∫ x, F x ∂Q)*(∫ x, β x ∂Q)) (Ici 0) 0 := by
  have hN := native_one_sided_exp_integral β F hβm hβ hβi hFm hC
  have hD := native_one_sided_exp_integral β (fun _ ↦ (1:ℝ)) hβm hβ hβi measurable_const
    (C := 1) (fun _ ↦ by simp)
  simp only [one_mul,integral_neg] at hD
  have hD₀ : ∫ x, Real.exp (-((0:ℝ)*β x)) ∂Q = 1 := by
    simp only [zero_mul,neg_zero,Real.exp_zero,integral_const,probReal_univ,smul_eq_mul,one_mul]
  have hd := hN.div hD (ne_of_eq_of_ne hD₀ one_ne_zero)
  convert hd using 1
  rw [hD₀]
  simp only [zero_mul,neg_zero,Real.exp_zero,mul_one,one_pow,div_one,mul_neg,sub_neg_eq_add]

end C173.Call47
