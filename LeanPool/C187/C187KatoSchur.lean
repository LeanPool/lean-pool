/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A Schur estimate for Kato interactions -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace C187

/-- The integral Schur test for the quadratic pairing of a positive symmetric kernel.
The reference measure can be the potential-weighted measure (W\,dx). -/
theorem lintegral_symmetric_kernel_quadratic_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SFinite ν] {K : X × X → ℝ≥0∞}
    (hK : Measurable K) (hsymm : ∀ x y, K (x, y) = K (y, x))
    {c : ℝ≥0∞} (hrow : ∀ x, (∫⁻ y, K (x, y) ∂ν) ≤ c)
    {f : X → ℝ≥0} (hf : Measurable f) :
    (∫⁻ z, K z * (f z.1 : ℝ≥0∞) * (f z.2 : ℝ≥0∞) ∂ν.prod ν) ≤
      c * ∫⁻ x, (f x : ℝ≥0∞) ^ 2 ∂ν := by
  let q : X × X → ℝ≥0∞ := fun z ↦ K z * (f z.1 : ℝ≥0∞) * (f z.2 : ℝ≥0∞)
  let a : X × X → ℝ≥0∞ := fun z ↦ K z * (f z.1 : ℝ≥0∞) ^ 2
  let b : X × X → ℝ≥0∞ := fun z ↦ K z * (f z.2 : ℝ≥0∞) ^ 2
  have hf' : Measurable (fun x ↦ (f x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp hf
  have hq : Measurable q := (hK.mul (hf'.comp measurable_fst)).mul (hf'.comp measurable_snd)
  have ha : Measurable a := hK.mul ((hf'.comp measurable_fst).pow_const 2)
  have hpoint : ∀ z, 2 * q z ≤ a z + b z := by
    intro z
    have ham : 2 * (f z.1 : ℝ≥0∞) * (f z.2 : ℝ≥0∞) ≤
        (f z.1 : ℝ≥0∞) ^ 2 + (f z.2 : ℝ≥0∞) ^ 2 := by
      exact_mod_cast two_mul_le_add_sq (f z.1) (f z.2)
    calc
      2 * q z = K z * (2 * (f z.1 : ℝ≥0∞) * (f z.2 : ℝ≥0∞)) := by
        dsimp [q]
        ac_rfl
      _ ≤ K z * ((f z.1 : ℝ≥0∞) ^ 2 + (f z.2 : ℝ≥0∞) ^ 2) :=
        mul_le_mul_right ham _
      _ = a z + b z := mul_add _ _ _
  have hi : (∫⁻ z, b z ∂ν.prod ν) = ∫⁻ z, a z ∂ν.prod ν := by
    rw [← lintegral_prod_swap a]
    congr 1
    funext z
    exact congrArg (fun r : ℝ≥0∞ ↦ r * (f z.2 : ℝ≥0∞) ^ 2) (hsymm z.1 z.2)
  have ha' : (∫⁻ z, a z ∂ν.prod ν) ≤ c * ∫⁻ x, (f x : ℝ≥0∞) ^ 2 ∂ν := by
    rw [lintegral_prod a ha.aemeasurable, ← lintegral_const_mul c (hf'.pow_const 2)]
    apply lintegral_mono
    intro x
    change (∫⁻ y, K (x, y) * (f x : ℝ≥0∞) ^ 2 ∂ν) ≤ c * (f x : ℝ≥0∞) ^ 2
    have hslice : Measurable (fun y ↦ K (x, y)) := hK.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hslice]
    exact mul_le_mul_left (hrow x) _
  change (∫⁻ z, q z ∂ν.prod ν) ≤ _
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp
  calc
    2 * (∫⁻ z, q z ∂ν.prod ν) = ∫⁻ z, 2 * q z ∂ν.prod ν :=
      (lintegral_const_mul 2 hq).symm
    _ ≤ ∫⁻ z, a z + b z ∂ν.prod ν := lintegral_mono hpoint
    _ = 2 * (∫⁻ z, a z ∂ν.prod ν) := by rw [lintegral_add_left ha, hi, two_mul]
    _ ≤ _ := mul_le_mul_right ha' _

/-- The Schur test with the row mass taken against a base measure and a potential.
For a resolvent kernel, (c) bounds the resolvent potential of (W). -/
theorem lintegral_weighted_symmetric_kernel_quadratic_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {W : X → ℝ≥0∞} (hW : Measurable W)
    {K : X × X → ℝ≥0∞} (hK : Measurable K)
    (hsymm : ∀ x y, K (x, y) = K (y, x))
    {c : ℝ≥0∞} (hrow : ∀ x, (∫⁻ y, W y * K (x, y) ∂μ) ≤ c)
    {f : X → ℝ≥0} (hf : Measurable f) :
    (∫⁻ z, K z * (f z.1 : ℝ≥0∞) * (f z.2 : ℝ≥0∞)
        ∂(μ.withDensity W).prod (μ.withDensity W)) ≤
      c * ∫⁻ x, W x * (f x : ℝ≥0∞) ^ 2 ∂μ := by
  have hf' : Measurable (fun x ↦ (f x : ℝ≥0∞) ^ 2) :=
    (ENNReal.continuous_coe.measurable.comp hf).pow_const 2
  change _ ≤ c * ∫⁻ x, (W * (fun y ↦ (f y : ℝ≥0∞) ^ 2)) x ∂μ
  rw [← lintegral_withDensity_eq_lintegral_mul μ hW hf']
  apply lintegral_symmetric_kernel_quadratic_le hK hsymm _ hf
  intro x
  have hslice : Measurable (fun y ↦ K (x, y)) := hK.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_withDensity_eq_lintegral_mul μ hW hslice).trans_le (hrow x)

/-- Transfer a quadratic bound for (AA^*) to the form-norm map (A).
For the free resolvent application, (A) is the inverse kinetic square root
followed by the embedding into the potential-weighted (L^2). -/
theorem norm_sq_le_of_adjoint_norm_sq_le {𝕜 H J : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace 𝕜 J] [CompleteSpace J]
    (A : H →L[𝕜] J) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : J, ‖A.adjoint v‖ ^ 2 ≤ c * ‖v‖ ^ 2) (u : H) :
    ‖A u‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
  have hnorm : ‖A.adjoint‖ ≤ Real.sqrt c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hs : 0 ≤ Real.sqrt c * ‖v‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hsquare : (Real.sqrt c * ‖v‖) ^ 2 = c * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc]
    have hv := h v
    rw [← hsquare] at hv
    nlinarith [norm_nonneg (A.adjoint v), mul_nonneg (norm_nonneg (A.adjoint v)) hs]
  have hnorm' : ‖A‖ ≤ Real.sqrt c := by
    simpa only [LinearIsometryEquiv.norm_map] using hnorm
  calc
    ‖A u‖ ^ 2 ≤ (Real.sqrt c * ‖u‖) ^ 2 := by
      gcongr
      exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm' (norm_nonneg _))
    _ = c * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]

end C187
