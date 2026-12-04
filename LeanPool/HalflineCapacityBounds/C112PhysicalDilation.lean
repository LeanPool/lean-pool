/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteSign
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Supporting results for the continuum fermionic backflow model. -/

public section

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

namespace C112.Hermite

theorem scale_quasiMeasurePreserving {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume ha

private lemma dilated_memLp (a : ℝ) (ha : a ≠ 0) (f : Wave) :
    MemLp (fun x => (Real.sqrt |a| : ℂ) * f (a * x)) 2 volume := by
  have hm : Measure.map (fun x : ℝ => a * x) volume =
      ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
    simpa only [smul_eq_mul, Module.finrank_self, pow_one] using
      Measure.map_addHaar_smul (volume : Measure ℝ) ha
  have h := (Lp.memLp f).smul_measure (c := ENNReal.ofReal |a⁻¹|) ENNReal.ofReal_ne_top
  rw [← hm] at h
  have hc : MemLp (fun x : ℝ => f (a * x)) 2 volume :=
    h.comp_of_map (scale_quasiMeasurePreserving ha).aemeasurable
  exact hc.const_smul (Real.sqrt |a| : ℂ)

private def dilated (a : ℝ) (ha : a ≠ 0) (f : Wave) : Wave :=
  (dilated_memLp a ha f).toLp _

private lemma dilated_apply (a : ℝ) (ha : a ≠ 0) (f : Wave) :
    dilated a ha f =ᵐ[volume] (fun x => (Real.sqrt |a| : ℂ) * f (a * x)) :=
  (dilated_memLp a ha f).coeFn_toLp

private def dilatedLinear (a : ℝ) (ha : a ≠ 0) : Wave →ₗ[ℂ] Wave where
  toFun := dilated a ha
  map_add' f g := by
    apply Lp.ext
    have h := (scale_quasiMeasurePreserving ha).ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [dilated_apply a ha (f + g), dilated_apply a ha f, dilated_apply a ha g,
      Lp.coeFn_add (dilated a ha f) (dilated a ha g), h] with x hfg hf hg hsum hinput
    rw [hfg, hsum]
    change (Real.sqrt |a| : ℂ) * (f + g) (a * x) = dilated a ha f x + dilated a ha g x
    change (f + g) (a * x) = f (a * x) + g (a * x) at hinput
    rw [hf, hg, hinput, mul_add]
  map_smul' c f := by
    change dilated a ha (c • f) = c • dilated a ha f
    apply Lp.ext
    have h := (scale_quasiMeasurePreserving ha).ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [dilated_apply a ha (c • f), dilated_apply a ha f,
      Lp.coeFn_smul c (dilated a ha f), h] with x hcf hf hsmul hinput
    rw [hcf, hsmul]
    change (Real.sqrt |a| : ℂ) * (c • f) (a * x) = c * dilated a ha f x
    change (c • f) (a * x) = c * f (a * x) at hinput
    rw [hf, hinput, mul_left_comm]

private lemma dilated_inner (a : ℝ) (ha : a ≠ 0) (f g : Wave) :
    ⟪dilated a ha f, dilated a ha g⟫_ℂ = ⟪f,g⟫_ℂ := by
  have hsq : (Real.sqrt |a| : ℂ) ^ 2 = (|a| : ℝ) := by
    exact_mod_cast Real.sq_sqrt (abs_nonneg a)
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (|a| : ℝ) • inner ℂ (f (a * x)) (g (a * x)) := by
      apply integral_congr_ae
      filter_upwards [dilated_apply a ha f, dilated_apply a ha g] with x hf hg
      rw [hf, hg]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.real_smul]
      linear_combination (g (a * x)) * conj (f (a * x)) * hsq
    _ = (|a| : ℝ) • (|a⁻¹| : ℝ) • ∫ x, inner ℂ (f x) (g x) := by
      rw [integral_smul]
      congr 1
      exact Measure.integral_comp_mul_left (fun x => inner ℂ (f x) (g x)) a
    _ = _ := by rw [smul_smul, ← abs_mul, mul_inv_cancel₀ ha, abs_one, one_smul]

private lemma dilated_inverse (a : ℝ) (ha : a ≠ 0) (f : Wave) :
    dilated a⁻¹ (inv_ne_zero ha) (dilated a ha f) = f := by
  apply Lp.ext
  have h := (scale_quasiMeasurePreserving (inv_ne_zero ha)).ae_eq_comp (dilated_apply a ha f)
  filter_upwards [dilated_apply a⁻¹ (inv_ne_zero ha) (dilated a ha f), h] with x h₁ h₂
  change dilated a ha f (a⁻¹ * x) = (Real.sqrt |a| : ℂ) * f (a * (a⁻¹ * x)) at h₂
  rw [h₁, h₂, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (abs_nonneg _),
    ← abs_mul, inv_mul_cancel₀ ha, abs_one, Real.sqrt_one, Complex.ofReal_one,
    one_mul, ← mul_assoc a a⁻¹ x, mul_inv_cancel₀ ha, one_mul]

/-- Unitary dilation with the Lebesgue square-root Jacobian, including reflection
when the scale is negative. -/
def dilation (a : ℝ) (ha : a ≠ 0) : Wave ≃ₗᵢ[ℂ] Wave where
  toLinearEquiv :=
    { dilatedLinear a ha with
      invFun := dilated a⁻¹ (inv_ne_zero ha)
      left_inv := dilated_inverse a ha
      right_inv := fun f => by
        change dilated a ha (dilated a⁻¹ (inv_ne_zero ha) f) = f
        simpa only [inv_inv] using dilated_inverse a⁻¹ (inv_ne_zero ha) f }
  norm_map' f := by
    change ‖dilated a ha f‖ = ‖f‖
    simp only [@norm_eq_sqrt_re_inner ℂ, dilated_inner]

theorem dilation_apply (a : ℝ) (ha : a ≠ 0) (f : Wave) :
    dilation a ha f =ᵐ[volume] (fun x => (Real.sqrt |a| : ℂ) * f (a * x)) :=
  dilated_apply a ha f

theorem dilation_symm_apply (a : ℝ) (ha : a ≠ 0) (f : Wave) :
    (dilation a ha).symm f = dilation a⁻¹ (inv_ne_zero ha) f := by
  unfold dilation
  rfl


end C112.Hermite
