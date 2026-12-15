/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoFormBound

/-! # Weighted L2 -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace C187

section BoundedDensity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : X → ℝ≥0∞}
  {C : ℝ≥0} (hC : ∀ x, W x ≤ C)

include hC

theorem withDensity_le_scaled : μ.withDensity W ≤ (C : ℝ≥0∞) • μ := by
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ hC)

/-- Canonical complex-linear restriction to a measure with bounded density. -/
noncomputable def boundedDensityInclusion :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.withDensity W) := by
  let B : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 (μ.withDensity W) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top (withDensity_le_scaled (μ := μ) hC)
  have hrep (f : Lp ℂ 2 μ) : B f =ᵐ[μ.withDensity W] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f
  refine { toFun := fun f ↦ B f, map_add' := B.map_add, map_smul' := ?_, cont := B.continuous }
  intro c f
  apply Lp.ext
  have hac := withDensity_absolutelyContinuous μ W
  filter_upwards [hrep (c • f), hrep f,
    hac.ae_eq (Lp.coeFn_smul c f), Lp.coeFn_smul c (B f)] with x h₁ h₂ h₃ h₄
  simp only [RingHom.id_apply]
  rw [h₁, h₃, h₄]
  change c • f x = c • B f x
  exact congrArg (fun z : ℂ ↦ c • z) h₂.symm

theorem coeFn_boundedDensityInclusion (f : Lp ℂ 2 μ) :
    boundedDensityInclusion hC f =ᵐ[μ.withDensity W] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top (withDensity_le_scaled (μ := μ) hC) f

private theorem memLp_mul_density (hW : Measurable W) (f : Lp ℂ 2 (μ.withDensity W)) :
    MemLp (fun x ↦ ((W x).toReal : ℂ) * f x) 2 μ := by
  have hf : Measurable (f : X → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hG : Measurable (fun x ↦ ((W x).toReal : ℂ) * f x) :=
    (Complex.continuous_ofReal.measurable.comp hW.ennreal_toReal).mul hf
  refine (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).2 ⟨by fun_prop, ?_⟩
  have hsq : ∀ x, ENNReal.ofReal (‖((W x).toReal : ℂ) * f x‖ ^ 2) ≤
      (C : ℝ≥0∞) * (W x * ‖f x‖ₑ ^ 2) := by
    intro x
    calc
      ENNReal.ofReal (‖((W x).toReal : ℂ) * f x‖ ^ 2) =
          (ENNReal.ofReal (W x).toReal) ^ 2 * ‖f x‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_mul, mul_pow,
          ← ofReal_norm (((W x).toReal : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ (C : ℝ≥0∞) * (W x * ‖f x‖ₑ ^ 2) := by
        rw [← mul_assoc, pow_two]
        exact mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_toReal_le.trans (hC x))
          ENNReal.ofReal_toReal_le) _
  change (∫⁻ x, ‖‖((W x).toReal : ℂ) * f x‖ ^ 2‖ₑ ∂μ) < ∞
  simp only [← ofReal_norm, Real.norm_eq_abs, abs_pow, abs_norm]
  refine (lintegral_mono hsq).trans_lt ?_
  have hfun : Measurable (fun x ↦ ‖f x‖ₑ ^ 2) :=
    (continuous_eNorm.measurable.comp hf).pow_const 2
  have hprod : Measurable (fun x ↦ W x * ‖f x‖ₑ ^ 2) := hW.mul hfun
  rw [lintegral_const_mul _ hprod]
  have hid : (∫⁻ x, W x * ‖f x‖ₑ ^ 2 ∂μ) =
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ.withDensity W :=
    (lintegral_withDensity_eq_lintegral_mul μ hW hfun).symm
  rw [hid, lintegral_enorm_sq_eq_ofReal_norm_sq]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

/-- The adjoint of weighted restriction is multiplication by the density,
with the product interpreted in the original L². -/
theorem coeFn_adjoint_boundedDensityInclusion (hW : Measurable W)
    (f : Lp ℂ 2 (μ.withDensity W)) :
    (boundedDensityInclusion hC).adjoint f =ᵐ[μ] (fun x ↦ ((W x).toReal : ℂ) * f x) := by
  let g : Lp ℂ 2 μ := (memLp_mul_density hC hW f).toLp _
  have hg : g =ᵐ[μ] (fun x ↦ ((W x).toReal : ℂ) * f x) :=
    MemLp.coeFn_toLp (memLp_mul_density hC hW f)
  suffices (boundedDensityInclusion hC).adjoint f = g from this ▸ hg
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  calc
    (∫ x, inner ℂ (f x) (boundedDensityInclusion hC u x) ∂μ.withDensity W) =
        ∫ x, inner ℂ (f x) (u x) ∂μ.withDensity W := by
      apply integral_congr_ae
      exact (coeFn_boundedDensityInclusion hC u).mono fun x hx ↦
        congrArg (inner ℂ (f x)) hx
    _ = ∫ x, (W x).toReal • inner ℂ (f x) (u x) ∂μ :=
      integral_withDensity_eq_integral_toReal_smul hW
        (ae_of_all _ fun x ↦ ((hC x).trans_lt ENNReal.coe_lt_top)) _
    _ = ∫ x, inner ℂ (g x) (u x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
      change ((W x).toReal : ℂ) * inner ℂ (f x) (u x) =
        inner ℂ (((W x).toReal : ℂ) * f x) (u x)
      rw [← smul_eq_mul ((W x).toReal : ℂ) (f x), inner_smul_left]
      simp

end BoundedDensity

end C187
