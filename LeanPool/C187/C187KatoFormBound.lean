/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoSchur
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Kato form bound -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace C187

theorem lintegral_enorm_sq_eq_ofReal_norm_sq {X F : Type*} [MeasurableSpace X]
    {ν : Measure X} [NormedAddCommGroup F] (f : Lp F 2 ν) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)]
  norm_num only [ENNReal.toReal_ofNat]
  have h := lintegral_rpow_eNorm_eq_rpow_eLpNorm' (f := (f : X → F)) (μ := ν)
    (by norm_num : (0 : ℝ) < 2)
  simpa only [← Nat.cast_two (R := ℝ), ENNReal.rpow_natCast] using h

private theorem lintegral_symmetric_kernel_lp_quadratic_le {X 𝕜 : Type*}
    [MeasurableSpace X] [RCLike 𝕜] {ν : Measure X} [SFinite ν] {K : X × X → ℝ≥0∞}
    (hK : Measurable K) (hsymm : ∀ x y, K (x, y) = K (y, x))
    {c : ℝ≥0} (hrow : ∀ x, (∫⁻ y, K (x, y) ∂ν) ≤ c)
    (f : Lp 𝕜 2 ν) :
    (∫⁻ z, K z * ‖f z.1‖ₑ * ‖f z.2‖ₑ ∂ν.prod ν) ≤ (c : ℝ≥0∞) * ENNReal.ofReal (‖f‖ ^ 2) := by
  let g : X → ℝ≥0 := fun x ↦ ‖f x‖₊
  have hg : AEMeasurable g ν :=
    continuous_nnNorm.measurable.comp_aemeasurable (Lp.aestronglyMeasurable f).aemeasurable
  let g' := hg.mk g
  have hfg : ∀ᵐ x ∂ν, ‖f x‖ₑ = (g' x : ℝ≥0∞) :=
    hg.ae_eq_mk.mono fun x hx ↦ congrArg (fun d : ℝ≥0 ↦ (d : ℝ≥0∞)) hx
  have hl : (∫⁻ z, K z * ‖f z.1‖ₑ * ‖f z.2‖ₑ ∂ν.prod ν) =
      ∫⁻ z, K z * (g' z.1 : ℝ≥0∞) * (g' z.2 : ℝ≥0∞) ∂ν.prod ν := by
    apply lintegral_congr_ae
    filter_upwards [
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hfg,
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hfg] with z hz₁ hz₂
    exact congrArg₂ (fun a b ↦ K z * a * b) hz₁ hz₂
  have hr : (∫⁻ x, (g' x : ℝ≥0∞) ^ 2 ∂ν) = ENNReal.ofReal (‖f‖ ^ 2) :=
    (lintegral_congr_ae (hfg.mono fun x hx ↦ congrArg (fun a : ℝ≥0∞ ↦ a ^ 2)
      hx.symm)).trans (lintegral_enorm_sq_eq_ofReal_norm_sq f)
  rw [hl, ← hr]
  exact lintegral_symmetric_kernel_quadratic_le hK hsymm hrow hg.measurable_mk

/-- If the quadratic form of the adjoint-factor product is given by a
positive symmetric kernel, the kernel's row bound controls the factor's norm.
The pairing is valid on the weighted space itself, allowing singular kernels. -/
theorem norm_sq_le_of_resolvent_kernel_pairing {X 𝕜 H : Type*}
    [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ν : Measure X} [SFinite ν] {K : X × X → ℝ≥0∞}
    (hK : Measurable K) (hsymm : ∀ x y, K (x, y) = K (y, x))
    {c : ℝ≥0} (hrow : ∀ x, (∫⁻ y, K (x, y) ∂ν) ≤ c)
    (A : H →L[𝕜] Lp 𝕜 2 ν)
    (hpair : ∀ f : Lp 𝕜 2 ν, ‖A.adjoint f‖ ^ 2 =
      ∫ z, (K z).toReal * RCLike.re (inner 𝕜 (f z.1) (f z.2)) ∂ν.prod ν)
    (u : H) :
    ‖A u‖ ^ 2 ≤ (c : ℝ) * ‖u‖ ^ 2 := by
  apply norm_sq_le_of_adjoint_norm_sq_le A c.coe_nonneg _ u
  intro f
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  let g : X × X → ℝ := fun z ↦ (K z).toReal * RCLike.re (inner 𝕜 (f z.1) (f z.2))
  calc
    ENNReal.ofReal (‖A.adjoint f‖ ^ 2) = ‖∫ z, g z ∂ν.prod ν‖ₑ := by
      rw [← ofReal_norm, ← hpair f, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∫⁻ z, ‖g z‖ₑ ∂ν.prod ν := eNorm_integral_le_lintegral_eNorm g
    _ ≤ ∫⁻ z, K z * ‖f z.1‖ₑ * ‖f z.2‖ₑ ∂ν.prod ν := by
      apply lintegral_mono
      intro z
      have hpt : |RCLike.re (inner 𝕜 (f z.1) (f z.2))| ≤ ‖f z.1‖ * ‖f z.2‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      calc
        ‖g z‖ₑ = ENNReal.ofReal ((K z).toReal) *
            ENNReal.ofReal |RCLike.re (inner 𝕜 (f z.1) (f z.2))| := by
          dsimp [g]
          rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        _ ≤ K z * (‖f z.1‖ₑ * ‖f z.2‖ₑ) := by
          apply mul_le_mul' ENNReal.ofReal_toReal_le
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hpt
        _ = _ := (mul_assoc _ _ _).symm
    _ ≤ (c : ℝ≥0∞) * ENNReal.ofReal (‖f‖ ^ 2) :=
      lintegral_symmetric_kernel_lp_quadratic_le hK hsymm hrow f
    _ = ENNReal.ofReal ((c : ℝ) * ‖f‖ ^ 2) := by
      rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- A uniform bound for the bounded truncations of the potential yields the
same weighted integral bound for the full potential. -/
theorem lintegral_mul_le_of_min_natCast {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {W B : X → ℝ≥0∞} (hW : Measurable W) (hB : Measurable B)
    {c : ℝ≥0∞} (h : ∀ n : ℕ, (∫⁻ x, min (W x) n * B x ∂μ) ≤ c) :
    (∫⁻ x, W x * B x ∂μ) ≤ c := by
  have hpoint : ∀ x, W x * B x = ⨆ n : ℕ, min (W x) n * B x := by
    intro x
    rw [← ENNReal.iSup_mul, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  simp_rw [hpoint]
  have hM (n : ℕ) : Measurable (fun x ↦ min (W x) n * B x) :=
    (hW.min measurable_const).mul hB
  rw [lintegral_iSup hM]
  · exact iSup_le h
  · intro n m hnm x
    exact mul_le_mul_left (min_le_min_left _ (Nat.cast_le.mpr hnm)) _

end C187
