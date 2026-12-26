/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeakPartials
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! The Fourier representation of the actual coordinate weak derivatives. -/

@[expose] public section

open MeasureTheory SchwartzMap LineDeriv
open scoped ContDiff FourierTransform

namespace C187

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι
local notation "L²ℂ" => Lp (α := X) ℂ 2

/-- A real L² representative with values included in the complex plane. -/
noncomputable def complexifyL2 {f : X → ℝ} (hf : MemLp f 2 volume) : L²ℂ :=
  (hf.ofReal (K := ℂ)).toLp _

theorem ae_complexifyL2 {f : X → ℝ} (hf : MemLp f 2 volume) :
    complexifyL2 hf =ᵐ[volume] (fun x ↦ (f x : ℂ)) :=
  MemLp.coeFn_toLp (hf.ofReal (K := ℂ))

theorem HasWeakPartials.lineDerivOp_complexifyL2 {f : X → ℝ} {D : ι → X → ℝ}
    (hD : HasWeakPartials f D) (hf : MemLp f 2 volume) (hDL2 : ∀ i, MemLp (D i) 2 volume)
    (i : ι) :
    ∂_{EuclideanSpace.basisFun ι ℝ i} (complexifyL2 hf : 𝓢'(X, ℂ)) =
      (complexifyL2 (hDL2 i) : 𝓢'(X, ℂ)) := by
  let m : X := EuclideanSpace.basisFun ι ℝ i
  change ∂_{m} (complexifyL2 hf : 𝓢'(X, ℂ)) = (complexifyL2 (hDL2 i) : 𝓢'(X, ℂ))
  apply DFunLike.coe_injective
  apply Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    (map_continuous _) (map_continuous _)
  intro φ hφ
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    neg_apply, smul_eq_mul, neg_mul, integral_neg]
  rw [integral_congr_ae ((ae_complexifyL2 hf).mono
    (fun x hx ↦ congrArg (fun z ↦ (∂_{m} φ) x * z) hx))]
  rw [integral_congr_ae ((ae_complexifyL2 (hDL2 i)).mono
    (fun x hx ↦ congrArg (fun z ↦ φ x * z) hx))]
  have h₁ : Integrable (fun x ↦ (∂_{m} φ) x * (f x : ℂ)) volume :=
    ((∂_{m} φ).memLp 2 (by norm_num) volume).integrable_mul (hf.ofReal (K := ℂ))
  have h₂ : Integrable (fun x ↦ φ x * (D i x : ℂ)) volume :=
    (φ.memLp 2 (by norm_num) volume).integrable_mul ((hDL2 i).ofReal (K := ℂ))
  have hre (x : X) : ((∂_{m} φ) x).re = fderiv ℝ (Complex.re ∘ φ) x m := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change Complex.reCLM (fderiv ℝ (φ : X → ℂ) x m) =
      fderiv ℝ (Complex.reCLM ∘ φ) x m
    rw [(Complex.reCLM.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv]
    rfl
  have him (x : X) : ((∂_{m} φ) x).im = fderiv ℝ (Complex.im ∘ φ) x m := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change Complex.imCLM (fderiv ℝ (φ : X → ℂ) x m) =
      fderiv ℝ (Complex.imCLM ∘ φ) x m
    rw [(Complex.imCLM.hasFDerivAt.comp x (φ.hasFDerivAt x)).fderiv]
    rfl
  have hφ' : HasCompactSupport (φ : X → ℂ) := hφ
  have hReD := hD i (Complex.re ∘ φ) (Complex.reCLM.contDiff.comp (φ.smooth (⊤ : ENat)))
    (hφ'.comp_left Complex.zero_re)
  have hImD := hD i (Complex.im ∘ φ) (Complex.imCLM.contDiff.comp (φ.smooth (⊤ : ENat)))
    (hφ'.comp_left Complex.zero_im)
  apply Complex.ext
  · rw [Complex.neg_re]
    change -(RCLike.re (∫ x, (∂_{m} φ) x * (f x : ℂ))) =
      RCLike.re (∫ x, φ x * (D i x : ℂ))
    rw [← integral_re h₁, ← integral_re h₂]
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, hre]
    simpa only [mul_comm, Function.comp_apply] using
      (congrArg Neg.neg hReD).trans (neg_neg _)
  · rw [Complex.neg_im]
    change -(RCLike.im (∫ x, (∂_{m} φ) x * (f x : ℂ))) =
      RCLike.im (∫ x, φ x * (D i x : ℂ))
    rw [← integral_im h₁, ← integral_im h₂]
    simp only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, him]
    simpa only [mul_comm, Function.comp_apply] using
      (congrArg Neg.neg hImD).trans (neg_neg _)

/-- Fourier coordinate differentiation holds almost everywhere for the actual L² weak derivatives.
The polynomial multiplier is recovered from compact tests by local integrability. -/
theorem HasWeakPartials.fourier_complexifyL2 {f : X → ℝ} {D : ι → X → ℝ}
    (hD : HasWeakPartials f D) (hf : MemLp f 2 volume) (hDL2 : ∀ i, MemLp (D i) 2 volume)
    (i : ι) :
    (𝓕 (complexifyL2 (hDL2 i))) =ᵐ[volume]
      (fun ξ ↦ (2 * Real.pi * Complex.I) *
        (inner ℝ ξ (EuclideanSpace.basisFun ι ℝ i) : ℂ) * (𝓕 (complexifyL2 hf)) ξ) := by
  let m : X := EuclideanSpace.basisFun ι ℝ i
  let u : L²ℂ := 𝓕 (complexifyL2 hf)
  let v : L²ℂ := 𝓕 (complexifyL2 (hDL2 i))
  let k : X → ℂ := fun ξ ↦ (inner ℝ ξ m : ℂ)
  let c : ℂ := 2 * Real.pi * Complex.I
  change (v : X → ℂ) =ᵐ[volume] (fun ξ ↦ c * k ξ * u ξ)
  have hh := TemperedDistribution.fourier_lineDerivOp_eq
    (complexifyL2 hf : 𝓢'(X, ℂ)) m
  rw [hD.lineDerivOp_complexifyL2 hf hDL2 i, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hh
  change (v : 𝓢'(X, ℂ)) = c • TemperedDistribution.smulLeftCLM ℂ k u at hh
  have hk : k.HasTemperateGrowth := by
    change (fun ξ : X ↦ (inner ℝ ξ m : ℂ)).HasTemperateGrowth
    fun_prop
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp v).locallyIntegrable (by norm_num)
  · apply (Lp.memLp u).locallyIntegrable (by norm_num) |>.continuous_mul
    exact continuous_const.mul hk.1.continuous
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let φ := hg₁.toSchwartzMap hg₂
  have htest := congrArg (fun T : 𝓢'(X, ℂ) ↦ T φ) hh
  simp only [Lp.toTemperedDistribution_apply, smul_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, smul_eq_mul,
    ← integral_const_mul, SchwartzMap.smulLeftCLM_apply hk] at htest
  change (∫ ξ, φ ξ * v ξ) = (∫ ξ, φ ξ * (c * k ξ * u ξ))
  rw [htest]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ ↦ by
    change c * ((k ξ * (g ξ : ℂ)) * u ξ) = (g ξ : ℂ) * (c * k ξ * u ξ)
    ring

end C187

end
