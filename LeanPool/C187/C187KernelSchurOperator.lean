/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KernelPairingContinuity
public import LeanPool.C187.C187KatoSchur
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real L² operator of a nonnegative symmetric kernel

Bound the two marginals of the kernel-weighted product measure by the same
multiple of the base measure. Pulling both L² arguments into that product
space gives the operator as the composition of one pullback with the
adjoint of the other.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace C187

private theorem kernel_fst_marginal_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {c : ℝ≥0∞} (hrow : ∀ x, (∫⁻ y, K (x, y) ∂μ) ≤ c) :
    Measure.map Prod.fst ((μ.prod μ).withDensity K) ≤ c • μ := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs)]
  have hset : Prod.fst ⁻¹' s = s ×ˢ (univ : Set X) := by ext x; simp
  rw [hset, setLIntegral_prod K (hK.aemeasurable.mono_measure Measure.restrict_le_self),
    Measure.restrict_univ, smul_apply, smul_eq_mul]
  have h := lintegral_mono (μ := μ.restrict s) (g := fun _ ↦ c) hrow
  simpa only [lintegral_const, Measure.restrict_apply_univ] using h

private theorem kernel_snd_marginal_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {c : ℝ≥0∞} (hcol : ∀ y, (∫⁻ x, K (x, y) ∂μ) ≤ c) :
    Measure.map Prod.snd ((μ.prod μ).withDensity K) ≤ c • μ := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs)]
  have hset : Prod.snd ⁻¹' s = (univ : Set X) ×ˢ s := by ext x; simp
  rw [hset, setLIntegral_prod_symm K (hK.aemeasurable.mono_measure Measure.restrict_le_self),
    Measure.restrict_univ, smul_apply, smul_eq_mul]
  have h := lintegral_mono (μ := μ.restrict s) (g := fun _ ↦ c) hcol
  simpa only [lintegral_const, Measure.restrict_apply_univ] using h

/-- Uniform row mass of a finite nonnegative symmetric kernel gives a
bounded real L² operator. Its pairing is the actual iterated kernel
integral and its norm is bounded by the row mass bound. -/
theorem exists_realL2_symmetric_kernel_operator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K)
    (hfin : ∀ z, K z ≠ ∞) (hsymm : ∀ x y, K (x, y) = K (y, x))
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hrow : ∀ x, (∫⁻ y, K (x, y) ∂μ) ≤ c) :
    ∃ S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖S‖ ≤ c.toReal ∧
      ∀ f g : Lp ℝ 2 μ,
        Integrable (fun z : X × X ↦ (K z).toReal * (g z.1 * f z.2)) (μ.prod μ) ∧
        ⟪S f, g⟫_ℝ = ∫ x, (∫ y, (K (x, y)).toReal * f y ∂μ) * g x ∂μ := by
  let ν := (μ.prod μ).withDensity K
  let μ₁ := ν.map (Prod.fst : X × X → X)
  let μ₂ := ν.map (Prod.snd : X × X → X)
  have h₁ : μ₁ ≤ c • μ := kernel_fst_marginal_le hK hrow
  have hcol (y : X) : (∫⁻ x, K (x, y) ∂μ) ≤ c := by
    simp_rw [hsymm _ y]
    exact hrow y
  have h₂ : μ₂ ≤ c • μ := kernel_snd_marginal_le hK hcol
  have mp₁ : MeasurePreserving (Prod.fst : X × X → X) ν μ₁ := ⟨measurable_fst, rfl⟩
  have mp₂ : MeasurePreserving (Prod.snd : X × X → X) ν μ₂ := ⟨measurable_snd, rfl⟩
  let J₁ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ₁ := Lp.LpToLpOfMeasureLeSMul hc h₁
  let J₂ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ₂ := Lp.LpToLpOfMeasureLeSMul hc h₂
  let A₁ := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Prod.fst mp₁
  let A₂ := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Prod.snd mp₂
  let U₁ := A₁.toContinuousLinearMap.comp J₁
  let U₂ := A₂.toContinuousLinearMap.comp J₂
  let S := U₁.adjoint.comp U₂
  have hJ₁ (f : Lp ℝ 2 μ) : J₁ f =ᵐ[μ₁] f := Lp.coeFn_LpToLpOfMeasureLeSMul hc h₁ f
  have hJ₂ (f : Lp ℝ 2 μ) : J₂ f =ᵐ[μ₂] f := Lp.coeFn_LpToLpOfMeasureLeSMul hc h₂ f
  have hU₁ (f : Lp ℝ 2 μ) : U₁ f =ᵐ[ν] (fun z : X × X ↦ f z.1) :=
    (Lp.coeFn_compMeasurePreserving (J₁ f) mp₁).trans (mp₁.quasiMeasurePreserving.ae (hJ₁ f))
  have hU₂ (f : Lp ℝ 2 μ) : U₂ f =ᵐ[ν] (fun z : X × X ↦ f z.2) :=
    (Lp.coeFn_compMeasurePreserving (J₂ f) mp₂).trans (mp₂.quasiMeasurePreserving.ae (hJ₂ f))
  have hExp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hJ₁norm : ‖J₁‖ ≤ Real.sqrt c.toReal := by
    rw [Real.sqrt_eq_rpow, ← hExp]
    exact Lp.norm_LpToLpOfMeasureLeSMul_le hc h₁
  have hJ₂norm : ‖J₂‖ ≤ Real.sqrt c.toReal := by
    rw [Real.sqrt_eq_rpow, ← hExp]
    exact Lp.norm_LpToLpOfMeasureLeSMul_le hc h₂
  have hU₁norm : ‖U₁‖ ≤ Real.sqrt c.toReal := by
    refine U₁.opNorm_le_bound (Real.sqrt_nonneg _) fun f ↦ ?_
    change ‖A₁ (J₁ f)‖ ≤ _
    rw [A₁.norm_map]
    exact (J₁.le_opNorm f).trans (mul_le_mul_of_nonneg_right hJ₁norm (norm_nonneg _))
  have hU₂norm : ‖U₂‖ ≤ Real.sqrt c.toReal := by
    refine U₂.opNorm_le_bound (Real.sqrt_nonneg _) fun f ↦ ?_
    change ‖A₂ (J₂ f)‖ ≤ _
    rw [A₂.norm_map]
    exact (J₂.le_opNorm f).trans (mul_le_mul_of_nonneg_right hJ₂norm (norm_nonneg _))
  have hAdj : ‖U₁.adjoint‖ ≤ Real.sqrt c.toReal := by
    simpa only [LinearIsometryEquiv.norm_map] using hU₁norm
  refine ⟨S, ?_, ?_⟩
  · calc
      ‖S‖ ≤ ‖U₁.adjoint‖ * ‖U₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Real.sqrt c.toReal * Real.sqrt c.toReal :=
        mul_le_mul hAdj hU₂norm (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = c.toReal := by rw [← pow_two, Real.sq_sqrt ENNReal.toReal_nonneg]
  · intro f g
    let q (z : X × X) := g z.1 * f z.2
    have heq : (fun z ↦ inner ℝ (U₂ f z) (U₁ g z)) =ᵐ[ν] q := by
      filter_upwards [hU₂ f, hU₁ g] with z hf hg
      simp [hf, hg, q, RCLike.inner_apply, mul_comm]
    have hfint : Integrable q ν := (L2.integrable_inner (U₂ f) (U₁ g)).congr heq
    have htop : ∀ᵐ z ∂μ.prod μ, K z < ∞ := ae_of_all _ fun z ↦ (hfin z).lt_top
    have hi : Integrable (fun z ↦ (K z).toReal * q z) (μ.prod μ) := by
      simpa only [smul_eq_mul] using
        (integrable_withDensity_iff_integrable_smul' hK htop).1 hfint
    refine ⟨hi, ?_⟩
    calc
      _ = ∫ z, inner ℝ (U₂ f z) (U₁ g z) ∂ν := by
        change ⟪U₁.adjoint (U₂ f), g⟫_ℝ = _
        rw [U₁.adjoint_inner_left, L2.inner_def]
      _ = ∫ z, q z ∂ν := integral_congr_ae heq
      _ = ∫ z, (K z).toReal * q z ∂μ.prod μ := by
        simpa only [smul_eq_mul] using integral_withDensity_eq_integral_toReal_smul hK htop q
      _ = _ := by
        rw [integral_prod _ hi]
        apply integral_congr_ae
        refine ae_of_all _ fun x ↦ ?_
        calc
          (∫ y, (K (x, y)).toReal * (g x * f y) ∂μ) =
              ∫ y, ((K (x, y)).toReal * f y) * g x ∂μ :=
            integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
          _ = _ := integral_mul_const _ _

/-- If kernel application has a given square-integrable representative, the
operator with the exact kernel pairing has precisely that L² value. -/
theorem realL2_kernel_operator_eq_toLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K : X × X → ℝ≥0∞}
    {S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {f : Lp ℝ 2 μ} {G : X → ℝ} (hG : MemLp G 2 μ)
    (hPair : ∀ g : Lp ℝ 2 μ, ⟪S f, g⟫_ℝ =
      ∫ x, (∫ y, (K (x, y)).toReal * f y ∂μ) * g x ∂μ)
    (hApply : (fun x ↦ ∫ y, (K (x, y)).toReal * f y ∂μ) =ᵐ[μ] G) :
    S f = hG.toLp G := by
  apply ext_inner_right ℝ
  intro g
  rw [hPair g, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hApply, hG.coeFn_toLp] with x hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

end C187
