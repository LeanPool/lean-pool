/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Continuity of heat kernel pairings -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace C187

private theorem map_fst_withDensity_kernel {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {c : ℝ≥0∞} (hrow : ∀ x, (∫⁻ y, K (x, y) ∂μ) = c) :
    Measure.map Prod.fst ((μ.prod μ).withDensity K) = c • μ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs)]
  have hset : Prod.fst ⁻¹' s = s ×ˢ (univ : Set X) := by ext x; simp
  rw [hset, setLIntegral_prod K (hK.aemeasurable.mono_measure Measure.restrict_le_self)]
  simp [hrow]

private theorem map_snd_withDensity_kernel {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K)
    {c : ℝ≥0∞} (hcol : ∀ y, (∫⁻ x, K (x, y) ∂μ) = c) :
    Measure.map Prod.snd ((μ.prod μ).withDensity K) = c • μ := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs)]
  have hset : Prod.snd ⁻¹' s = (univ : Set X) ×ˢ s := by ext x; simp
  rw [hset, setLIntegral_prod_symm K (hK.aemeasurable.mono_measure Measure.restrict_le_self)]
  simp [hcol]

/-- The double-integral quadratic pairing of a symmetric kernel of finite
constant row mass is continuous on L². Mass on either marginal of the
kernel-weighted product measure gives the bounded projection. -/
theorem continuous_integrable_symmetric_kernel_quadratic {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X × X → ℝ≥0∞} (hK : Measurable K)
    (hfin : ∀ z, K z ≠ ∞) (hsymm : ∀ x y, K (x, y) = K (y, x))
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hrow : ∀ x, (∫⁻ y, K (x, y) ∂μ) = c) :
    (Continuous (fun u : Lp ℂ 2 μ ↦
      ∫ z, (K z).toReal • inner ℂ (u z.1) (u z.2) ∂μ.prod μ)) ∧
    ∀ u : Lp ℂ 2 μ, Integrable (fun z : X × X ↦
      (K z).toReal • inner ℂ (u z.1) (u z.2)) (μ.prod μ) := by
  let ν := (μ.prod μ).withDensity K
  have hcol (y : X) : (∫⁻ x, K (x, y) ∂μ) = c := by
    simp_rw [hsymm _ y]
    exact hrow y
  have hfst : MeasurePreserving (Prod.fst : X × X → X) ν (c • μ) :=
    ⟨measurable_fst, map_fst_withDensity_kernel hK hrow⟩
  have hsnd : MeasurePreserving (Prod.snd : X × X → X) ν (c • μ) :=
    ⟨measurable_snd, map_snd_withDensity_kernel hK hcol⟩
  let J : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 (c • μ) := Lp.LpToLpOfMeasureLeSMul hc le_rfl
  let A := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ Prod.fst hfst
  let B := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ Prod.snd hsnd
  have hJ (u : Lp ℂ 2 μ) : J u =ᵐ[c • μ] u := Lp.coeFn_LpToLpOfMeasureLeSMul hc le_rfl u
  have hA (u : Lp ℂ 2 μ) : A (J u) =ᵐ[ν] (fun z : X × X ↦ u z.1) := by
    exact (Lp.coeFn_compMeasurePreserving (J u) hfst).trans (hfst.quasiMeasurePreserving.ae (hJ u))
  have hB (u : Lp ℂ 2 μ) : B (J u) =ᵐ[ν] (fun z : X × X ↦ u z.2) := by
    exact (Lp.coeFn_compMeasurePreserving (J u) hsnd).trans (hsnd.quasiMeasurePreserving.ae (hJ u))
  have heq (u : Lp ℂ 2 μ) :
      (fun z : X × X ↦ inner ℂ (u z.1) (u z.2)) =ᵐ[ν]
        (fun z ↦ inner ℂ (A (J u) z) (B (J u) z)) := by
    filter_upwards [hA u, hB u] with z ha hb
    exact congrArg₂ (inner ℂ) ha.symm hb.symm
  have hp (u : Lp ℂ 2 μ) :
      (∫ z, (K z).toReal • inner ℂ (u z.1) (u z.2) ∂μ.prod μ) =
        inner ℂ (A (J u)) (B (J u)) := by
    rw [← integral_withDensity_eq_integral_toReal_smul hK (ae_of_all _ (fun z ↦ (hfin z).lt_top)),
      L2.inner_def]
    exact integral_congr_ae (heq u)
  constructor
  · simp_rw [hp]
    exact continuous_inner.comp
      ((A.continuous.comp J.continuous).prodMk (B.continuous.comp J.continuous))
  · intro u
    apply (integrable_withDensity_iff_integrable_smul' hK (ae_of_all _ (fun z ↦
        (hfin z).lt_top))).mp
    exact (L2.integrable_inner (A (J u)) (B (J u))).congr (heq u).symm

end C187
