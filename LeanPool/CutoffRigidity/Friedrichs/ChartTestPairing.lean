/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from DiffChart and DiffChart5.

module

public import LeanPool.CutoffRigidity.Friedrichs.ChartEnergy
public import LeanPool.CutoffRigidity.Friedrichs.ChartTestFunctions
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionForm
import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedIBPDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weighted zeroth-order and gradient pairings against chart tests -/

public section

open Bundle Filter MeasureTheory Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace CutoffRigidity.Riemann.Diff

open CutCur

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} {μ : Measure M} (center : M)

/-- Weighted change of variables for a real-valued Bochner integral in a preferred chart. -/
theorem integral_chart_comp (hV : Continuous V) (hμ : IsWeightedVolume F μ V) (g : F → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (chartAt F center).target)) :
    ∫ x in (chartAt F center).source, g (chartAt F center x) ∂μ =
      ∫ z in (chartAt F center).target, weightedChartDensity F V center z * g z := by
  let chart := chartAt F center
  let density := fun z ↦ ENNReal.ofReal (weightedChartDensity F V center z)
  have htarget : MeasurableSet chart.target := chart.open_target.measurableSet
  have hmap := hμ center
  have hforward : AEMeasurable chart (μ.restrict chart.source) :=
    chart.continuousOn.aemeasurable chart.open_source.measurableSet
  have htransport : AEStronglyMeasurable g ((μ.restrict chart.source).map chart) := by
    rw [hmap]
    exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have hdensity : AEMeasurable density (volume.restrict chart.target) :=
    ((continuousOn_weightedChartDensity F hV center).aemeasurable htarget).ennreal_ofReal
  rw [← integral_map hforward htransport, hmap,
    integral_withDensity_eq_integral_toReal_smul₀ hdensity
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun htarget fun z hz ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (weightedChartDensity_pos F V center hz).le]

/-- Change variables for a manifold integrand that vanishes outside the chart source. -/
theorem integral_eq_chart (hV : Continuous V) (hμ : IsWeightedVolume F μ V) (g : M → ℝ)
    (hg : AEStronglyMeasurable (g ∘ (chartAt F center).symm)
      (volume.restrict (chartAt F center).target))
    (hzero : ∀ x ∉ (chartAt F center).source, g x = 0) :
    ∫ x, g x ∂μ = ∫ z in (chartAt F center).target,
      weightedChartDensity F V center z * g ((chartAt F center).symm z) := by
  let chart : OpenPartialHomeomorph M F := chartAt F center
  change (∫ x, g x ∂μ) = ∫ z in chart.target,
    weightedChartDensity F V center z * (g ∘ chart.symm) z
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← integral_chart_comp F center hV hμ _ hg]
  refine setIntegral_congr_fun chart.open_source.measurableSet fun x hx ↦ ?_
  rw [Function.comp_apply, chart.left_inv hx]

/-- The integrated gradient pairing in coordinates when the second function is supported
in the chart source. -/
theorem integral_carre_chart (hV : Continuous V) (hμ : IsWeightedVolume F μ V) {u v : M → ℝ}
    (hu : MSmooth F u) (hv : MSmooth F v) (hsupport : tsupport v ⊆ (chartAt F center).source) :
    ∫ x, carre F u v x ∂μ = ∫ z in (chartAt F center).target,
      inner ℝ (weightedChartCoeff F V center z (gradient (u ∘ (chartAt F center).symm) z))
        (gradient (v ∘ (chartAt F center).symm) z) := by
  let chart := chartAt F center
  have hout : ∀ x ∉ chart.source, carre F u v x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport v := fun hin ↦ hx (hsupport hin)
    have hgrad : mgradient 𝓘(ℝ, F) v x = 0 :=
      mgradient_eq_zero_iff.2 ((notMem_tsupport_iff_eventuallyEq.1 hnot).mvfderiv_eq.trans
        (mvfderiv_const (I := 𝓘(ℝ, F)) (0 : ℝ)))
    simp only [carre, mgrad_eq_mgradient, hgrad, inner_zero_right]
  have hcoord : AEStronglyMeasurable (carre F u v ∘ chart.symm) (volume.restrict chart.target) :=
    ((WReg.msmooth_carre hu hv).continuous.comp_continuousOn chart.continuousOn_symm)
      |>.aestronglyMeasurable chart.open_target.measurableSet
  rw [integral_eq_chart F center hV hμ _ hcoord hout]
  refine setIntegral_congr_fun chart.open_target.measurableSet fun z hz ↦ ?_
  have hext : (extChartAt 𝓘(ℝ, F) center).target = chart.target := by
    simp [chart, extChartAt, OpenPartialHomeomorph.extend]
  have hinv : (⇑(extChartAt 𝓘(ℝ, F) center).symm : F → M) = ⇑chart.symm := rfl
  have htarget : z ∈ (extChartAt 𝓘(ℝ, F) center).target := hext.symm ▸ hz
  have hformula := carre_chart_formula F center htarget
    (hu.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
  rw [hinv] at hformula
  rw [hformula, weightedChartCoeff, smul_apply, real_inner_smul_left]

variable [IsFiniteMeasure μ]

/-- The weighted Hilbert-space pairing with an extended chart test in coordinates. -/
theorem inner_lp_chartTestFn (hV : Continuous V) (hμ : IsWeightedVolume F μ V)
    (u : M →₂[μ] ℝ) (representative : M → ℝ) (hrep : Measurable representative)
    (hu : (u : M → ℝ) =ᵐ[μ] representative) {test : F → ℝ} (hsmooth : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ (chartAt F center).target) :
    inner ℝ u (testToL2 F μ (chartTestFn F center hsmooth hcompact hsupport)) =
      ∫ z in (chartAt F center).target,
        weightedChartDensity F V center z *
          (representative ((chartAt F center).symm z) * test z) := by
  let chart := chartAt F center
  let b := chartTestFn F center hsmooth hcompact hsupport
  have hb : (b : M → ℝ) = chartExtend F center test :=
    coe_chartTestFn F center hsmooth hcompact hsupport
  have hpair : inner ℝ u (testToL2 F μ b) = ∫ x, representative x * (b : M → ℝ) x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu, coeFn_testToL2 F μ b] with x hx hy
    rw [hx, hy]
    exact real_inner_comm _ _
  have hout : ∀ x ∉ chart.source, representative x * (b : M → ℝ) x = 0 := by
    intro x hx
    rw [hb, chartExtend_eq_zero F center hx, mul_zero]
  have htarget := chart.open_target.measurableSet
  have hinverse : AEMeasurable chart.symm (volume.restrict chart.target) :=
    chart.continuousOn_symm.aemeasurable htarget
  have hcoord : AEStronglyMeasurable
      ((fun x ↦ representative x * (b : M → ℝ) x) ∘ chart.symm) (volume.restrict chart.target) :=
    ((hrep.mul b.property.1.continuous.measurable).comp_aemeasurable hinverse).aestronglyMeasurable
  rw [hpair, integral_eq_chart F center hV hμ _ hcoord hout]
  refine setIntegral_congr_fun htarget fun z hz ↦ ?_
  change weightedChartDensity F V center z * (representative (chart.symm z) *
    (b : M → ℝ) (chart.symm z)) = _
  rw [hb, chartExtend_symm F center hz]

/-- The core energy of weighted diffusion paired with a chart test is a divergence-form
gradient pairing in the preferred coordinates. -/
theorem coreEnergy_chartTestFn (hV : MSmooth F V) (hμ : IsWeightedVolume F μ V)
    (a : testSub F M) {test : F → ℝ} (hsmooth : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ (chartAt F center).target) :
    let S := diffFormData F hV hμ
    let b := chartTestFn F center hsmooth hcompact hsupport
    inner ℝ (S.opA ⟨testToL2 F μ a, a, rfl⟩) (testToL2 F μ b) =
      ∫ z in (chartAt F center).target,
        inner ℝ (weightedChartCoeff F V center z
          (gradient ((a : M → ℝ) ∘ (chartAt F center).symm) z)) (gradient test z) := by
  let chart := chartAt F center
  let b := chartTestFn F center hsmooth hcompact hsupport
  have hb : (b : M → ℝ) = chartExtend F center test :=
    coe_chartTestFn F center hsmooth hcompact hsupport
  have hb_support : tsupport (b : M → ℝ) ⊆ chart.source := by
    rw [hb]
    exact (chartExtend_mem F center hsmooth hcompact hsupport).2
  dsimp only
  rw [en_diffFormData F hV hμ,
    integral_carre_chart F center hV.continuous hμ a.property.1 b.property.1 hb_support]
  refine setIntegral_congr_fun chart.open_target.measurableSet fun z hz ↦ ?_
  rw [hb, gradient_chartExtend F center hz]

end CutoffRigidity.Riemann.Diff
