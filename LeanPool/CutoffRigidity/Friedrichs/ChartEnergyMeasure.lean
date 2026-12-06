/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from DiffChart1 and DiffChart2 in the upstream project.

module

public import LeanPool.CutoffRigidity.Friedrichs.ChartEnergy
public import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedIBPDensity
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The coordinate measure for the weighted diffusion energy -/

@[expose] public section

open Bundle MeasureTheory Filter Set TauCeti.Manifold
open scoped Manifold ContDiff ENNReal Topology


namespace CutoffRigidity.Riemann.Diff

open CutCur

section Transfer

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : Continuous V) {μ : Measure M} (hμ : IsWeightedVolume F μ V) (x₀ : M)

omit [MeasurableSpace M] [BorelSpace M] in
include hV in
theorem aemeasurable_chartDensity :
    AEMeasurable (fun z => ENNReal.ofReal (weightedChartDensity F V x₀ z))
      (volume.restrict (chartAt F x₀).target) :=
  ((continuousOn_weightedChartDensity F hV x₀).aemeasurable
    (chartAt F x₀).open_target.measurableSet).ennreal_ofReal

include hV hμ in
/-- **Change of variables for lower integrals.** -/
theorem lintegral_chart (h : M → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ z in (chartAt F x₀).target,
      ENNReal.ofReal (weightedChartDensity F V x₀ z) * h ((chartAt F x₀).symm z) =
      ∫⁻ x in (chartAt F x₀).source, h x ∂μ := by
  set φ := chartAt F x₀ with hφ
  have hTm : MeasurableSet φ.target := φ.open_target.measurableSet
  have hSm : MeasurableSet φ.source := φ.open_source.measurableSet
  have hmap := hμ x₀
  have hsymm : AEMeasurable φ.symm (volume.restrict φ.target) :=
    φ.continuousOn_symm.aemeasurable hTm
  have hH : AEMeasurable (fun z => h (φ.symm z)) (volume.restrict φ.target) :=
    hh.comp_aemeasurable hsymm
  have hφm : AEMeasurable φ (μ.restrict φ.source) := φ.continuousOn.aemeasurable hSm
  have hH' : AEMeasurable (fun z => h (φ.symm z)) ((volume.restrict φ.target).withDensity
      fun z => ENNReal.ofReal (weightedChartDensity F V x₀ z)) :=
    hH.mono_ac (withDensity_absolutelyContinuous _ _)
  calc ∫⁻ z in φ.target, ENNReal.ofReal (weightedChartDensity F V x₀ z) * h (φ.symm z)
      = ∫⁻ z, h (φ.symm z) ∂((volume.restrict φ.target).withDensity
          fun z => ENNReal.ofReal (weightedChartDensity F V x₀ z)) := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_chartDensity F hV x₀) hH]
        rfl
    _ = ∫⁻ z, h (φ.symm z) ∂((μ.restrict φ.source).map φ) := by rw [hmap]
    _ = ∫⁻ x, h (φ.symm (φ x)) ∂(μ.restrict φ.source) := by
        refine lintegral_map' ?_ hφm
        rw [hmap]
        exact hH'
    _ = ∫⁻ x in φ.source, h x ∂μ := by
        refine setLIntegral_congr_fun hSm fun x hx => ?_
        rw [φ.left_inv hx]

/-- The weight `κ = ρ/(‖G‖+1)` (note `κ ≤ ρ`, `κ ‖v‖² ≤ ρ ⟪a v, v⟫`). -/
noncomputable def chartKappa (V : M → ℝ) (x₀ : M) (z : F) : ℝ :=
  weightedChartDensity F V x₀ z / (‖diffusionChartMetric F x₀ z‖ + 1)

/-- The measure `ν = κ dz` on the chart target. -/
noncomputable def chartNu (V : M → ℝ) (x₀ : M) : Measure F :=
  (volume.restrict (chartAt F x₀).target).withDensity fun z =>
    ENNReal.ofReal (chartKappa F V x₀ z)

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M] [BorelSpace M] in
theorem chartKappa_pos (V : M → ℝ) (x₀ : M) {z : F} (hz : z ∈ (chartAt F x₀).target) :
    0 < chartKappa F V x₀ z := by
  unfold chartKappa
  exact div_pos (weightedChartDensity_pos F V x₀ hz) (by positivity)

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M] [BorelSpace M] in
theorem chartKappa_le (V : M → ℝ) (x₀ : M) {z : F} (hz : z ∈ (chartAt F x₀).target) :
    chartKappa F V x₀ z ≤ weightedChartDensity F V x₀ z := by
  unfold chartKappa
  exact div_le_self (weightedChartDensity_pos F V x₀ hz).le
    (le_add_of_nonneg_left (norm_nonneg _))

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M] [BorelSpace M] in
include hV in
theorem continuousOn_chartKappa : ContinuousOn (chartKappa F V x₀) (chartAt F x₀).target := by
  have htarget : (extChartAt 𝓘(ℝ, F) x₀).target = (chartAt F x₀).target := by
    simp [extChartAt, OpenPartialHomeomorph.extend]
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, F) M
  have hmetric : ContinuousOn (diffusionChartMetric F x₀) (chartAt F x₀).target := by
    rw [← htarget]
    exact (g.contDiffOn_chartMetric x₀).continuousOn
  let : SeminormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  exact (continuousOn_weightedChartDensity F hV x₀).div
    (hmetric.norm.add continuousOn_const) (fun z _ ↦ by positivity)

omit [MeasurableSpace M] [BorelSpace M] in
include hV in
theorem aemeasurable_chartKappa :
    AEMeasurable (fun z => ENNReal.ofReal (chartKappa F V x₀ z))
      (volume.restrict (chartAt F x₀).target) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((continuousOn_chartKappa F hV x₀).aemeasurable (chartAt F x₀).open_target.measurableSet)

include hV hμ in
/-- `ν`-integrals of functions transported from `M` are dominated by `μ`-integrals. -/
theorem lintegral_chartNu_comp (h : M → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ z, h ((chartAt F x₀).symm z) ∂(chartNu F V x₀) ≤ ∫⁻ x, h x ∂μ := by
  set φ := chartAt F x₀ with hφ
  have hTm : MeasurableSet φ.target := φ.open_target.measurableSet
  have hH : AEMeasurable (fun z => h (φ.symm z)) (volume.restrict φ.target) :=
    hh.comp_aemeasurable (φ.continuousOn_symm.aemeasurable hTm)
  unfold chartNu
  rw [lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_chartKappa F hV x₀) hH]
  calc ∫⁻ z in φ.target, (fun z => ENNReal.ofReal (chartKappa F V x₀ z)) z * h (φ.symm z)
      ≤ ∫⁻ z in φ.target, ENNReal.ofReal (weightedChartDensity F V x₀ z) * h (φ.symm z) := by
        refine setLIntegral_mono' hTm fun z hz => ?_
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (chartKappa_le F V x₀ hz)) _
    _ = ∫⁻ x in φ.source, h x ∂μ := lintegral_chart F hV hμ x₀ h hh
    _ ≤ ∫⁻ x, h x ∂μ := setLIntegral_le_lintegral _ _

include hV hμ in
theorem chartNu_univ_le : chartNu F V x₀ Set.univ ≤ μ Set.univ := by
  have := lintegral_chartNu_comp F hV hμ x₀ (fun _ => 1) measurable_const
  simpa [lintegral_const] using this

include hV hμ in
theorem isFiniteMeasure_chartNu [IsFiniteMeasure μ] : IsFiniteMeasure (chartNu F V x₀) :=
  ⟨lt_of_le_of_lt (chartNu_univ_le F hV hμ x₀) (measure_lt_top _ _)⟩

end Transfer

end CutoffRigidity.Riemann.Diff
