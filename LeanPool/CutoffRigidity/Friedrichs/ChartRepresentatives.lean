/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from DiffChart1, DiffChart5 and DiffReg2.

module

public import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedSigmaCompact
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Geometry.Manifold.ContMDiff.LocalRepresentative
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Local representatives in the coordinates of a weighted manifold -/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace CutoffRigidity.Riemann.Diff

open CutCur

/-- On a compact subset of a region with continuous positive density, the original
measure is dominated by a finite multiple of the measure with that density. -/
theorem restrict_le_smul_withDensity_of_continuousOn {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] (measure : Measure X)
    {K U : Set X} {density : X → ℝ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hcontinuous : ContinuousOn density U) (hpositive : ∀ z ∈ U, 0 < density z) :
    ∃ scale : ℝ≥0∞, scale ≠ ⊤ ∧
      measure.restrict K ≤ scale • (measure.restrict U).withDensity (ENNReal.ofReal ∘ density) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, ENNReal.one_ne_top, by simp only [Measure.restrict_empty, one_smul]; exact bot_le⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne (hcontinuous.mono hKU)
  let lower := ENNReal.ofReal (density z)
  have hlower : lower ≠ 0 := (ENNReal.ofReal_pos.mpr (hpositive z (hKU hz))).ne'
  have htop : lower ≠ ⊤ := ENNReal.ofReal_ne_top
  have hKmeasurable := hK.isClosed.measurableSet
  refine ⟨lower⁻¹, ENNReal.inv_ne_top.mpr hlower, ?_⟩
  have hcompare : lower • measure.restrict K ≤
      (measure.restrict U).withDensity (ENNReal.ofReal ∘ density) := by
    rw [← withDensity_const]
    calc
      _ ≤ (measure.restrict K).withDensity (ENNReal.ofReal ∘ density) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hKmeasurable] with y hy
        exact ENNReal.ofReal_le_ofReal (hmin hy)
      _ = ((measure.restrict U).withDensity (ENNReal.ofReal ∘ density)).restrict K := by
        rw [restrict_withDensity hKmeasurable, Measure.restrict_restrict hKmeasurable,
          inter_eq_left.mpr hKU]
      _ ≤ _ := Measure.restrict_le_self
  rw [Measure.le_iff]
  intro A hA
  have hvalue := Measure.le_iff.mp hcompare A hA
  simp only [smul_apply, smul_eq_mul] at hvalue ⊢
  calc
    _ = lower⁻¹ * (lower * (measure.restrict K) A) := (ENNReal.inv_mul_cancel_left hlower htop).symm
    _ ≤ _ := mul_le_mul_right hvalue _

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} {μ : Measure M}

/-- A function in weighted manifold `Lᵖ` remains in Lebesgue `Lᵖ` on every compact subset
of a chart target after composition with the inverse chart. -/
theorem memLp_inverse_chart (hV : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ V)
    (hμ : IsWeightedVolume F μ V) (center : M)
    {p : ℝ≥0∞} {f : M → ℝ} (hf : MemLp f p μ)
    {K : Set F} (hK : IsCompact K) (hKt : K ⊆ (chartAt F center).target) :
    MemLp (f ∘ (chartAt F center).symm) p (volume.restrict K) := by
  let chart := chartAt F center
  let transported := (μ.restrict chart.source).map chart
  have hmap : transported = (volume.restrict chart.target).withDensity
      (fun z ↦ ENNReal.ofReal (weightedChartDensity F V center z)) := hμ center
  have hforward : AEMeasurable chart (μ.restrict chart.source) :=
    chart.continuousOn.aemeasurable chart.open_source.measurableSet
  have hinverse : AEMeasurable chart.symm transported := by
    rw [hmap]
    exact (chart.continuousOn_symm.aemeasurable chart.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hinverseMap : transported.map chart.symm = μ.restrict chart.source := by
    rw [AEMeasurable.map_map_of_aemeasurable hinverse hforward]
    have hidentity : chart.symm ∘ chart =ᵐ[μ.restrict chart.source] id := by
      filter_upwards [ae_restrict_mem chart.open_source.measurableSet] with x hx
      exact chart.left_inv hx
    rw [Measure.map_congr hidentity, Measure.map_id]
  have htransported : MemLp (f ∘ chart.symm) p transported := by
    exact (hinverseMap.symm ▸ hf.restrict chart.source).comp_of_map hinverse
  obtain ⟨scale, hfinite, hle⟩ := restrict_le_smul_withDensity_of_continuousOn volume hK hKt
    (continuousOn_weightedChartDensity F hV.continuous center)
    (fun _ hz ↦ weightedChartDensity_pos F V center hz)
  exact MemLp.of_measure_le_smul hfinite (hmap.symm ▸ hle) htransported

/-- An `L²` function gives locally square-integrable forcing in each preferred chart. -/
theorem locL2_chart (hV : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ V) (hμ : IsWeightedVolume F μ V)
    (g : M →₂[μ] ℝ) (center : M) :
    ∀ K : Set F, IsCompact K → K ⊆ (chartAt F center).target →
      MemLp ((g : M → ℝ) ∘ (chartAt F center).symm) 2 (volume.restrict K) :=
  fun _ hK hKt ↦ memLp_inverse_chart F hV hμ center (Lp.memLp g) hK hKt

/-- Chart-wise smooth almost-everywhere representatives give a global smooth representative. -/
theorem exists_smooth_of_chart_smooth [IsFiniteMeasure μ]
    (hV : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ V) (hμ : IsWeightedVolume F μ V) (u : M → ℝ)
    (hloc : ∀ center : M, ∃ localRep : F → ℝ,
      ContDiffOn ℝ ∞ localRep (chartAt F center).target ∧
      (u ∘ (chartAt F center).symm) =ᵐ[volume.restrict (chartAt F center).target] localRep) :
    ∃ smoothRep : M → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ smoothRep ∧ u =ᵐ[μ] smoothRep := by
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_of_weighted F hV hμ
  let : SigmaCompactSpace M := sigmaCompactSpace_of_finite_weightedVolume F hV hμ
  refine TauCeti.exists_contMDiff_ae_eq_of_locally (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, ℝ)) ?_
  intro center
  let chart := chartAt F center
  obtain ⟨representative, hsmooth, hae⟩ := hloc center
  refine ⟨chart.source, chart.open_source.mem_nhds (mem_chart_source F center),
    representative ∘ chart, ?_, ?_⟩
  · have hchart : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ chart chart.source := by
      simpa [chart, extChartAt, OpenPartialHomeomorph.extend] using
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, F)) (n := ∞) (x := center))
    exact hsmooth.contMDiffOn.comp hchart chart.mapsTo
  · have hac : (μ.restrict chart.source).map chart ≪ volume.restrict chart.target := by
      rw [show (μ.restrict chart.source).map chart = _ from hμ center]
      exact withDensity_absolutelyContinuous _ _
    have hcomp := ae_of_ae_map (chart.continuousOn.aemeasurable chart.open_source.measurableSet)
      (hac.ae_le hae)
    filter_upwards [hcomp, ae_restrict_mem chart.open_source.measurableSet] with x hx hxsource
    exact (congrArg u (chart.left_inv hxsource)).symm.trans hx

end CutoffRigidity.Riemann.Diff
