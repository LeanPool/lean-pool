/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from DiffChart1, DiffChart5 and DiffReg2.

module

public import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedSigmaCompact
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Local representatives in the coordinates of a weighted manifold -/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace CutoffRigidity.Riemann.Diff

open CutCur

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} {μ : Measure M}

private noncomputable def chartWeight (V : M → ℝ) (center : M) (z : F) : ℝ :=
  Real.exp (-V ((chartAt F center).symm z)) * chartVolumeDensity F center z

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M] [BorelSpace M] in
private theorem continuousOn_chartWeight (hV : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ V) (center : M) :
    ContinuousOn (chartWeight F V center) (chartAt F center).target := by
  have h := hV.continuous.comp_continuousOn (chartAt F center).continuousOn_symm
  exact h.neg.rexp.mul (continuousOn_chartVolumeDensity F center)

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)] in
private theorem chartWeight_pos (center : M) {z : F} (hz : z ∈ (chartAt F center).target) :
    0 < chartWeight F V center z :=
  mul_pos (Real.exp_pos _) (chartVolumeDensity_pos F center hz)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem chart_target_measure_le (hV : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ V) (center : M)
    {K : Set F} (hK : IsCompact K) (hKt : K ⊆ (chartAt F center).target) :
    ∃ scale : ℝ≥0∞, scale ≠ ⊤ ∧
      volume.restrict K ≤ scale •
        ((volume.restrict (chartAt F center).target).withDensity
          fun z ↦ ENNReal.ofReal (chartWeight F V center z)) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, ENNReal.one_ne_top, by simp only [Measure.restrict_empty, one_smul]; exact bot_le⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne
    ((continuousOn_chartWeight F hV center).mono hKt)
  let lower := ENNReal.ofReal (chartWeight F V center z)
  have hlower : lower ≠ 0 := (ENNReal.ofReal_pos.mpr (chartWeight_pos F center (hKt hz))).ne'
  have htop : lower ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨lower⁻¹, ENNReal.inv_ne_top.mpr hlower, ?_⟩
  have hcompare : lower • volume.restrict K ≤
      (volume.restrict (chartAt F center).target).withDensity
        (fun y ↦ ENNReal.ofReal (chartWeight F V center y)) := by
    rw [← withDensity_const]
    let density := fun y ↦ ENNReal.ofReal (chartWeight F V center y)
    calc
      _ ≤ (volume.restrict K).withDensity density := by
        refine withDensity_mono ?_
        filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
        exact ENNReal.ofReal_le_ofReal (hmin hy)
      _ = (((volume.restrict (chartAt F center).target).withDensity density).restrict K) := by
        rw [restrict_withDensity hK.isClosed.measurableSet,
          Measure.restrict_restrict hK.isClosed.measurableSet, inter_eq_left.mpr hKt]
      _ ≤ _ := Measure.restrict_le_self
  rw [Measure.le_iff]
  intro s _
  have hvalue := Measure.le_iff.mp hcompare s
  specialize hvalue ‹MeasurableSet s›
  simp only [smul_apply, smul_eq_mul] at hvalue ⊢
  calc
    _ = lower⁻¹ * (lower * (volume.restrict K) s) := (ENNReal.inv_mul_cancel_left hlower htop).symm
    _ ≤ _ := mul_le_mul_right hvalue _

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
      (fun z ↦ ENNReal.ofReal (chartWeight F V center z)) := hμ center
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
  obtain ⟨scale, hfinite, hle⟩ := chart_target_measure_le F hV center hK hKt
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
  classical
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_of_weighted F hV hμ
  let : SigmaCompactSpace M := sigmaCompactSpace_of_finite_weightedVolume F hV hμ
  choose representative hsmooth hae using hloc
  have hlocal (center : M) : u =ᵐ[μ.restrict (chartAt F center).source]
      representative center ∘ chartAt F center := by
    let chart := chartAt F center
    have hac : (μ.restrict chart.source).map chart ≪ volume.restrict chart.target := by
      rw [show (μ.restrict chart.source).map chart = _ from hμ center]
      exact withDensity_absolutelyContinuous _ _
    have hcomp := ae_of_ae_map (chart.continuousOn.aemeasurable chart.open_source.measurableSet)
      (hac.ae_le (hae center))
    filter_upwards [hcomp, ae_restrict_mem chart.open_source.measurableSet] with x hx hxsource
    exact (congrArg u (chart.left_inv hxsource)).symm.trans hx
  let smoothRep := fun x ↦ representative x (chartAt F x x)
  have hcontinuous (center : M) :
      ContinuousOn (representative center ∘ chartAt F center) (chartAt F center).source :=
    (hsmooth center).continuousOn.comp (chartAt F center).continuousOn (chartAt F center).mapsTo
  have hagree (center : M) : EqOn smoothRep (representative center ∘ chartAt F center)
      (chartAt F center).source := by
    intro x hx
    let overlap := (chartAt F center).source ∩ (chartAt F x).source
    have hopen : IsOpen overlap := (chartAt F center).open_source.inter (chartAt F x).open_source
    have hfirst := ae_restrict_of_ae_restrict_of_subset
      (show overlap ⊆ (chartAt F center).source from inter_subset_left) (hlocal center)
    have hsecond := ae_restrict_of_ae_restrict_of_subset
      (show overlap ⊆ (chartAt F x).source from inter_subset_right) (hlocal x)
    have hequal : (representative center ∘ chartAt F center) =ᵐ[μ.restrict overlap]
        representative x ∘ chartAt F x := by
      filter_upwards [hfirst, hsecond] with y h₁ h₂
      exact h₁.symm.trans h₂
    exact (Measure.eqOn_open_of_ae_eq hequal hopen
      ((hcontinuous center).mono inter_subset_left) ((hcontinuous x).mono inter_subset_right)
      ⟨hx, mem_chart_source F x⟩).symm
  refine ⟨smoothRep, ?_, ?_⟩
  · intro x
    have hvalue := (hsmooth x).contDiffAt
      ((chartAt F x).open_target.mem_nhds (mem_chart_target F x))
    have hchart : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (extChartAt 𝓘(ℝ, F) x) x :=
      contMDiffAt_extChartAt
    refine (hvalue.contMDiffAt.comp x hchart).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt F x).open_source.mem_nhds (mem_chart_source F x)] with y hy
    simpa [extChartAt, OpenPartialHomeomorph.extend] using hagree x hy
  · obtain ⟨cover, countable, hcover⟩ := countable_cover_nhds_of_sigmaCompact
      (f := fun x : M ↦ (chartAt F x).source)
      (fun x ↦ (chartAt F x).open_source.mem_nhds (mem_chart_source F x))
    have hall : u =ᵐ[μ.restrict (⋃ x ∈ cover, (chartAt F x).source)] smoothRep := by
      rw [Filter.EventuallyEq, ae_restrict_biUnion_iff _ countable]
      intro center _
      filter_upwards [hlocal center, ae_restrict_mem (chartAt F center).open_source.measurableSet]
        with x hx hxsource
      exact hx.trans (hagree center hxsource).symm
    rwa [hcover, Measure.restrict_univ] at hall

end CutoffRigidity.Riemann.Diff
