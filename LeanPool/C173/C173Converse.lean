/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PalomarModel
public import LeanPool.C173.C173PhysicalSolutionGraph
public import LeanPool.C173.C173PathRelabel

/-! The converse law transfer for independently initialized realizations of the same diffusion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace C173

open Pathwise ObservedWords

variable {ι κ Ω Ω' : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ω']

private noncomputable def brownianTime {H : ℝ} (t : Horizon H) : BrownianTimes H.toNNReal :=
  ⟨(t : ℝ).toNNReal, zero_le, Real.toNNReal_mono t.property.2⟩

private theorem continuous_brownianTime (H : ℝ) : Continuous (brownianTime (H := H)) :=
  (continuous_real_toNNReal.comp continuous_subtype_val).subtype_mk
    (fun t ↦ (brownianTime t).property)

private def realTime {H : ℝ} (hH : 0 ≤ H) (t : BrownianTimes H.toNNReal) : Horizon H :=
  ⟨((t : ℝ≥0) : ℝ), (t : ℝ≥0).coe_nonneg, by
    have ht : ((t : ℝ≥0) : ℝ) ≤ (H.toNNReal : ℝ) := by exact_mod_cast t.property.2
    simpa only [Real.coe_toNNReal H hH] using ht⟩

private theorem continuous_realTime {H : ℝ} (hH : 0 ≤ H) : Continuous (realTime hH) :=
  (NNReal.continuous_coe.comp continuous_subtype_val).subtype_mk (fun t ↦ (realTime hH t).property)

private noncomputable def scaledForcing (T H : ℝ)
    (w : ι → C(BrownianTimes H.toNNReal, ℝ)) : StatePath ι H :=
  ⟨fun t i ↦ Real.sqrt (2 * T) * w i (brownianTime t),
    continuous_pi fun i ↦ continuous_const.mul ((w i).continuous.comp (continuous_brownianTime H))⟩

omit [Fintype ι] in
private theorem measurable_scaledForcing [Finite ι] (T H : ℝ) :
    Measurable (scaledForcing T H : (ι → C(BrownianTimes H.toNNReal, ℝ)) → StatePath ι H) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro i
  exact ((ContinuousMap.measurable_eval (brownianTime t)).comp (measurable_pi_apply i)).const_mul _

namespace GibbsQuarticPath

variable {μ : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

private theorem noise_continuousOn_horizon (P : GibbsQuarticPath μ K g h T)
    (hT : 0 < T) {H : ℝ} (hH : 0 < H) (i : ι) :
    ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H.toNNReal ↦ P.noise i t w) := by
  filter_upwards [P.pathwise H hH] with w hw
  have hc := continuousOn_iff_continuous_domRestrict.mp
    ((continuous_apply i).comp_continuousOn hw.1)
  have hcont : Continuous (fun t : BrownianTimes H.toNNReal ↦ (Real.sqrt (2*T))⁻¹ *
      additiveNoise P.noise T w (realTime hH.le t) i) :=
    continuous_const.mul (hc.comp (continuous_realTime hH.le))
  have hEq : (fun t : BrownianTimes H.toNNReal ↦ (Real.sqrt (2*T))⁻¹ *
      additiveNoise P.noise T w (realTime hH.le t) i) =
      fun t : BrownianTimes H.toNNReal ↦ P.noise i (t : ℝ≥0) w := by
    funext t
    change (Real.sqrt (2*T))⁻¹ * (Real.sqrt (2*T) * P.noise i ((t : ℝ≥0) : ℝ).toNNReal w) = _
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_mul]
    simp
  rw [← hEq]
  exact hcont

private theorem forcingSegment_eq_scaledBrownian (P : GibbsQuarticPath μ K g h T)
    (hT : 0 < T) {H : ℝ} (hH : 0 < H) : ∀ᵐ w ∂μ,
    P.forcingSegment H w =
      scaledForcing T H (fun i ↦ brownianSegment H.toNNReal (P.noise i) w) := by
  have hb : ∀ᵐ w ∂μ, ∀ i, ∀ t : BrownianTimes H.toNNReal,
      brownianSegment H.toNNReal (P.noise i) w t = P.noise i t w :=
    ae_all_iff.mpr fun i ↦ brownianSegment_ae_eval (P.noise_continuousOn_horizon hT hH i)
  filter_upwards [P.forcingSegment_ae_eval hH, hb] with w hw hb
  apply ContinuousMap.ext
  intro t
  rw [hw t]
  funext i
  change Real.sqrt (2*T) * P.noise i (t : ℝ).toNNReal w =
    Real.sqrt (2*T) * brownianSegment H.toNNReal (P.noise i) w (brownianTime t)
  rw [hb i (brownianTime t)]
  rfl

/-- Two realizations with the same physical parameters and independent Gibbs and
Brownian inputs have the same scalar law on every positive bounded horizon. -/
theorem sameModel_right_law {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : GibbsQuarticPath μ K g h T) (Q : GibbsQuarticPath ν K g h T)
    (hg : ∀ i, 0 ≤ g i) (hT : 0 < T) {H : ℝ} (hH : 0 < H)
    (hP : P.InitialNoiseIndependent) (hQ : Q.InitialNoiseIndependent) :
    SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (P.state t w))
      (fun t w ↦ scalarReadout (Q.state t w)) (Icc 0 H) := by
  let rawP (w : Ω) := (P.shifted w 0, fun i ↦ brownianSegment H.toNNReal (P.noise i) w)
  let rawQ (w : Ω') := (Q.shifted w 0, fun i ↦ brownianSegment H.toNNReal (Q.noise i) w)
  let convertInput (x : (ι → ℝ) × (ι → C(BrownianTimes H.toNNReal, ℝ))) :=
    (x.1, scaledForcing T H x.2)
  have hm : Measurable convertInput := measurable_fst.prodMk
    ((measurable_scaledForcing (ι := ι) T H).comp measurable_snd)
  have hcP := P.noise_continuousOn_horizon hT hH
  have hcQ := Q.noise_continuousOn_horizon hT hH
  have hRaw : μ.map rawP = ν.map rawQ :=
    initial_brownianSegments_law_unique (Equiv.refl ι) P.initial Q.initial P.brownian Q.brownian
      hcP hcQ P.independentCoordinates Q.independentCoordinates hP hQ
  have hpRaw := hasLaw_initial_brownianSegments P.initial P.brownian hcP hP
  have hqRaw := hasLaw_initial_brownianSegments Q.initial Q.brownian hcQ hQ
  have hp : AEMeasurable (P.horizonInput H) μ := P.initial.aemeasurable.prodMk
    (P.forcingSegment_aemeasurable hH)
  have hq : AEMeasurable (Q.horizonInput H) ν := Q.initial.aemeasurable.prodMk
    (Q.forcingSegment_aemeasurable hH)
  have hpEq : P.horizonInput H =ᵐ[μ] convertInput ∘ rawP := by
    filter_upwards [P.forcingSegment_eq_scaledBrownian hT hH] with w hw
    exact Prod.ext rfl hw
  have hqEq : Q.horizonInput H =ᵐ[ν] convertInput ∘ rawQ := by
    filter_upwards [Q.forcingSegment_eq_scaledBrownian hT hH] with w hw
    exact Prod.ext rfl hw
  have hInput : μ.map (P.horizonInput H) = ν.map (Q.horizonInput H) := by
    rw [Measure.map_congr hpEq, Measure.map_congr hqEq,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hpRaw.aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hqRaw.aemeasurable, hRaw]
  obtain ⟨law, hPpath, hQpath⟩ := solutionReadout_law_eq_aeMeasurable hH.le K g h hg
    (hasLaw_map hp) (⟨hq, hInput.symm⟩ : HasLaw _ (μ.map (P.horizonInput H)) ν)
    (P.shiftedSegment_aemeasurable hH) (Q.shiftedSegment_aemeasurable hH)
    (P.horizonInput_shiftedSegment_mem_graph hH) (Q.horizonInput_shiftedSegment_mem_graph hH)
  intro n ts ht
  let times (f : C(Horizon H, ℝ)) (i : Fin n) := f ⟨ts i, ht i⟩
  have hTimes : Measurable times :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (⟨ts i, ht i⟩ : Horizon H)
  let finiteLaw := law.map times
  refine ⟨finiteLaw, ?_, ?_⟩
  · apply ((hasLaw_map hTimes.aemeasurable).comp hPpath).congr
    filter_upwards [P.horizonReadout_ae_eval hH] with w hw
    funext i
    exact (hw ⟨ts i, ht i⟩).symm
  · apply ((hasLaw_map hTimes.aemeasurable).comp hQpath).congr
    filter_upwards [Q.horizonReadout_ae_eval hH] with w hw
    funext i
    exact (hw ⟨ts i, ht i⟩).symm

/-- Theorem 1, converse for any two realizations under the same common relabeling. -/
theorem sameScalarLaws_of_common_reindex {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : GibbsQuarticPath μ K g h T) (e : κ ≃ ι)
    (Q : GibbsQuarticPath ν (fun i j ↦ K (e i) (e j)) (g ∘ e) (h ∘ e) T)
    (hg : ∀ i, 0 ≤ g i) (hT : 0 < T) {H : ℝ} (hH : 0 < H)
    (hP : P.InitialNoiseIndependent) (hQ : Q.InitialNoiseIndependent) :
    SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (P.state t w))
      (fun t w ↦ scalarReadout (Q.state t w)) (Icc 0 H) := by
  have hi : (P.reindex e).InitialNoiseIndependent := by
    exact hP.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (e i))
      (Measurable.of_eval fun i ↦ measurable_pi_apply (e i))
  have he := (P.reindex e).sameModel_right_law Q (fun i ↦ hg (e i)) hT hH hi hQ
  simpa only [scalarReadout_reindex] using he

end GibbsQuarticPath

end C173
