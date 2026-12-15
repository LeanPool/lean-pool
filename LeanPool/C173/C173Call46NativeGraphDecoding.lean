/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeNoExitRestricted
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Decode the target graph on the actual corrected input -/
@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace C173.Call46
open Pathwise
open RootDensity (harmonicGraphMatrix)

variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {T : ℝ}

/-- The exact shifted solution graph supplies a Borel decoder on its full
input space. The extension is arbitrary off the graph's input range; this
does not assert solvability there. -/
theorem exists_measurable_shifted_graph_decoder {H : ℝ} (hH : 0 ≤ H)
    (K : ι → ι → ℝ) {g h : ι → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∃ d : ((ι → ℝ) × StatePath ι H) → StatePath ι H, Measurable d ∧
      ∀ (z : (ι → ℝ) × StatePath ι H) (y : StatePath ι H),
        (z,y) ∈ shiftedSolutionGraph hH K g h → d z = y := by
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  let S := shiftedSolutionGraph hH K g h
  have hS : MeasurableSet S := (shiftedSolutionGraph_closed hH K g h).measurableSet
  let π : S → (ι → ℝ) × StatePath ι H := S.domRestrict Prod.fst
  let ξ : S → StatePath ι H := fun z ↦ z.val.2
  have hπ : MeasurableEmbedding π :=
    ContinuousOn.measurableEmbedding hS continuous_fst.continuousOn
      (shiftedSolutionGraph_injOn hH K g h hg)
  have hξ : Measurable ξ := measurable_snd.comp measurable_subtype_coe
  obtain ⟨d, hd, hExt⟩ := hπ.exists_measurable_extend hξ (fun _ ↦ ⟨0⟩)
  refine ⟨d, hd, fun z y hy ↦ ?_⟩
  exact congrFun hExt (⟨(z,y), hy⟩ : S)

/-- The actual mixed tilt and the actual target physical state law agree
after restriction to the strict no-exit set. Both the graph output and
its physical path law are constructed from the native models. -/
theorem native_mixed_noExit_restricted_law [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ a k u R : ℝ}
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G a k) (fun _ ↦ u) 0 T)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hR : 0 < R) (hT : 0 < T)
    (hnear : Call45.stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G a k) < α / 4) {H : ℝ≥0} (hH : 0 < H) :
    let K : ι → ι → ℝ := harmonicGraphMatrix G a k
    let Q := P.withDensity (fun w ↦ ENNReal.ofReal (Call45.mixedStoppedWeight path K u R H w))
    (Q.map (path.stateSegment H)).restrict (noExitStateSet R H) =
      (P'.map (target.stateSegment H)).restrict (noExitStateSet R H) := by
  let K : ι → ι → ℝ := harmonicGraphMatrix G a k
  let Q := P.withDensity (fun w ↦ ENNReal.ofReal (Call45.mixedStoppedWeight path K u R H w))
  let U := mixedCorrectedInput path K u R H
  let V := target.horizonInput H
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hUV : HasLaw U (P'.map V) Q :=
    native_mixed_stopped_input_hasLaw G path target hα hκ hu hR hT hnear hH
  obtain ⟨d, hd, hdec⟩ := exists_measurable_shifted_graph_decoder
    hHp.le K (g := fun _ ↦ u) (h := 0) (fun _ ↦ hu)
  have hV : AEMeasurable V P' :=
    target.initial.aemeasurable.prodMk (target.forcingSegment_aemeasurable hHp)
  have hTarGraph := target.horizonInput_shiftedSegment_mem_graph hHp
  have hGraphMeas : MeasurableSet {z | (z,d z) ∈
      shiftedSolutionGraph hHp.le K (fun _ ↦ u) 0} :=
    (shiftedSolutionGraph_closed hHp.le K (fun _ ↦ u) 0).measurableSet.preimage
      (measurable_id.prodMk hd)
  have hTarGraph' : ∀ᵐ w ∂P', (V w,d (V w)) ∈ shiftedSolutionGraph hHp.le K (fun _ ↦ u) 0 := by
    filter_upwards [hTarGraph] with w hw
    rwa [hdec _ _ hw]
  have hQMap : ∀ᵐ z ∂Q.map U, (z,d z) ∈ shiftedSolutionGraph hHp.le K (fun _ ↦ u) 0 := by
    rw [hUV.map_eq]
    exact (ae_map_iff hV hGraphMeas).2 hTarGraph'
  have hGraphQ : ∀ᵐ w ∂Q, (U w,d (U w)) ∈ shiftedSolutionGraph hHp.le K (fun _ ↦ u) 0 :=
    (ae_map_iff hUV.aemeasurable hGraphMeas).1 hQMap
  let F (z : (ι → ℝ) × StatePath ι H) : StatePath ι H := d z + z.2
  let ν := P'.map (target.stateSegment H)
  have hF : Measurable F := hd.add measurable_snd
  have hTarState : (F ∘ V) =ᵐ[P'] target.stateSegment H := by
    filter_upwards [hTarGraph, target.shiftedSegment_ae_eval hHp, target.forcingSegment_ae_eval hHp,
      target.stateSegment_ae_extend hHp] with w hg hy hz hs
    apply ContinuousMap.ext
    intro s
    change (d (V w) + target.forcingSegment H w) s = target.stateSegment H w s
    rw [hdec _ _ hg, ContinuousMap.add_apply, hy s, hz s]
    have he := hs s.val s.property
    simpa only [extendPath, projIcc_val, GibbsQuarticPath.state] using he.symm
  have hFLawOnTarget : HasLaw (F ∘ V) ν P' :=
    (hasLaw_map (target.stateSegment_aemeasurable hHp)).congr hTarState
  have hFLaw : HasLaw F ν (P'.map V) := by
    refine ⟨hF.aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hV]
    exact hFLawOnTarget.map_eq
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  exact native_noExit_restrict_eq_of_coupled_solution path K hu hR hHp hac
    (d ∘ U) ν hGraphQ (hFLaw.comp hUV)

end C173.Call46
