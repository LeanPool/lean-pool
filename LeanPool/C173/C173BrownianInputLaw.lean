/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences

/-! The input law for the finite set of continuous Brownian coordinates in C173. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal Topology

namespace C173

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A real continuous path is a.e. measurable as a path when each evaluation is a.e. measurable. -/
theorem aemeasurable_continuousPath {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [LocallyCompactSpace S] [Nonempty S] {μ : Measure Ω} {P : Ω → C(S, ℝ)}
    (hP : ∀ t, AEMeasurable (fun w => P w t) μ) :
    AEMeasurable P μ := by
  classical
  let d := denseSeq S
  let g (n : ℕ) := (hP (d n)).mk (fun w => P w (d n))
  have hg (n : ℕ) : Measurable (g n) := (hP (d n)).measurable_mk
  have he : ∀ᵐ w ∂μ, ∀ n : ℕ, P w (d n) = g n w :=
    ae_all_iff.2 (fun n => (hP (d n)).ae_eq_mk)
  let Z := {w : Ω | ¬ ∀ n : ℕ, P w (d n) = g n w}
  have hZ : μ Z = 0 := ae_iff.mp he
  let s := (toMeasurable μ Z)ᶜ
  have hs : MeasurableSet s := (measurableSet_toMeasurable μ Z).compl
  have hsAE : ∀ᵐ w ∂μ, w ∈ s := by
    rw [ae_iff]
    simpa [s, measure_toMeasurable] using hZ
  let G (w : Ω) := if w ∈ s then P w else ContinuousMap.const S 0
  have hDenseEval (n : ℕ) : Measurable (fun w => G w (d n)) := by
    have heval : (fun w => G w (d n)) = s.piecewise (g n) (fun _ => 0) := by
      funext w
      by_cases hw : w ∈ s
      · have hn : w ∉ Z := fun hz => hw (subset_toMeasurable μ Z hz)
        have hgood : ∀ n : ℕ, P w (d n) = g n w := not_not.mp hn
        simp [G, Set.piecewise, hw, hgood n]
      · simp [G, Set.piecewise, hw]
    rw [heval]
    exact (hg n).piecewise hs measurable_const
  have hG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    have hcl : t ∈ closure (range d) := by
      rw [(denseRange_denseSeq S).closure_range]
      exact mem_univ t
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hcl
    refine measurable_of_tendsto_metrizable (f := fun n w => G w (u n)) (fun n => ?_) ?_
    · obtain ⟨i, hi⟩ := hu n
      rw [← hi]
      exact hDenseEval i
    · rw [tendsto_pi_nhds]
      intro w
      exact ((G w).continuous.tendsto t).comp hut
  refine ⟨G, hG, ?_⟩
  filter_upwards [hsAE] with w hw
  simp [G, hw]

/-- The legal nonnegative times in a fixed finite horizon. -/
abbrev BrownianTimes (H : ℝ≥0) := Set.Icc (0 : ℝ≥0) H

private theorem brownianTimes_nonempty (H : ℝ≥0) : Nonempty (BrownianTimes H) :=
  ⟨⟨0, le_rfl, bot_le⟩⟩

/-- A Brownian segment as a continuous map, filled by the zero path off the continuity event. -/
noncomputable def brownianSegment (H : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (w : Ω) :
    C(BrownianTimes H, ℝ) := by
  classical
  exact if h : Continuous (fun t : BrownianTimes H => W t w) then ⟨_, h⟩
    else ContinuousMap.const _ 0

/-- Each continuous segment is a.e. identical to the original coordinate on the whole horizon. -/
theorem brownianSegment_ae_eval {μ : Measure Ω} {H : ℝ≥0} {W : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W t w)) :
    ∀ᵐ w ∂μ, ∀ t : BrownianTimes H, brownianSegment H W w t = W t w := by
  classical
  filter_upwards [hc] with w hw t
  simp [brownianSegment, hw]

theorem aemeasurable_brownianSegment {μ : Measure Ω} {H : ℝ≥0} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W μ)
    (hc : ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W t w)) :
    AEMeasurable (brownianSegment H W) μ := by
  let : Nonempty (BrownianTimes H) := brownianTimes_nonempty H
  apply aemeasurable_continuousPath
  intro t
  exact (hW.aemeasurable t).congr (by
    filter_upwards [brownianSegment_ae_eval hc] with w hw
    exact (hw t).symm)

private theorem segmentEval_comap (H : ℝ≥0) :
    (inferInstance : MeasurableSpace (BrownianTimes H → ℝ)).comap
      (fun f : C(BrownianTimes H, ℝ) => (f : BrownianTimes H → ℝ)) =
        (inferInstance : MeasurableSpace C(BrownianTimes H, ℝ)) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def]

private theorem segmentEval_measurable (H : ℝ≥0) :
    Measurable (fun f : C(BrownianTimes H, ℝ) => (f : BrownianTimes H → ℝ)) :=
  Measurable.of_eval ContinuousMap.measurable_eval

private theorem segmentEval_map_injective (H : ℝ≥0) :
    Function.Injective
      (Measure.map (fun f : C(BrownianTimes H, ℝ) => (f : BrownianTimes H → ℝ))) := by
  intro m n h
  ext1 s hs
  have hs' : MeasurableSet[(inferInstance : MeasurableSpace (BrownianTimes H → ℝ)).comap
      (fun f : C(BrownianTimes H, ℝ) => (f : BrownianTimes H → ℝ))] s := by
    rw [segmentEval_comap H]
    exact hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  have he := congrArg (fun p : Measure (BrownianTimes H → ℝ) => p t) h
  simpa only [Measure.map_apply (segmentEval_measurable H) ht] using he

/-- The inclusion of the segment times into the nonnegative time domain. -/
noncomputable def segmentTimeEmbedding (H : ℝ≥0) : BrownianTimes H ↪ ℝ≥0 :=
  ⟨Subtype.val, Subtype.coe_injective⟩

/-- Restrict the coordinates of the ambient finite Brownian law to the segment times. -/
noncomputable def segmentTimeProjection {H : ℝ≥0} (J : Finset (BrownianTimes H))
    (x : J.map (segmentTimeEmbedding H) → ℝ) : J → ℝ :=
  fun t => x ⟨t.val.val, Finset.mem_map.mpr ⟨t.val, t.property, rfl⟩⟩

/-- The exact finite-time law of a segment is the restriction of the pinned Brownian family. -/
theorem hasLaw_brownianSegment_finset {μ : Measure Ω} {H : ℝ≥0} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W μ)
    (hc : ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W t w))
    (J : Finset (BrownianTimes H)) :
    HasLaw (fun w => J.restrict (fun t => brownianSegment H W w t))
      ((BrownianReal.projectiveFamily (J.map (segmentTimeEmbedding H))).map
        (segmentTimeProjection J)) μ := by
  have hm : Measurable (segmentTimeProjection J) := Measurable.of_eval
    (fun _ => measurable_pi_apply _)
  have hp : HasLaw (segmentTimeProjection J) _ (BrownianReal.projectiveFamily
      (J.map (segmentTimeEmbedding H))) := ⟨hm.aemeasurable, rfl⟩
  refine (hp.comp (hW.hasLaw _)).congr ?_
  filter_upwards [brownianSegment_ae_eval hc] with w hw
  funext t
  exact hw t.val

/-- Any two Brownian segments have identical laws as continuous maps, even on different
underlying probability spaces. The finite-dimensional law fixes this law. -/
theorem brownianSegment_law_unique {μ : Measure Ω} {ν : Measure Ω'}
    {H : ℝ≥0} {W : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω' → ℝ}
    (hW : IsPreBrownianReal W μ) (hV : IsPreBrownianReal V ν)
    (hcW : ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W t w))
    (hcV : ∀ᵐ w ∂ν, Continuous (fun t : BrownianTimes H => V t w)) :
    μ.map (brownianSegment H W) = ν.map (brownianSegment H V) := by
  let P (J : Finset (BrownianTimes H)) :=
    (BrownianReal.projectiveFamily (J.map (segmentTimeEmbedding H))).map
      (segmentTimeProjection J)
  let : ∀ J : Finset (BrownianTimes H), IsFiniteMeasure (P J) := fun J => by
    dsimp [P]
    infer_instance
  let F (w : Ω) (t : BrownianTimes H) := brownianSegment H W w t
  let G (w : Ω') (t : BrownianTimes H) := brownianSegment H V w t
  have hFm : AEMeasurable F μ :=
    (segmentEval_measurable H).comp_aemeasurable (aemeasurable_brownianSegment hW hcW)
  have hGm : AEMeasurable G ν :=
    (segmentEval_measurable H).comp_aemeasurable (aemeasurable_brownianSegment hV hcV)
  have hFP : IsProjectiveLimit (μ.map F) P := by
    intro J
    have hm : Measurable (J.restrict : (BrownianTimes H → ℝ) → (J → ℝ)) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hFm]
    exact (hasLaw_brownianSegment_finset hW hcW J).map_eq
  have hGP : IsProjectiveLimit (ν.map G) P := by
    intro J
    have hm : Measurable (J.restrict : (BrownianTimes H → ℝ) → (J → ℝ)) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hGm]
    exact (hasLaw_brownianSegment_finset hV hcV J).map_eq
  apply segmentEval_map_injective H
  rw [AEMeasurable.map_map_of_aemeasurable (segmentEval_measurable H).aemeasurable
      (aemeasurable_brownianSegment hW hcW),
    AEMeasurable.map_map_of_aemeasurable (segmentEval_measurable H).aemeasurable
      (aemeasurable_brownianSegment hV hcV)]
  exact hFP.unique hGP

variable {ι κ : Type*}

/-- Restrict a raw array of coordinate paths to the finite horizon. -/
private def segmentRestrict (H : ℝ≥0) (w : ι → ℝ≥0 → ℝ) (i : ι) (t : BrownianTimes H) : ℝ :=
  w i t

private theorem segmentRestrict_measurable (H : ℝ≥0) :
    Measurable (segmentRestrict H (ι := ι)) := Measurable.of_eval
  (fun i => Measurable.of_eval (fun t => (measurable_pi_apply t.val).comp (measurable_pi_apply i)))

/-- Selecting continuous segments preserves independence of the Brownian coordinates. -/
theorem brownianSegment_coordinate_independence {μ : Measure Ω} {H : ℝ≥0}
    {W : ι → ℝ≥0 → Ω → ℝ}
    (hc : ∀ i, ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W i t w))
    (hInd : iIndepFun (fun i w t => W i t w) μ) :
    iIndepFun (fun i => brownianSegment H (W i)) μ := by
  have hr : iIndepFun (fun i w (t : BrownianTimes H) => W i t w) μ :=
    hInd.comp (fun _ (f : ℝ≥0 → ℝ) (t : BrownianTimes H) => f t.val)
      (fun _ => Measurable.of_eval (fun (t : BrownianTimes H) => measurable_pi_apply t.val))
  have hEval : iIndepFun (fun i w (t : BrownianTimes H) => brownianSegment H (W i) w t) μ := by
    apply hr.congr
    intro i
    filter_upwards [brownianSegment_ae_eval (hc i)] with w hw
    exact funext (fun t => (hw t).symm)
  rw [iIndepFun_iff_iIndep _ _ _] at hEval
  rw [iIndepFun_iff_iIndep _ _ _]
  have he :
      (fun i => (inferInstance : MeasurableSpace C(BrownianTimes H, ℝ)).comap
        (brownianSegment H (W i))) =
      (fun i => (inferInstance : MeasurableSpace (BrownianTimes H → ℝ)).comap
        (fun w t => brownianSegment H (W i) w t)) := by
    funext i
    rw [← segmentEval_comap H, MeasurableSpace.comap_comp]
    rfl
  rwa [he]

/-- The joint continuous-coordinate law agrees after any coordinate equivalence. -/
theorem brownianSegment_vector_law_unique [Finite ι] {μ : Measure Ω} {ν : Measure Ω'}
    {H : ℝ≥0} {W : ι → ℝ≥0 → Ω → ℝ} {V : κ → ℝ≥0 → Ω' → ℝ} (e : ι ≃ κ)
    (hW : ∀ i, IsPreBrownianReal (W i) μ) (hV : ∀ j, IsPreBrownianReal (V j) ν)
    (hcW : ∀ i, ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W i t w))
    (hcV : ∀ j, ∀ᵐ w ∂ν, Continuous (fun t : BrownianTimes H => V j t w))
    (hI : iIndepFun (fun i w t => W i t w) μ)
    (hJ : iIndepFun (fun j w t => V j t w) ν) :
    μ.map (fun w i => brownianSegment H (W i) w) =
      ν.map (fun w i => brownianSegment H (V (e i)) w) := by
  let := Fintype.ofFinite ι
  let Q (i : ι) := μ.map (brownianSegment H (W i))
  have hP (i : ι) : HasLaw (brownianSegment H (W i)) (Q i) μ :=
    ⟨aemeasurable_brownianSegment (hW i) (hcW i), rfl⟩
  have hR (i : ι) : HasLaw (brownianSegment H (V (e i))) (Q i) ν :=
    ⟨aemeasurable_brownianSegment (hV (e i)) (hcV (e i)),
      (brownianSegment_law_unique (hW i) (hV (e i)) (hcW i) (hcV (e i))).symm⟩
  have hA := (brownianSegment_coordinate_independence hcW hI).hasLaw_pi hP
  have hB := (brownianSegment_coordinate_independence (fun i => hcV (e i))
    (hJ.precomp e.injective)).hasLaw_pi hR
  exact hA.map_eq.trans hB.map_eq.symm

private def segmentVectorEval {H : ℝ≥0} (f : ι → C(BrownianTimes H, ℝ)) :
    ι → BrownianTimes H → ℝ := fun i t => f i t

private theorem segmentVectorEval_comap (H : ℝ≥0) :
    (inferInstance : MeasurableSpace (ι → BrownianTimes H → ℝ)).comap
      (segmentVectorEval (H := H)) =
        (inferInstance : MeasurableSpace (ι → C(BrownianTimes H, ℝ))) := by
  change (⨆ i : ι, (inferInstance : MeasurableSpace (BrownianTimes H → ℝ)).comap
      (fun a : ι → BrownianTimes H → ℝ => a i)).comap (segmentVectorEval (H := H)) =
    ⨆ i : ι, (inferInstance : MeasurableSpace C(BrownianTimes H, ℝ)).comap
      (fun a : ι → C(BrownianTimes H, ℝ) => a i)
  rw [MeasurableSpace.comap_iSup]
  congr 1
  funext i
  simp only [← segmentEval_comap H, MeasurableSpace.comap_comp]
  rfl

/-- Independence of the initial state and the raw Brownian inputs persists for the continuous
segments. -/
theorem brownianSegment_indep_initial [Finite ι] {μ : Measure Ω} {H : ℝ≥0}
    {W : ι → ℝ≥0 → Ω → ℝ} {B : Type*} [MeasurableSpace B] {X : Ω → B}
    (hc : ∀ i, ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W i t w))
    (hInd : IndepFun X (fun w i t => W i t w) μ) :
    IndepFun X (fun w i => brownianSegment H (W i) w) μ := by
  have hRaw : IndepFun X (fun w => segmentRestrict H (fun i t => W i t w)) μ :=
    hInd.comp measurable_id (segmentRestrict_measurable H)
  have hEval : IndepFun X
      (fun w => segmentVectorEval (fun i => brownianSegment H (W i) w)) μ := by
    apply hRaw.congr (Filter.EventuallyEq.rfl)
    have hAgree := ae_all_iff.2 (fun i => brownianSegment_ae_eval (hc i))
    filter_upwards [hAgree] with w hw
    exact funext (fun i => funext (fun t => (hw i t).symm))
  apply indepFun_iff_measure_inter_preimage_eq_mul.2
  intro s t hs ht
  have ht' : MeasurableSet[(inferInstance : MeasurableSpace (ι → BrownianTimes H → ℝ)).comap
      (segmentVectorEval (H := H))] t := by
    rw [segmentVectorEval_comap H]
    exact ht
  obtain ⟨u, hu, rfl⟩ := MeasurableSpace.measurableSet_comap.mp ht'
  exact hEval.measure_inter_preimage_eq_mul _ _ hs hu

/-- With a given initial law (in particular the common Gibbs law), the joint input law is its
product with the joint continuous Brownian law. -/
theorem hasLaw_initial_brownianSegments [Finite ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : ℝ≥0}
    {W : ι → ℝ≥0 → Ω → ℝ} {B : Type*} [MeasurableSpace B] {X : Ω → B} {ρ : Measure B}
    (hX : HasLaw X ρ μ) (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (hc : ∀ i, ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W i t w))
    (hInd : IndepFun X (fun w i t => W i t w) μ) :
    HasLaw (fun w => (X w, fun i => brownianSegment H (W i) w))
      (ρ.prod (μ.map (fun w i => brownianSegment H (W i) w))) μ := by
  have hBW : HasLaw (fun w i => brownianSegment H (W i) w)
      (μ.map (fun w i => brownianSegment H (W i) w)) μ :=
    ⟨AEMeasurable.of_eval (fun i => aemeasurable_brownianSegment (hW i) (hc i)), rfl⟩
  exact (brownianSegment_indep_initial hc hInd).hasLaw_prod hX hBW

/-- After aligning the initial law and the coordinates, the joint initial and continuous-noise
input law agrees across the two sample spaces. -/
theorem initial_brownianSegments_law_unique [Finite ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {H : ℝ≥0}
    {W : ι → ℝ≥0 → Ω → ℝ} {V : κ → ℝ≥0 → Ω' → ℝ} (e : ι ≃ κ)
    {B : Type*} [MeasurableSpace B] {X : Ω → B} {Y : Ω' → B} {ρ : Measure B}
    (hX : HasLaw X ρ μ) (hY : HasLaw Y ρ ν)
    (hW : ∀ i, IsPreBrownianReal (W i) μ) (hV : ∀ j, IsPreBrownianReal (V j) ν)
    (hcW : ∀ i, ∀ᵐ w ∂μ, Continuous (fun t : BrownianTimes H => W i t w))
    (hcV : ∀ j, ∀ᵐ w ∂ν, Continuous (fun t : BrownianTimes H => V j t w))
    (hI : iIndepFun (fun i w t => W i t w) μ)
    (hJ : iIndepFun (fun j w t => V j t w) ν)
    (hWX : IndepFun X (fun w i t => W i t w) μ)
    (hVY : IndepFun Y (fun w j t => V j t w) ν) :
    μ.map (fun w => (X w, fun i => brownianSegment H (W i) w)) =
      ν.map (fun w => (Y w, fun i => brownianSegment H (V (e i)) w)) := by
  have hReindex : Measurable (fun v : κ → ℝ≥0 → ℝ => fun i => v (e i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (e i))
  have hVYr : IndepFun Y (fun w i t => V (e i) t w) ν := hVY.comp measurable_id hReindex
  have hA := hasLaw_initial_brownianSegments hX hW hcW hWX
  have hB := hasLaw_initial_brownianSegments hY (fun i => hV (e i)) (fun i => hcV (e i)) hVYr
  have hLaw := brownianSegment_vector_law_unique e hW hV hcW hcV hI hJ
  rw [hA.map_eq, hB.map_eq, hLaw]

end C173
