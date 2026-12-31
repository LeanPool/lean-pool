/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Ito.DeterministicLimits
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts

/-! # Time integrals on a finite horizon

Time increments, horizon transport and cumulative-integral continuity
for the common-endpoint argument in [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- The one-sided time derivative of a closed-horizon C12 function is
continuous on its real time interval; [BI-3.4a]. -/
theorem C12Function.continuousOn_timeDeriv
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T)
    (x : EuclideanSpace ℝ ι) :
    ContinuousOn (fun t : ℝ => F.timeDeriv t x) (Set.Icc (0 : ℝ) (T : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have htime : Continuous (fun t : Set.Icc (0 : ℝ) (T : ℝ) =>
      (⟨⟨t.val, t.property.1⟩, t.property.2⟩ : Set.Iic T)) :=
    (continuous_subtypeVal.nnRealMk _).subtype_mk _
  exact F.continuous_timeDeriv.comp (htime.prodMk continuous_const)

/-- Time increments are the ordinary integral of the declared within-time
 derivative, including the horizon endpoints and zero horizon; [BI-3.4a]. -/
theorem C12Function.time_increment
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T)
    (s u : Set.Iic T) (hsu : s ≤ u) (x : EuclideanSpace ℝ ι) :
    IntervalIntegrable (fun t : ℝ => F.timeDeriv t x) volume (s.val : ℝ) (u.val : ℝ) ∧
      F.toFun (u.val : ℝ) x - F.toFun (s.val : ℝ) x =
        ∫ t in (s.val : ℝ)..(u.val : ℝ), F.timeDeriv t x := by
  have hsuR : (s.val : ℝ) ≤ (u.val : ℝ) := hsu
  have hsub : Set.Icc (s.val : ℝ) (u.val : ℝ) ⊆ Set.Icc (0 : ℝ) (T : ℝ) :=
    Set.Icc_subset_Icc s.val.val_nonneg u.property
  have hint := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hsuR
    ((F.continuousOn_timeDeriv x).mono hsub)
  refine ⟨hint, ?_⟩
  apply Eq.symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t : ℝ => F.toFun t x) hsuR _ _ hint
  · intro t ht
    have ht' := hsub ht
    exact (F.hasDerivWithinAt ⟨⟨t, ht'.1⟩, ht'.2⟩ x).continuousWithinAt.mono hsub
  · intro t ht
    have ht0 : 0 < t := s.val.val_nonneg.trans_lt ht.1
    have htT : t < (T : ℝ) := ht.2.trans_le u.property
    exact (F.hasDerivWithinAt ⟨⟨t, ht0.le⟩, htT.le⟩ x).hasDerivAt (Icc_mem_nhds ht0 htT)

/-- Integrable real-time functions pull back to the actual time carrier,
with the same integrals on ordered intervals; [BI-3.4a]. -/
theorem occupationTimeMeasure_setIntegral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ≥0} (g : ℝ → E)
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) (T : ℝ)) volume) :
    Integrable (fun v : Set.Iic T => g (v.val : ℝ)) (occupationTimeMeasure T) ∧
      ∀ s u : Set.Iic T, s ≤ u →
        (∫ v in Set.Ioc s u, g (v.val : ℝ) ∂occupationTimeMeasure T) =
          ∫ t in Set.Ioc (s.val : ℝ) (u.val : ℝ), g t := by
  let f := fun v : Set.Iic T => (v.val : ℝ)
  have hf : MeasurableEmbedding f :=
    (NNReal.isClosedEmbedding_coe.comp
      isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have he := OccupationExponential.map_occupationTimeMeasure T
  have hgi : Integrable g ((occupationTimeMeasure T).map f) := by
    rw [he]
    exact hg
  refine ⟨hf.integrable_map_iff.mp hgi, ?_⟩
  intro s u _
  have hsub : Set.Ioc (s.val : ℝ) (u.val : ℝ) ⊆ Set.Icc (0 : ℝ) (T : ℝ) :=
    fun t ht => ⟨s.val.val_nonneg.trans ht.1.le, ht.2.trans u.property⟩
  have hpre : f ⁻¹' Set.Ioc (s.val : ℝ) (u.val : ℝ) = Set.Ioc s u := by
    ext v
    rfl
  have hm := hf.setIntegral_map (μ := occupationTimeMeasure T) g (Set.Ioc (s.val : ℝ) (u.val : ℝ))
  rw [he, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub, hpre] at hm
  exact hm.symm

/-- Time increments equal the finite-horizon time integral of the given
time derivative, with integrability on the whole horizon; [BI-3.4a]. -/
theorem C12Function.time_increment_occupation
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T)
    (x : EuclideanSpace ℝ ι) :
    Integrable (fun v : Set.Iic T => F.timeDeriv (v.val : ℝ) x) (occupationTimeMeasure T) ∧
      ∀ s u : Set.Iic T, s ≤ u →
        F.toFun (u.val : ℝ) x - F.toFun (s.val : ℝ) x =
          ∫ v in Set.Ioc s u, F.timeDeriv (v.val : ℝ) x ∂occupationTimeMeasure T := by
  have hdt := (F.continuousOn_timeDeriv x).integrableOn_Icc (μ := volume)
  obtain ⟨hi, he⟩ := occupationTimeMeasure_setIntegral_eq (fun t => F.timeDeriv t x) hdt
  refine ⟨hi, ?_⟩
  intro s u hsu
  rw [he s u hsu, ← intervalIntegral.integral_of_le (show (s.val : ℝ) ≤ (u.val : ℝ) from hsu)]
  exact (F.time_increment s u hsu x).2

/-- Time differences in the partition telescope converge to the pathwise
time-derivative integral. The spatial state is held at the right endpoint
of each cell, exactly as in the time-space Taylor split of [BI-3.4a]. -/
theorem C12Function.tendsto_time_increments
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T)
    (p : ℕ → TimePartition T) (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (X : Set.Iic T → EuclideanSpace ℝ ι) (hX : Continuous X) :
    Integrable (fun v : Set.Iic T => F.timeDeriv (v.val : ℝ) (X v)) (occupationTimeMeasure T) ∧
      Tendsto (fun n => ∑ k : Fin (p n).count,
        (F.toFun (((p n).point k.succ).val : ℝ) (X ((p n).point k.succ)) -
          F.toFun (((p n).point k.castSucc).val : ℝ) (X ((p n).point k.succ)))) atTop
        (𝓝 (∫ v, F.timeDeriv (v.val : ℝ) (X v) ∂occupationTimeMeasure T)) := by
  classical
  let μ := occupationTimeMeasure T
  let V (n : ℕ) (v : Set.Iic T) := ∑ k : Fin (p n).count,
    (Set.Ioc ((p n).point k.castSucc) ((p n).point k.succ)).indicator
      (fun u => F.timeDeriv (u.val : ℝ) (X ((p n).point k.succ))) v
  have hVm (n : ℕ) : AEStronglyMeasurable (V n) μ := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    apply AEStronglyMeasurable.indicator _ measurableSet_Ioc
    exact (F.continuous_timeDeriv.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hcompact : IsCompact ((Set.univ : Set (Set.Iic T)) ×ˢ Set.range X) := isCompact_univ.prod
    (isCompact_range hX)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn F.continuous_timeDeriv.continuousOn
  have hpos : ∀ᵐ v ∂μ, (0 : ℝ≥0) < v.val := by
    filter_upwards [μ.ae_ne ⟨0, T.val_nonneg⟩] with v hv
    apply pos_iff_ne_zero.mpr
    exact fun hv0 => hv (Subtype.ext hv0)
  have hVb (n : ℕ) : ∀ᵐ v ∂μ, ‖V n v‖ ≤ M := by
    filter_upwards [hpos] with v hv
    obtain ⟨k, hk⟩ := (p n).exists_cell v hv
    dsimp only [V]
    rw [(p n).cellSum_fun_eq (fun k u => F.timeDeriv (u.val : ℝ) (X ((p n).point k.succ))) v k hk]
    exact hM (v, X ((p n).point k.succ))
      ⟨Set.mem_univ _, ⟨(p n).point k.succ, rfl⟩⟩
  have hVlim : ∀ᵐ v ∂μ, Tendsto (fun n => V n v) atTop
      (𝓝 (F.timeDeriv (v.val : ℝ) (X v))) := by
    filter_upwards [hpos] with v hv
    choose k hk using (fun n => (p n).exists_cell v hv)
    have ht := TimePartition.tendsto_cell_right p hmesh v k hk
    have hh := F.continuous_timeDeriv.continuousAt.tendsto.comp
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).prodMk_nhds
        (hX.continuousAt.tendsto.comp ht))
    have he (n : ℕ) : V n v = F.timeDeriv (v.val : ℝ) (X ((p n).point (k n).succ)) :=
      (p n).cellSum_fun_eq _ v (k n) (hk n)
    simpa only [he, Function.comp_def] using hh
  have hInt : Integrable (fun v : Set.Iic T => F.timeDeriv (v.val : ℝ) (X v)) μ :=
    (F.continuous_timeDeriv.comp (continuous_id.prodMk hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum (n : ℕ) : (∫ v, V n v ∂μ) = ∑ k : Fin (p n).count,
      (F.toFun (((p n).point k.succ).val : ℝ) (X ((p n).point k.succ)) -
        F.toFun (((p n).point k.castSucc).val : ℝ) (X ((p n).point k.succ))) := by
    unfold V
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [integral_indicator measurableSet_Ioc]
      exact ((F.time_increment_occupation (X ((p n).point k.succ))).2 _ _
        ((p n).monotone_point (Fin.castSucc_le_succ k))).symm
    · intro k _
      exact ((F.time_increment_occupation (X ((p n).point k.succ))).1).indicator measurableSet_Ioc
  refine ⟨hInt, ?_⟩
  have hh := tendsto_integral_of_dominated_convergence (fun _ => M) hVm (integrable_const M) hVb
    hVlim
  simpa only [hsum] using hh

/-- Left-endpoint time sums converge to the finite-horizon integral for
every continuous real function, with its integrability included; [BI-3.4a]. -/
theorem TimePartition.tendsto_timeSum {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (G : Set.Iic T → ℝ) (hG : Continuous G) :
    Integrable G (occupationTimeMeasure T) ∧
      Tendsto (fun n => ∑ k : Fin (p n).count,
        G ((p n).point k.castSucc) *
          ((((p n).point k.succ).val : ℝ) - (((p n).point k.castSucc).val : ℝ))) atTop
        (𝓝 (∫ v, G v ∂occupationTimeMeasure T)) := by
  classical
  let μ := occupationTimeMeasure T
  have hGint : Integrable G μ :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsm (n : ℕ) : AEStronglyMeasurable ((p n).leftStep G) μ := by
    unfold TimePartition.leftStep
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    exact aestronglyMeasurable_const.indicator measurableSet_Ioc
  have hpos : ∀ᵐ v ∂μ, (0 : ℝ≥0) < v.val := by
    filter_upwards [μ.ae_ne ⟨0, T.val_nonneg⟩] with v hv
    apply pos_iff_ne_zero.mpr
    exact fun hv0 => hv (Subtype.ext hv0)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have hb (n : ℕ) : ∀ᵐ v ∂μ, ‖(p n).leftStep G v‖ ≤ M := by
    filter_upwards [hpos] with v hv
    obtain ⟨k, hk⟩ := (p n).exists_cell v hv
    rw [(p n).leftStep_eq G v k hk]
    exact hM _ (Set.mem_univ _)
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => M) hsm
    (integrable_const M) hb (hpos.mono (fun v hv => TimePartition.tendsto_leftStep p hmesh G hG v
      hv))
  have he (n : ℕ) : (∫ v, (p n).leftStep G v ∂μ) =
      ∑ k : Fin (p n).count, G ((p n).point k.castSucc) *
        ((((p n).point k.succ).val : ℝ) - (((p n).point k.castSucc).val : ℝ)) := by
    unfold TimePartition.leftStep
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def]
      change ((occupationTimeMeasure T) (Set.Ioc ((p n).point k.castSucc) ((p n).point
        k.succ))).toReal * _ = _
      rw [occupationTimeMeasure_Ioc_provider _ _ ((p n).monotone_point (Fin.castSucc_le_succ k)),
        ENNReal.toReal_ofReal (sub_nonneg.mpr
          (show (((p n).point k.castSucc).val : ℝ) ≤ (((p n).point k.succ).val : ℝ) from
            (p n).monotone_point (Fin.castSucc_le_succ k))), mul_comm]
    · intro k _
      exact (integrable_const _).indicator measurableSet_Ioc
  exact ⟨hGint, by simpa only [he] using hlim⟩

/-- Restriction of a finite-variation path to a shorter horizon still
has finite variation; [BI-3.4a]. -/
theorem boundedVariation_restrictHorizon
    {E : Type*} [PseudoEMetricSpace E] {T : ℝ≥0} {A : Set.Iic T → E}
    (hA : BoundedVariationOn A Set.univ) (u : Set.Iic T) :
    BoundedVariationOn (fun v : Set.Iic u.val => A ⟨v.val,
        v.property.trans u.property⟩) Set.univ := by
  exact ne_top_of_le_ne_top hA (eVariationOn.comp_le_of_monotoneOn A
    (fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T))
      (fun _ _ _ _ h => h) (fun _ _ => Set.mem_univ _))

/-- The Stieltjes measure on a shorter horizon is the restriction of
the original measure, after inclusion of the time carrier; [BI-3.4a]. -/
theorem vectorMeasure_restrictHorizon_map
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {T : ℝ≥0}
    {A : Set.Iic T → E} (hA : BoundedVariationOn A Set.univ)
    (hc : Continuous A) (u : Set.Iic T) :
    (boundedVariation_restrictHorizon hA u).vectorMeasure.map
      (fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T)) =
        hA.vectorMeasure.restrict (Set.Iic u) := by
  let inc := fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T)
  have hi : Continuous inc := continuous_subtypeVal.subtype_mk _
  have hci : Continuous (fun v : Set.Iic u.val => A (inc v)) := hc.comp hi
  apply VectorMeasure.ext_of_Icc
  intro s t hst
  rw [VectorMeasure.map_apply _ hi.measurable measurableSet_Icc,
    VectorMeasure.restrict_apply _ measurableSet_Iic measurableSet_Icc]
  by_cases hs : s ≤ u
  · let s' : Set.Iic u.val := ⟨s.val, hs⟩
    let t' : Set.Iic u.val := ⟨min t.val u.val, min_le_right _ _⟩
    have hst' : s' ≤ t' := le_min hst hs
    have hpre : inc ⁻¹' Set.Icc s t = Set.Icc s' t' := by
      ext v
      change (s ≤ inc v ∧ inc v ≤ t) ↔ s' ≤ v ∧ v ≤ t'
      change (s.val ≤ v.val ∧ v.val ≤ t.val) ↔ s.val ≤ v.val ∧ v.val ≤ min t.val u.val
      rw [le_min_iff]
      exact ⟨fun h => ⟨h.1, h.2, v.property⟩, fun h => ⟨h.1, h.2.1⟩⟩
    have hinter : Set.Icc s t ∩ Set.Iic u = Set.Icc s (min t u) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, le_min_iff]
      tauto
    rw [hpre, hinter, (boundedVariation_restrictHorizon hA u).vectorMeasure_Icc hst',
      hA.vectorMeasure_Icc (le_min hst hs),
      hci.continuousAt.continuousWithinAt.rightLim_eq,
      hci.continuousAt.continuousWithinAt.leftLim_eq,
      hc.continuousAt.continuousWithinAt.rightLim_eq,
      hc.continuousAt.continuousWithinAt.leftLim_eq]
    have ht' : inc t' = min t u := Subtype.ext rfl
    have hs' : inc s' = s := Subtype.ext rfl
    rw [ht', hs']
  · have hpre : inc ⁻¹' Set.Icc s t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hs (hv.1.trans v.property)
    have hinter : Set.Icc s t ∩ Set.Iic u = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hs (hv.1.1.trans hv.2)
    rw [hpre, hinter, VectorMeasure.empty, VectorMeasure.empty]

/-- Inclusion of the shorter time carrier maps its occupation measure
to the original measure restricted through that endpoint; [BI-3.4a]. -/
theorem occupationTimeMeasure_restrictHorizon_map {T : ℝ≥0} (u : Set.Iic T) :
    (occupationTimeMeasure u.val).map
      (fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T)) =
        (occupationTimeMeasure T).restrict (Set.Iic u) := by
  exact OccupationExponential.map_time_prefix u

/-- Continuous Stieltjes integrals on a shorter horizon are the original
pathwise integrals through that endpoint, with integrability on both
carriers included; [BI-3.4a]. -/
theorem stieltjes_integral_restrictHorizon
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ≥0} {A : Set.Iic T → E} (hA : BoundedVariationOn A Set.univ)
    (hc : Continuous A) (u : Set.Iic T) (L : Set.Iic T → E →L[ℝ] G) (hL : Continuous L) :
    hA.vectorMeasure.Integrable L ∧
      (boundedVariation_restrictHorizon hA u).vectorMeasure.Integrable
        (fun v : Set.Iic u.val => L ⟨v.val, v.property.trans u.property⟩) ∧
      (∫ᵛ v : Set.Iic u.val, L ⟨v.val, v.property.trans u.property⟩
        ∂[(ContinuousLinearMap.apply ℝ G).flip; (boundedVariation_restrictHorizon hA
          u).vectorMeasure]) =
        ∫ᵛ v in Set.Iic u, L v ∂[(ContinuousLinearMap.apply ℝ G).flip; hA.vectorMeasure] := by
  let inc := fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T)
  have hi : Continuous inc := continuous_subtypeVal.subtype_mk _
  have hinj : Function.Injective inc := fun v w h =>
    Subtype.ext (congrArg (fun t : Set.Iic T => t.val) h)
  have he := (hi.isClosedEmbedding hinj).integral_map_vectorMeasure
    (μ := (boundedVariation_restrictHorizon hA u).vectorMeasure)
    (B := (ContinuousLinearMap.apply ℝ G).flip) (f := L)
  rw [vectorMeasure_restrictHorizon_map hA hc u] at he
  exact ⟨hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (hL.comp hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), he.symm⟩

/-- Continuous ordinary time integrals on a shorter horizon are the
original integrals through that endpoint, with both integrability
conditions included; [BI-3.4a]. -/
theorem time_integral_restrictHorizon
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ≥0} (u : Set.Iic T) (g : Set.Iic T → G) (hg : Continuous g) :
    Integrable g (occupationTimeMeasure T) ∧
      Integrable (fun v : Set.Iic u.val => g ⟨v.val,
          v.property.trans u.property⟩) (occupationTimeMeasure u.val) ∧
      (∫ v : Set.Iic u.val, g ⟨v.val, v.property.trans u.property⟩ ∂occupationTimeMeasure u.val) =
        ∫ v in Set.Iic u, g v ∂occupationTimeMeasure T := by
  let inc := fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T)
  have hi : Continuous inc := continuous_subtypeVal.subtype_mk _
  have hinj : Function.Injective inc := fun v w h =>
    Subtype.ext (congrArg (fun t : Set.Iic T => t.val) h)
  have he := (hi.isClosedEmbedding hinj).measurableEmbedding.integral_map
    (μ := occupationTimeMeasure u.val) g
  change (∫ y, g y ∂(occupationTimeMeasure u.val).map
    (OccupationExponential.prefixTime u)) = _ at he
  rw [OccupationExponential.map_time_prefix u] at he
  exact ⟨hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (hg.comp hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), he.symm⟩

/-- Away from the moving endpoint, an interval indicator is locally
constant as a function of that endpoint. This supplies dominated
convergence for the cumulative integrals of [BI-3.4a]. -/
theorem continuousAt_Iic_indicator_endpoint
    {α E : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [Zero E] [TopologicalSpace E] (f : α → E) (t v : α) (hne : v ≠ t) :
    ContinuousAt (fun u => (Set.Iic u).indicator f v) t := by
  classical
  rcases lt_or_gt_of_ne hne with hv | hv
  · change Tendsto (fun u => (Set.Iic u).indicator f v) (𝓝 t) (𝓝 ((Set.Iic t).indicator f v))
    rw [Set.indicator_of_mem (show v ∈ Set.Iic t from hv.le)]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioi_mem_nhds hv] with u hu
    exact (Set.indicator_of_mem (show v ∈ Set.Iic u from hu.le) f).symm
  · change Tendsto (fun u => (Set.Iic u).indicator f v) (𝓝 t) (𝓝 ((Set.Iic t).indicator f v))
    rw [Set.indicator_of_notMem (show v ∉ Set.Iic t from not_le.mpr hv)]
    apply tendsto_const_nhds.congr'
    filter_upwards [Iio_mem_nhds hv] with u hu
    exact (Set.indicator_of_notMem (show v ∉ Set.Iic u from not_le.mpr hu) f).symm

/-- Cumulative Stieltjes integrals of a continuous integrand against a
continuous finite-variation path are continuous in their endpoint.
Integrability is included; [BI-3.4a]. -/
theorem continuous_stieltjes_cumulative
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ≥0} {A : Set.Iic T → E} (hA : BoundedVariationOn A Set.univ)
    (hc : Continuous A) (L : Set.Iic T → E →L[ℝ] G) (hL : Continuous L) :
    hA.vectorMeasure.Integrable L ∧ Continuous (fun u =>
      ∫ᵛ v in Set.Iic u, L v ∂[(ContinuousLinearMap.apply ℝ G).flip; hA.vectorMeasure]) := by
  classical
  have hint : hA.vectorMeasure.Integrable L :=
    hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnull (u : Set.Iic T) : hA.vectorMeasure.variation {u} = 0 := by
    rw [hA.variation_vectorMeasure_singleton,
      hc.continuousAt.continuousWithinAt.rightLim_eq,
      hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self, eNorm_zero]
  refine ⟨hint, continuous_iff_continuousAt.mpr (fun u => ?_)⟩
  simp_rw [← VectorMeasure.integral_indicator measurableSet_Iic]
  apply VectorMeasure.continuousAt_of_dominated
    (B := (ContinuousLinearMap.apply ℝ G).flip)
    (μ := hA.vectorMeasure) (bound := fun v => ‖L v‖)
  · exact Filter.Eventually.of_forall (fun t =>
      hL.stronglyMeasurable.aestronglyMeasurable.indicator measurableSet_Iic)
  · exact Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall
      (fun v => norm_indicator_le_norm_self _ _))
  · exact hint.norm
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hnull u)] with v hv
    exact continuousAt_Iic_indicator_endpoint L u v (fun he => hv (he ▸ Set.mem_singleton u))

/-- Cumulative time integrals of a continuous integrand on the finite
horizon are continuous in their endpoint, with integrability included;
[BI-3.4a]. -/
theorem continuous_time_cumulative
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ≥0} (g : Set.Iic T → G) (hg : Continuous g) :
    Integrable g (occupationTimeMeasure T) ∧
      Continuous (fun u => ∫ v in Set.Iic u, g v ∂occupationTimeMeasure T) := by
  classical
  have hint : Integrable g (occupationTimeMeasure T) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint, continuous_iff_continuousAt.mpr (fun u => ?_)⟩
  simp_rw [← integral_indicator measurableSet_Iic]
  apply continuousAt_of_dominated
    (μ := occupationTimeMeasure T) (bound := fun v => ‖g v‖)
  · exact Filter.Eventually.of_forall (fun t =>
      hg.stronglyMeasurable.aestronglyMeasurable.indicator measurableSet_Iic)
  · exact Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall
      (fun v => norm_indicator_le_norm_self _ _))
  · exact hint.norm
  · filter_upwards [(occupationTimeMeasure T).ae_ne u] with v hv
    exact continuousAt_Iic_indicator_endpoint g u v hv
end PathLaws

end
