/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.UniformCutoff
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.CutoffTest
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.UrysohnsLemma

/-! Compact hit cores, null boundaries, and convergence on continuity sets. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem hitMap_measurable {Ω : Type} [MeasurableSpace Ω]
    (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map id).getD (0, 0))) :
    Measurable (fun p : ℝ × Ω => (p.1, (H p.1 p.2).getD (0, 0))) := by
  simpa only [Option.map_id, id_eq] using measurable_fst.prodMk hH

private theorem hitPoint_locallyFinite {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map id).getD (0, 0))) :
    IsLocallyFiniteMeasure (hitPointMeasure ν H) := by
  refine ⟨fun p => ⟨Prod.fst ⁻¹' Ioo (p.1 - 1) (p.1 + 1), ?_, ?_⟩⟩
  · exact continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith))
  · rw [hitPointMeasure, Measure.map_apply_of_aemeasurable (hitMap_measurable H hH).aemeasurable
      (measurable_fst measurableSet_Ioo)]
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    have he : (fun q : ℝ × Ω => (q.1, (H q.1 q.2).getD (0, 0))) ⁻¹'
        (Prod.fst ⁻¹' Ioo (p.1 - 1) (p.1 + 1)) = Ioo (p.1 - 1) (p.1 + 1) ×ˢ univ := by
      ext q
      simp
    rw [he]
    rw [Measure.prod_prod, measure_univ, mul_one, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top

instance hitCouple_packed_locallyFinite {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) : IsLocallyFiniteMeasure (packedHitMeasure h ε) := by
  unfold packedHitMeasure
  exact hitPoint_locallyFinite _ _ (measurable_packedFirstHit_output h ε Prod.snd measurable_snd _)

instance hitCouple_continuum_locallyFinite {k : ℕ} (h : TASEP.PackedWedge k) :
    IsLocallyFiniteMeasure (continuumHitMeasure h) := by
  unfold continuumHitMeasure
  let _ : IsProbabilityMeasure (gridGaussian (packedReflectionWedge h (h.time 0)).sites) := by
    unfold gridGaussian
    infer_instance
  exact hitPoint_locallyFinite _ _ (measurable_rootLeftFirstHit_output _ Prod.snd measurable_snd _)

theorem hitCouple_core_eq_ball (R : ℝ) : hitCore R = Metric.ball (0 : HitPoint) R := by
  ext p
  simp [hitCore, Metric.mem_ball, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]

theorem hitCouple_exists_null_core {k : ℕ} (h : TASEP.PackedWedge k) {a b : ℝ}
    (hab : a < b) : ∃ R ∈ Ioo a b, continuumHitMeasure h (frontier (hitCore R)) = 0 := by
  simpa only [hitCouple_core_eq_ball, ← Metric.thickening_singleton] using
    exists_null_frontier_thickening (continuumHitMeasure h) ({0} : Set HitPoint) hab

private theorem hitPoint_time_nonneg {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map id).getD (0, 0)))
    (ht : ∀ z w q, H z w = some q → 0 ≤ q.1) :
    ∀ᵐ p ∂hitPointMeasure ν H, 0 ≤ p.2.1 := by
  rw [ae_iff]
  have hm : MeasurableSet {p : HitPoint | ¬ 0 ≤ p.2.1} :=
    (measurableSet_le (f := fun _ : HitPoint => (0 : ℝ))
      (g := fun p : HitPoint => p.2.1) measurable_const (measurable_fst.comp measurable_snd)).compl
  rw [hitPointMeasure, Measure.map_apply_of_aemeasurable (hitMap_measurable H hH).aemeasurable hm]
  apply measure_mono_null (t := ∅) _ (by simp)
  -- The restricted measure gives zero mass to this preimage, as it is empty.
  intro p hp
  change ¬ 0 ≤ ((H p.1 p.2).getD (0, 0)).1 at hp
  cases hq : H p.1 p.2 with
  | none => exact (hp (by simp [hq])).elim
  | some q => exact (hp (by simpa only [hq, Option.getD_some] using ht _ _ _ hq)).elim

theorem hitCouple_packed_time {k : ℕ} (h : TASEP.PackedWedge k) (ε : TASEP.Positive) :
    ∀ᵐ p ∂packedHitMeasure h ε, 0 ≤ p.2.1 := by
  apply hitPoint_time_nonneg _ _ (measurable_packedFirstHit_output h ε Prod.snd measurable_snd _)
  rintro z w ⟨s, y⟩ hh
  obtain ⟨d, rfl, _, _⟩ := packedHitTail_success h ε z w hh
  exact mul_nonneg ε.property.le (Nat.cast_nonneg d.val)

theorem hitCouple_continuum_time {k : ℕ} (h : TASEP.PackedWedge k) :
    ∀ᵐ p ∂continuumHitMeasure h, 0 ≤ p.2.1 := by
  let g := packedReflectionWedge h (h.time 0)
  apply hitPoint_time_nonneg _ _ (measurable_rootLeftFirstHit_output g Prod.snd measurable_snd _)
  classical
  intro z w q hh
  unfold rootLeftFirstHit at hh
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hh
  have hm := ((packed_sort_head_eq_some (ι := OrderDual g.sites) _ d).mp hd).1
  exact neg_nonneg.mpr (Finset.mem_filter.mp hm).2.1

private theorem hitCutoff {K U : Set HitPoint} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ F : BoundedContinuousFunction HitPoint ℝ, HasCompactSupport F ∧
      ∀ (μ : Measure HitPoint) [IsLocallyFiniteMeasure μ], μ U ≠ ∞ →
        μ.real K ≤ (∫ p, F p ∂μ) ∧ (∫ p, F p ∂μ) ≤ μ.real U := by
  obtain ⟨f, hfK, hfU, hfSupp, hf⟩ :=
    exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hKU)
  let F : BoundedContinuousFunction HitPoint ℝ :=
    BoundedContinuousFunction.mkOfBound f 1 fun x y => by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [(hf x).1, (hf y).2], by linarith only [(hf x).2, (hf y).1]⟩
  refine ⟨F, hfSupp, fun μ _ hUfin => ?_⟩
  have hint : Integrable f μ := f.continuous.integrable_of_hasCompactSupport hfSupp
  have hi {S : Set HitPoint} (hS : MeasurableSet S) (hfin : μ S ≠ ∞) :
      Integrable (S.indicator (1 : HitPoint → ℝ)) μ :=
    (integrableOn_const hfin).integrable_indicator hS
  constructor
  · rw [← integral_indicator_one hK.measurableSet]
    exact integral_mono (hi hK.measurableSet hK.measure_ne_top) hint fun p => by
      by_cases hp : p ∈ K
      · rw [indicator_of_mem hp]
        change (1 : ℝ) ≤ f p
        rw [hfK hp]
        exact le_rfl
      · rw [indicator_of_notMem hp]
        exact (hf p).1
  · rw [← integral_indicator_one hU.measurableSet]
    exact integral_mono hint (hi hU.measurableSet hUfin) fun p => by
      by_cases hp : p ∈ U
      · rw [indicator_of_mem hp]
        exact (hf p).2
      · rw [indicator_of_notMem hp]
        change f p ≤ (0 : ℝ)
        rw [hfU hp]
        exact le_rfl

/-- Compact-test convergence on relatively compact continuity sets. -/
theorem hitCouple_tendsto_cell_real {k : ℕ} (h : TASEP.PackedWedge k)
    {S : Set HitPoint} (hS : IsCompact (closure S))
    (hnull : continuumHitMeasure h (frontier S) = 0) :
    Tendsto (fun ε => (packedHitMeasure h ε).real S) positiveAtZero
      (𝓝 ((continuumHitMeasure h).real S)) := by
  let μ := continuumHitMeasure h
  have hi : μ (interior S) = μ S := measure_interior_of_null_frontier hnull
  have hc : μ (closure S) = μ S := measure_closure_of_null_frontier hnull
  have hfin (ν : Measure HitPoint) [IsLocallyFiniteMeasure ν] :
      ν S ≠ ∞ := ne_top_of_le_ne_top hS.measure_ne_top (measure_mono subset_closure)
  apply tendsto_order.2
  constructor
  · intro l hl
    by_cases hneg : l < 0
    · exact Eventually.of_forall fun _ => hneg.trans_le ENNReal.toReal_nonneg
    have hl' : ENNReal.ofReal l < μ (interior S) := by
      rw [hi, ← ENNReal.ofReal_toReal (hfin μ)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt hneg)).2 hl
    obtain ⟨K, hKi, hK, hKl⟩ := isOpen_interior.exists_lt_isCompact hl'
    obtain ⟨F, hF, hbounds⟩ := hitCutoff hK isOpen_interior hKi
    have hbelow : l < μ.real K := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal (le_of_not_gt hneg)] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hK.measure_ne_top).2 hKl
    have hint := (tendsto_packedHitMeasure_compactTest h F hF).eventually_const_lt
      (hbelow.trans_le (hbounds μ (ne_top_of_le_ne_top (hfin μ)
        (measure_mono interior_subset))).1)
    filter_upwards [hint] with ε hε
    exact hε.trans_le <| (hbounds _ (ne_top_of_le_ne_top (hfin _) (measure_mono
      interior_subset))).2.trans
      (measureReal_mono interior_subset (hfin _))
  · intro u hu
    have hu0 : 0 < u := ENNReal.toReal_nonneg.trans_lt hu
    have hu' : μ (closure S) < ENNReal.ofReal u := by
      rw [hc, ← ENNReal.ofReal_toReal (hfin μ)]
      exact (ENNReal.ofReal_lt_ofReal_iff hu0).2 hu
    obtain ⟨V, hSV, hV, hVu⟩ := (closure S).exists_isOpen_lt_of_lt _ hu'
    obtain ⟨K, hK, hSK⟩ := exists_compact_superset hS
    let U := V ∩ interior K
    have hUfin (ν : Measure HitPoint) [IsLocallyFiniteMeasure ν] : ν U ≠ ∞ :=
      ne_top_of_le_ne_top hK.measure_ne_top (measure_mono (inter_subset_right.trans
        interior_subset))
    obtain ⟨F, hF, hbounds⟩ :=
      hitCutoff hS (hV.inter isOpen_interior) (subset_inter hSV hSK)
    have habove : μ.real U < u := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal hu0.le] using
        (ENNReal.toReal_lt_toReal (hUfin μ) ENNReal.ofReal_ne_top).2
          ((measure_mono inter_subset_left).trans_lt hVu)
    filter_upwards [(tendsto_packedHitMeasure_compactTest h F hF).eventually_lt_const
      ((hbounds μ (hUfin μ)).2.trans_lt habove)] with ε hε
    exact ((measureReal_mono subset_closure hS.measure_ne_top).trans
      (hbounds _ (hUfin _)).1).trans_lt hε

end KPZDirectedLandscape.KPZFixedPoint
