/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.Measures
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.FirstCrossing
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.VectorLimit
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.Oscillation
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence of compact first-hit tests

The height vector converges weakly. A closed tie neighborhood and a small
walk-oscillation event control the error of the continuous test used in
that weak convergence. The final integral uses the compact anchor support.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open TASEP

private def hitTieSet {k : ℕ} (h : PackedWedge k) (b : ℝ) : Set (Fin (k + 1) → ℝ) :=
  ⋃ i, {v | |v i - h.height i| ≤ b}

private theorem isClosed_hitTieSet {k : ℕ} (h : PackedWedge k) (b : ℝ) :
    IsClosed (hitTieSet h b) :=
  isClosed_iUnion_of_finite fun i => isClosed_le
    (((continuous_apply i).sub continuous_const).abs) continuous_const

private theorem hitTieSet_small {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (hz : z ≠ h.height 0) {p : ℝ} (hp : 0 < p) :
    ∃ b : ℝ, 0 < b ∧ (gaussianPeakLaw h z : Measure (Fin (k + 1) → ℝ)) (hitTieSet h b) <
      ENNReal.ofReal p := by
  let μ : Measure (Fin (k + 1) → ℝ) := gaussianPeakLaw h z
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : (⋂ n : ℕ, hitTieSet h (r n)) ⊆ ⋃ i, {v : Fin (k + 1) → ℝ | v i = h.height i} := by
    intro v hv
    by_contra hn
    have hpos (i : Fin (k + 1)) : 0 < |v i - h.height i| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun hh => hn (mem_iUnion.mpr ⟨i, hh⟩)))
    have hh := eventually_all.mpr fun i => hr.eventually_lt_const (hpos i)
    obtain ⟨n, hn'⟩ := hh.exists
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hv n)
    exact (not_le_of_gt (hn' i)) hi
  have hnull : μ (⋂ n : ℕ, hitTieSet h (r n)) = 0 := by
    apply measure_mono_null he
    exact measure_iUnion_null fun i => gaussianPeakLaw_no_tie h z hz i
  have ha : Antitone (fun n => hitTieSet h (r n)) := by
    intro a b hab v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    have hrab : r b ≤ r a := by
      dsimp [r]
      gcongr
    exact mem_iUnion.mpr ⟨i, le_trans hi hrab⟩
  have hl := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (isClosed_hitTieSet h (r n)).measurableSet.nullMeasurableSet) ha
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hl
  obtain ⟨n, hn⟩ := (hl.eventually_lt_const (ENNReal.ofReal_pos.mpr hp)).exists
  exact ⟨r n, by dsimp [r]; positivity, hn⟩

private theorem norm_hitTestReward (F : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (u : Option (ℝ × ℝ)) : ‖(u.map F).getD 0‖ ≤ ‖F‖ := by
  cases u with
  | none => simpa only [Option.map_none, Option.getD_none, norm_zero] using norm_nonneg F
  | some q => exact F.norm_coe_le_norm q

private theorem eventually_packed_reward_comparison {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) (hF : HasCompactSupport F)
    {α b p : ℝ} (hα : 0 < α) (hb : 0 < b) (hp : 0 < p) :
    ∀ᶠ ε in positiveAtZero, ∃ B : Set (ℕ → ℕ), MeasurableSet B ∧ geometricSequence.real B ≤ p ∧
      ∀ w ∉ B, (∀ i, b < |packedPeakHeights h ε z w i - h.height i|) →
        |((packedFirstHit h ε z (fun i => w i.val)).map F).getD 0 -
          targetSmoothedReward h F b (packedPeakHeights h ε z w)| ≤ α := by
  classical
  obtain ⟨R, hR⟩ := (hF.image continuous_fst).bddAbove
  let T := max 0 (max R (packedTargetTime h (Fin.last k))) + 1
  have hT : 0 ≤ T := by dsimp [T]; linarith [le_max_left (0 : ℝ) (max R (packedTargetTime h
    (Fin.last k)))]
  have hTpeak (i : Fin (k + 1)) : packedTargetTime h i < T := by
    have hi : packedTargetTime h i ≤ packedTargetTime h (Fin.last k) :=
      sub_le_sub_right (h.time_strictMono.monotone (Fin.le_last i)) (h.time 0)
    have hj := (le_max_right R (packedTargetTime h (Fin.last k))).trans
      (le_max_right (0 : ℝ) (max R (packedTargetTime h (Fin.last k))))
    linarith only [hi, hj, show T = _ from rfl]
  have hFT (t y : ℝ) (ht : T < t) : F (t, y) = 0 := by
    by_contra hh
    have ht' := hR (show t ∈ Prod.fst '' tsupport F from ⟨(t, y), subset_tsupport _ hh, rfl⟩)
    have hR' := (le_max_left R (packedTargetTime h (Fin.last k))).trans
      (le_max_right (0 : ℝ) (max R (packedTargetTime h (Fin.last k))))
    linarith only [ht, ht', hR', show T = _ from rfl]
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuous_iff.mp
    (hF.uniformContinuous_of_continuous F.continuous) α hα
  let η := min r (b / 4)
  have hη : 0 < η := lt_min hr (by positivity)
  obtain ⟨δ₀, hδ₀, hδ₀r, hsep⟩ := packed_target_windows_separated h hr
  obtain ⟨M, δ, hM, hδ, hδle, hcontrol⟩ := hitWindow_eventually_control (packedPeakIndex h)
    hT (half_pos hη) hp hδ₀
  have hcenters : ∀ᶠ ε in positiveAtZero, ∀ i,
      |ε.val * (packedPeakIndex h ε i : ℝ) - packedTargetTime h i| < δ ∧
        ε.val * (packedPeakIndex h ε i : ℝ) ≤ T := by
    refine eventually_all.mpr fun i => ?_
    have ht := tendsto_packedPeakIndex h i
    have hh := Metric.tendsto_nhds.mp ht δ hδ
    filter_upwards [hh, ht.eventually_lt_const (hTpeak i)] with ε he ht'
    exact ⟨by simpa only [Real.dist_eq] using he, ht'.le⟩
  have hn := packedHit_eventually_in_peak_windows h hδ
    (M := |z| + M + 1) (by positivity)
  filter_upwards [hcontrol, hcenters, hn, packedPeakIndex_eventually_spec h,
    packedHit_sqrt_mesh_tendsto_zero.eventually_lt_const
      (lt_min zero_lt_one (half_pos hη))] with ε hcontrol' hcenters' hnear hpeak' hs
  obtain ⟨B, hBmeas, hBprob, hwalk⟩ := hcontrol'
  refine ⟨B, hBmeas, hBprob, ?_⟩
  intro w hw₁ hgap
  have hgap' (i : Fin (k + 1)) : 3 * η < |packedPeakHeights h ε z w i - h.height i| := by
    linarith only [min_le_right r (b / 4), hgap i, hb]
  have hsη : Real.sqrt ε.val < η / 2 := hs.trans_le (min_le_right ..)
  rw [targetSmoothedReward_eq h F hb _ hgap]
  apply le_of_lt
  have hsep' (i j : Fin (k + 1)) (hij : i < j) : 2 * δ < packedTargetTime h j - packedTargetTime h i
    :=
    (mul_le_mul_of_nonneg_left hδle (by norm_num)).trans_lt (hsep i j hij)
  refine packed_cutoffReward_close h ε z w T _ F (δ := δ) (η := η)
    hα hFT ?hmod hsep' hgap' (by linarith) ?hnear ?hwalk ?hpeak
  case hmod =>
    intro t t' y y' ht hy
    rw [← Real.dist_eq]
    apply hmod
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨ht.trans_le (hδle.trans hδ₀r), hy.trans_le (min_le_left ..)⟩
  case hnear =>
    intro d hd
    have hh : packedHitTime h ε d ≤ T ∧ packedRoundedHeight ε z w d.val < packedHitThreshold h ε d
      := by
      simpa [packedCutoffHitIndices] using hd
    have hbounded := (hwalk w hw₁).1 d.val hh.1
    have herr := (abs_le.mp (packedRoundedHeight_error ε z w d.val)).1
    apply hnear d
    linarith only [hh.2, (abs_le.mp hbounded).2, herr, neg_abs_le z,
      hs.trans_le (min_le_left ..)]
  case hwalk =>
    intro d i hd
    have hcenter := (hcenters' i).1
    have ht : |ε.val * d.val - ε.val * (packedPeakIndex h ε i : ℝ)| ≤ 2 * δ := by
      change |packedHitTime h ε d - ε.val * (packedPeakIndex h ε i : ℝ)| ≤ 2 * δ
      rw [abs_le]
      constructor <;> linarith only [(abs_lt.mp hd).1, (abs_lt.mp hd).2,
        (abs_lt.mp hcenter).1, (abs_lt.mp hcenter).2]
    have hosc := (hwalk w hw₁).2 i d.val ht
    have herr := packedRoundedHeight_error ε z w d.val
    unfold packedPeakHeights
    rw [abs_lt]
    constructor <;> linarith only [(abs_le.mp herr).1, (abs_le.mp herr).2,
      (abs_lt.mp hosc).1, (abs_lt.mp hosc).2, hsη]
  case hpeak =>
    intro i
    obtain ⟨d, hi, _, hth⟩ := hpeak' i
    have htime : packedHitTime h ε d = ε.val * (packedPeakIndex h ε i : ℝ) := by
      rw [hi]; rfl
    refine ⟨d, by rw [htime]; exact (hcenters' i).2,
      by rw [htime]; exact (hcenters' i).1, ?_⟩
    linarith only [hth, (packedHit_scaled_height_bounds h ε i).1, hsη, hη]

private noncomputable def packedSequenceReward {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) (ε : Positive) (w : ℕ → ℕ) : ℝ :=
  ((packedFirstHit h ε z (fun i => w i.val)).map F).getD 0

private noncomputable def gaussianSequenceReward {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (F : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (w : (packedReflectionWedge h (h.time 0)).sites → ℝ) : ℝ :=
  ((rootLeftFirstHit (packedReflectionWedge h (h.time 0)) z w).map F).getD 0

private theorem hitTieSet_control {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (hz : z ≠ h.height 0) {p : ℝ} (hp : 0 < p) :
    ∃ b : ℝ, 0 < b ∧
      (gridGaussian (packedReflectionWedge h (h.time 0)).sites).real
        (gaussianPeakHeights h z ⁻¹' hitTieSet h b) ≤ p ∧
      ∀ᶠ ε in positiveAtZero, geometricSequence.real (packedPeakHeights h ε z ⁻¹' hitTieSet h b) ≤ p
        := by
  obtain ⟨b, hb, hB⟩ := hitTieSet_small h z hz (half_pos hp)
  let E := hitTieSet h b
  have hE := (isClosed_hitTieSet h b).measurableSet
  have hB' : (gaussianPeakLaw h z : Measure (Fin (k + 1) → ℝ)) E < ENNReal.ofReal p :=
    hB.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨b, hb, ?_, ?_⟩
  · change ((gridGaussian (packedReflectionWedge h (h.time 0)).sites).map
      (gaussianPeakHeights h z)) E < ENNReal.ofReal p at hB'
    rw [Measure.map_apply (continuous_gaussianPeakHeights h z).measurable hE] at hB'
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB'.le).trans (by rw [ENNReal.toReal_ofReal
      hp.le])
  · have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (tendsto_packedPeakLaw h z) (isClosed_hitTieSet h b)
    filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hB')] with ε hε
    change (geometricSequence.map (packedPeakHeights h ε z)) E < ENNReal.ofReal p at hε
    rw [Measure.map_apply (measurable_packedPeakHeights h ε z) hE] at hε
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hε.le).trans (by rw [ENNReal.toReal_ofReal
      hp.le])

private theorem gaussian_reward_integral_close {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) {b p : ℝ} (hb : 0 < b)
    (hp : (gridGaussian (packedReflectionWedge h (h.time 0)).sites).real
      (gaussianPeakHeights h z ⁻¹' hitTieSet h b) ≤ p) :
    let g := packedReflectionWedge h (h.time 0)
    |(∫ w, gaussianSequenceReward h z F w ∂gridGaussian g.sites) -
      ∫ w, targetSmoothedReward h F b (gaussianPeakHeights h z w) ∂gridGaussian g.sites| ≤
        (‖F‖ + (k + 1 : ℝ) * ‖F‖) * p := by
  let g := packedReflectionWedge h (h.time 0)
  let _ : IsProbabilityMeasure (gridGaussian g.sites) := by unfold gridGaussian; infer_instance
  let G := targetSmoothedReward h F b
  let A := gaussianSequenceReward h z F
  have hA : Measurable A := measurable_rootLeftFirstHit_testAt g z F
  have hgood (w : g.sites → ℝ) (hw : w ∉ gaussianPeakHeights h z ⁻¹' hitTieSet h b) :
      |A w - G (gaussianPeakHeights h z w)| ≤ 0 := by
    have hnot (i : Fin (k + 1)) : b < |gaussianPeakHeights h z w i - h.height i| :=
      lt_of_not_ge (fun hh => hw (mem_iUnion.mpr ⟨i, hh⟩))
    have he : A w = targetHitReward h F (gaussianPeakHeights h z w) := by
      unfold A gaussianSequenceReward
      rw [rootLeftFirstHit_eq_target, Option.map_map]
      rfl
    rw [he, show G (gaussianPeakHeights h z w) =
      targetHitReward h F (gaussianPeakHeights h z w) from targetSmoothedReward_eq h F hb _ hnot,
      sub_self, abs_zero]
  have he := packed_probability_integral_close (gridGaussian g.sites) hA
    (G.continuous.measurable.comp (continuous_gaussianPeakHeights h z).measurable)
    (le_refl (0 : ℝ)) (fun w => norm_hitTestReward F (rootLeftFirstHit g z w))
    (fun w => (G.norm_coe_le_norm _).trans (norm_targetSmoothedReward_le h F b))
    ((isClosed_hitTieSet h b).measurableSet.preimage
      (continuous_gaussianPeakHeights h z).measurable) hgood
  exact he.trans (by rw [zero_add]; gcongr)

private theorem eventually_packed_reward_integral_close {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) (hF : HasCompactSupport F)
    {α b p : ℝ} (hα : 0 < α) (hb : 0 < b) (hp : 0 < p)
    (hbad : ∀ᶠ ε in positiveAtZero, geometricSequence.real
      (packedPeakHeights h ε z ⁻¹' hitTieSet h b) ≤ p) :
    ∀ᶠ ε in positiveAtZero, |(∫ w, packedSequenceReward h z F ε w ∂geometricSequence) -
      ∫ w, targetSmoothedReward h F b (packedPeakHeights h ε z w) ∂geometricSequence| ≤
        α + (‖F‖ + (k + 1 : ℝ) * ‖F‖) * (p + p) := by
  filter_upwards [eventually_packed_reward_comparison h z F hF hα hb hp, hbad] with ε hcompare hbad'
  obtain ⟨B, hBmeas, hBprob, hw⟩ := hcompare
  let E := hitTieSet h b
  let G := targetSmoothedReward h F b
  let B' := B ∪ (packedPeakHeights h ε z ⁻¹' E)
  have hB' : MeasurableSet B' := hBmeas.union
    ((isClosed_hitTieSet h b).measurableSet.preimage (measurable_packedPeakHeights h ε z))
  have hBp : geometricSequence.real B' ≤ p + p :=
    (measureReal_union_le ..).trans (add_le_add hBprob hbad')
  have hpwa (w : ℕ → ℕ) (hwb : w ∉ B') :
      |packedSequenceReward h z F ε w - G (packedPeakHeights h ε z w)| ≤ α :=
    hw w (fun hh => hwb (Or.inl hh)) fun i =>
      lt_of_not_ge (fun hh => hwb (Or.inr (mem_iUnion.mpr ⟨i, hh⟩)))
  have hD : Measurable (packedSequenceReward h z F ε) :=
    (measurable_of_countable (fun w : Fin (packedSites h ε).card → ℕ =>
      ((packedFirstHit h ε z w).map F).getD 0)).comp (measurePreserving_geometric_prefix
        _).measurable
  have he := packed_probability_integral_close geometricSequence hD
    (G.continuous.measurable.comp (measurable_packedPeakHeights h ε z))
    hα.le (fun w => norm_hitTestReward F (packedFirstHit h ε z (fun i => w i.val)))
    (fun w => (G.norm_coe_le_norm _).trans (norm_targetSmoothedReward_le h F b)) hB' hpwa
  exact he.trans (by gcongr)

private theorem tendsto_packedSequenceReward {k : ℕ} (h : PackedWedge k) (z : ℝ)
    (hz : z ≠ h.height 0) (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) (hF : HasCompactSupport F) :
    let g := packedReflectionWedge h (h.time 0)
    Tendsto (fun ε => ∫ w, packedSequenceReward h z F ε w ∂geometricSequence) positiveAtZero
      (𝓝 (∫ w, gaussianSequenceReward h z F w ∂gridGaussian g.sites)) := by
  rw [Metric.tendsto_nhds]
  intro a ha
  let C := ‖F‖ + (k + 1 : ℝ) * ‖F‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let p := a / (16 * (C + 1))
  have hp : 0 < p := by dsimp [p]; positivity
  have hα : 0 < a / 4 := by positivity
  obtain ⟨b, hb, hB, hbad⟩ := hitTieSet_control h z hz hp
  have hlimit := gaussian_reward_integral_close h z F hb hB
  have hcomp := eventually_packed_reward_integral_close h z F hF hα hb hp hbad
  have hcon := Metric.tendsto_nhds.mp (tendsto_packedPeakHeights_test h z
    (targetSmoothedReward h F b)) (a / 4) hα
  have hcp : C * p ≤ a / 16 := by
    dsimp [p]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hcomp, hcon] with ε hpre hweak
  rw [Real.dist_eq] at hweak ⊢
  rw [abs_lt]
  have hleft := abs_le.mp hpre
  have hright := abs_le.mp hlimit
  have hw := abs_lt.mp hweak
  constructor <;> linarith only [hleft.1, hleft.2, hright.1, hright.2, hw.1, hw.2, hcp, ha]

theorem tendsto_packedFirstHit {k : ℕ} (h : TASEP.PackedWedge k) (z : ℝ)
    (hz : z ≠ h.height 0) (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) (hF : HasCompactSupport F) :
    let g := packedReflectionWedge h (h.time 0)
    Tendsto (fun ε => ∫ w, ((packedFirstHit h ε z w).map F).getD 0
      ∂geometricSteps (TASEP.packedSites h ε).card) positiveAtZero
      (𝓝 (∫ w, ((rootLeftFirstHit g z w).map F).getD 0 ∂gridGaussian g.sites)) := by
  refine (tendsto_packedSequenceReward h z hz F hF).congr fun ε => ?_
  let hp := measurePreserving_geometric_prefix (packedSites h ε).card
  let R (w : Fin (packedSites h ε).card → ℕ) := ((packedFirstHit h ε z w).map F).getD 0
  change (∫ w, R (fun i => w i.val) ∂geometricSequence) =
    ∫ w, R w ∂geometricSteps (packedSites h ε).card
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (measurable_of_countable R).aestronglyMeasurable]

theorem tendsto_packedHitMeasure_compactTest {k : ℕ} (h : TASEP.PackedWedge k)
    (F : BoundedContinuousFunction HitPoint ℝ) (hF : HasCompactSupport F) :
    Tendsto (fun ε => ∫ p, F p ∂packedHitMeasure h ε) positiveAtZero
      (𝓝 (∫ p, F p ∂continuumHitMeasure h)) := by
  let g := packedReflectionWedge h (h.time 0)
  let _ : IsProbabilityMeasure (gridGaussian g.sites) := by unfold gridGaussian; infer_instance
  let K := Prod.fst '' tsupport F
  have hK : IsCompact K := hF.image continuous_fst
  let B := K.indicator (fun _ : ℝ => ‖F‖)
  have hB : Integrable B (volume : Measure ℝ) :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
  have hdiscrete (ε : Positive) :
      (∫ p, F p ∂packedHitMeasure h ε) = ∫ z, ∫ w,
        ((packedFirstHit h ε z w).map (fun q => F (z, q))).getD 0
          ∂geometricSteps (packedSites h ε).card :=
    integral_hitPointMeasure_eq _ _ (measurable_packedFirstHit_output h ε) F hF
  have hgaussian : (∫ p, F p ∂continuumHitMeasure h) =
      ∫ z, ∫ w, ((rootLeftFirstHit g z w).map (fun q => F (z, q))).getD 0 ∂gridGaussian g.sites :=
    integral_hitPointMeasure_eq _ _ (measurable_rootLeftFirstHit_output g) F hF
  simp_rw [hdiscrete, hgaussian]
  let _ : positiveAtZero.IsCountablyGenerated := by unfold positiveAtZero; infer_instance
  let L (ε : Positive) (z : ℝ) := ∫ w,
    ((packedFirstHit h ε z w).map (fun q => F (z, q))).getD 0 ∂geometricSteps (packedSites h ε).card
  let L₀ (z : ℝ) := ∫ w,
    ((rootLeftFirstHit g z w).map (fun q => F (z, q))).getD 0 ∂gridGaussian g.sites
  change Tendsto (fun ε => ∫ z, L ε z) positiveAtZero (𝓝 (∫ z, L₀ z))
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (F := L) (f := L₀) B ?hm ?hb hB ?hl
  case hm =>
    exact Eventually.of_forall fun ε =>
      (integrable_hitOutput _ (packedFirstHit h ε) F hF
        (measurable_packedFirstHit_output h ε F F.continuous.measurable
          0)).integral_prod_left.aestronglyMeasurable
  case hb =>
    refine Eventually.of_forall fun ε => ae_of_all _ fun z => ?_
    have hh := norm_integral_le_of_norm_le_const
      (ae_of_all (geometricSteps (packedSites h ε).card) fun w =>
        norm_hitOutput_le (packedFirstHit h ε) F z w)
    simpa [B, K, L] using hh
  case hl =>
    have hn : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ h.height 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with z hz
    let A : C(ℝ × ℝ, HitPoint) := ⟨fun q => (z, q), continuous_const.prodMk continuous_id⟩
    let G := F.compContinuous A
    have hG : HasCompactSupport G := by
      apply (hF.image continuous_snd).of_isClosed_subset isClosed_closure
      intro q hq
      have hclosed : IsClosed (A ⁻¹' tsupport F) :=
        isClosed_closure.preimage A.continuous
      have hs : Function.support G ⊆ A ⁻¹' tsupport F := by
        intro x hx
        change F (A x) ≠ 0 at hx
        exact subset_tsupport F hx
      exact ⟨(z, q), closure_minimal hs hclosed hq, rfl⟩
    exact tendsto_packedFirstHit h z hz G hG

end KPZDirectedLandscape.KPZFixedPoint
