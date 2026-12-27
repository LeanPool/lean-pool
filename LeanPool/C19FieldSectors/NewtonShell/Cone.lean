/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Conical sections and their volumes -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open Set Metric MeasureTheory
open scoped Pointwise ENNReal

/-- The three-dimensional Euclidean space containing the shell and detectors. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- The two-dimensional plane of each transverse circular section. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def split : Space ≃ᵐ ℝ × Plane :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private theorem split_preserves : MeasurePreserving split := by
  exact (PiLp.volume_preserving_ofLp _).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp _)))

private theorem split_fst (x : Space) : (split x).1 = x 0 := rfl

private theorem split_snd (x : Space) (j : Fin 2) :
    (split x).2 j = x j.succ := rfl

private theorem split_norm (x : Space) :
    ‖x‖ ^ 2 = (split x).1 ^ 2 + ‖(split x).2‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
    split_fst, split_snd, Fin.sum_univ_succ]

/-- Squared transverse radius allowed by a cone at height x. -/
def coneRadiusSq (c x : ℝ) : ℝ := (1 / c ^ 2 - 1) * x ^ 2

/-- In this coordinate chart the cap-cone section is the lesser of two disks. -/
def diskAreaFactor (c x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) c then coneRadiusSq c x
  else if x ∈ Ioc c 1 then 1 - x ^ 2 else 0

private def joinedCone (c : ℝ) : Set (ℝ × Plane) :=
  {p | 0 ≤ p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ ‖p.2‖ ^ 2 ≤ coneRadiusSq c p.1}

private theorem joinedCone_measurable (c : ℝ) : MeasurableSet (joinedCone c) := by
  change MeasurableSet ({p : ℝ × Plane | 0 ≤ p.1} ∩
    ({p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1} ∩ {p | ‖p.2‖ ^ 2 ≤ coneRadiusSq c p.1}))
  apply (measurableSet_le measurable_const measurable_fst).inter
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) (by unfold coneRadiusSq; fun_prop))

private theorem cut_le_ball {c x : ℝ} (hc : 0 < c) (h : x ∈ Icc 0 c) :
    coneRadiusSq c x ≤ 1 - x ^ 2 := by
  unfold coneRadiusSq
  have hb := (sq_le_sq' (by linarith [h.1]) h.2 : x ^ 2 ≤ c ^ 2)
  have he : x ^ 2 / c ^ 2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hc)).2 (by simpa using hb)
  rw [sub_mul, one_div_mul_eq_div, one_mul]
  linarith

private theorem ball_le_cut {c x : ℝ} (hc : 0 < c) (h : x ∈ Ioc c 1) :
    1 - x ^ 2 ≤ coneRadiusSq c x := by
  unfold coneRadiusSq
  have hb := (sq_le_sq' (by linarith [h.1]) h.1.le : c ^ 2 ≤ x ^ 2)
  have he := (le_div_iff₀ (sq_pos_of_pos hc)).2
    (by simpa only [one_mul] using hb : 1 * c ^ 2 ≤ x ^ 2)
  rw [sub_mul, one_div_mul_eq_div, one_mul]
  linarith

private theorem coneRadiusSq_nonneg {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (x : ℝ) :
    0 ≤ coneRadiusSq c x := by
  apply mul_nonneg _ (sq_nonneg _)
  apply sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos hc)).2 _)
  simpa using (sq_le_sq' (by linarith : -1 ≤ c) hc')

private theorem diskAreaFactor_nonneg {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (x : ℝ) :
    0 ≤ diskAreaFactor c x := by
  unfold diskAreaFactor
  split_ifs with h h'
  · exact coneRadiusSq_nonneg hc hc' x
  · exact sub_nonneg.mpr (by simpa using sq_le_sq' (by linarith [h'.1] : -1 ≤ x) h'.2)
  · rfl

private theorem section_eq_small_disk {c x : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (h : x ∈ Icc 0 c) :
    Prod.mk x ⁻¹' joinedCone c = closedBall (0 : Plane) (Real.sqrt (coneRadiusSq c x)) := by
  have hrad := coneRadiusSq_nonneg hc hc' x
  ext z
  simp only [mem_preimage, joinedCone, mem_ofPred_eq, mem_closedBall, dist_zero_right]
  rw [Real.le_sqrt (norm_nonneg _) hrad]
  exact ⟨fun hz => hz.2.2, fun hz => ⟨h.1, by linarith [cut_le_ball hc h], hz⟩⟩

private theorem section_eq_large_disk {c x : ℝ} (hc : 0 < c) (h : x ∈ Ioc c 1) :
    Prod.mk x ⁻¹' joinedCone c = closedBall (0 : Plane) (Real.sqrt (1 - x ^ 2)) := by
  have hx : 0 ≤ x := hc.le.trans h.1.le
  have hrad : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr (by simpa using sq_le_sq' (by linarith : -1 ≤ x) h.2)
  ext z
  simp only [mem_preimage, joinedCone, mem_ofPred_eq, mem_closedBall, dist_zero_right]
  rw [Real.le_sqrt (norm_nonneg _) hrad]
  exact ⟨fun hz => by linarith [hz.2.1], fun hz =>
    ⟨hx, by linarith, hz.trans (ball_le_cut hc h)⟩⟩

private theorem section_eq_empty {c x : ℝ}
    (ha : x ∉ Icc 0 c) (hb : x ∉ Ioc c 1) :
    Prod.mk x ⁻¹' joinedCone c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hx : 0 ≤ x := hz.1
  have hx' : x ≤ 1 := by nlinarith only [hz.2.1, sq_nonneg ‖z‖, mul_nonneg hx hx]
  by_cases h : x ≤ c
  · exact ha ⟨hx, h⟩
  · exact hb ⟨lt_of_not_ge h, hx'⟩

private theorem section_volume {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (x : ℝ) :
    (volume : Measure Plane) (Prod.mk x ⁻¹' joinedCone c) =
      ENNReal.ofReal (Real.pi * diskAreaFactor c x) := by
  unfold diskAreaFactor
  split_ifs with ha hb
  · rw [section_eq_small_disk hc hc' ha, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) _, Real.sq_sqrt (coneRadiusSq_nonneg hc hc' x)]
    rw [← ENNReal.ofReal_mul (coneRadiusSq_nonneg hc hc' x), mul_comm]
  · have h : 0 ≤ 1 - x ^ 2 :=
      sub_nonneg.mpr (by simpa using sq_le_sq' (by linarith [hb.1] : -1 ≤ x) hb.2)
    rw [section_eq_large_disk hc hb, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) _, Real.sq_sqrt h]
    rw [← ENNReal.ofReal_mul (by assumption), mul_comm]
  · simp [section_eq_empty ha hb]

private theorem area_integral {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    (∫ x, diskAreaFactor c x) = 2 * (1 - c) / 3 := by
  let f : ℝ → ℝ := fun x => coneRadiusSq c x
  let g : ℝ → ℝ := fun x => 1 - x ^ 2
  have hf : Continuous f := by dsimp [f, coneRadiusSq]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have splitArea : diskAreaFactor c = (Icc 0 c).indicator f + (Ioc c 1).indicator g := by
    funext x
    have disjoint : ¬ (x ∈ Icc 0 c ∧ x ∈ Ioc c 1) :=
      fun h => (not_lt_of_ge h.1.2) h.2.1
    by_cases h : x ∈ Icc 0 c
    · have h' : x ∉ Ioc c 1 := fun hx => disjoint ⟨h, hx⟩
      simp [diskAreaFactor, h, h', f]
    · simp [diskAreaFactor, h, g, Set.indicator]
  rw [splitArea]
  change (∫ x, (Icc 0 c).indicator f x + (Ioc c 1).indicator g x) = _
  rw [integral_add, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm,
    ← intervalIntegral.integral_of_le hc.le, ← intervalIntegral.integral_of_le hc']
  · dsimp [f, g, coneRadiusSq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegrable_const) ((continuous_pow 2).intervalIntegrable c 1),
      intervalIntegral.integral_const, integral_pow, integral_pow]
    field_simp [hc.ne']
    ring
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  · rw [integrable_indicator_iff measurableSet_Ioc]
    exact (hg.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc (a := c) (b := 1))).mono_set Ioc_subset_Icc_self

theorem closed_cone_volume {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    (volume : Measure Space) {x | ‖x‖ ≤ 1 ∧ c * ‖x‖ ≤ x 0} =
      ENNReal.ofReal (2 * Real.pi * (1 - c) / 3) := by
  have eq : {x : Space | ‖x‖ ≤ 1 ∧ c * ‖x‖ ≤ x 0} = split ⁻¹' joinedCone c := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, joinedCone, split_fst]
    have hn : ‖x‖ ^ 2 = (x 0) ^ 2 + ‖(split x).2‖ ^ 2 := by
      simpa only [split_fst] using split_norm x
    have hscaled := congrArg (fun z : ℝ => c ^ 2 * z) hn
    have hp := sq_pos_of_pos hc
    have hr := norm_nonneg x
    have hc_mul : 0 ≤ c * ‖x‖ := mul_nonneg hc.le hr
    have hcut : c ^ 2 * coneRadiusSq c (x 0) = (1 - c ^ 2) * (x 0) ^ 2 := by
      unfold coneRadiusSq
      field_simp
    constructor
    · rintro ⟨hb, hx⟩
      have h0 := hc_mul.trans hx
      refine ⟨h0, ?_, ?_⟩
      · rw [← hn]
        simpa only [one_pow] using sq_le_sq' (by linarith : -1 ≤ ‖x‖) hb
      · apply le_of_mul_le_mul_left _ hp
        rw [hcut]
        have hs : (c * ‖x‖) ^ 2 ≤ (x 0) ^ 2 :=
          sq_le_sq' (by linarith) hx
        nlinarith only [hs, hscaled]
    · rintro ⟨h0, hb, hx⟩
      refine ⟨?_, ?_⟩
      · have h := abs_le_of_sq_le_sq (by rw [hn, one_pow]; exact hb : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2)
          (by norm_num)
        simpa [abs_of_nonneg hr] using h
      · have hs := mul_le_mul_of_nonneg_left hx hp.le
        rw [hcut] at hs
        have hsq : (c * ‖x‖) ^ 2 ≤ (x 0) ^ 2 := by
          nlinarith only [hs, hscaled]
        simpa [abs_of_nonneg hc_mul] using abs_le_of_sq_le_sq hsq h0
  rw [eq, split_preserves.measure_preimage (joinedCone_measurable c).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply (joinedCone_measurable c)]
  simp_rw [section_volume hc hc']
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, area_integral hc hc']
    congr 1
    ring
  · have hf : Continuous (fun x => coneRadiusSq c x) := by unfold coneRadiusSq; fun_prop
    have hg : Continuous (fun x : ℝ => 1 - x ^ 2) := by fun_prop
    have hfi : Integrable ((Icc 0 c).indicator (coneRadiusSq c)) volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact hf.continuousOn.integrableOn_compact isCompact_Icc
    have hgi : Integrable ((Ioc c 1).indicator (fun x : ℝ => 1 - x ^ 2)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (hg.continuousOn.integrableOn_compact (μ := volume)
        (isCompact_Icc (a := c) (b := 1))).mono_set Ioc_subset_Icc_self
    apply Integrable.const_mul _ Real.pi
    apply (hfi.add hgi).congr
    filter_upwards with x
    by_cases h : x ∈ Icc 0 c
    · have h' : x ∉ Ioc c 1 := fun hx => (not_lt_of_ge h.2) hx.1
      simp [diskAreaFactor, h, h']
    · simp [diskAreaFactor, h, Set.indicator]
  · exact ae_of_all _ fun x => mul_nonneg Real.pi_pos.le (diskAreaFactor_nonneg hc hc' x)

theorem open_cone_volume {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    (volume : Measure Space) {x | ‖x‖ < 1 ∧ c * ‖x‖ ≤ x 0} =
      ENNReal.ofReal (2 * Real.pi * (1 - c) / 3) := by
  have eq (x : Space) : ‖x‖ = 1 ↔ x ∈ sphere (0 : Space) 1 := by
    simp
  have hn : (volume : Measure Space) (sphere (0 : Space) 1) = 0 :=
    Measure.addHaar_sphere _ _ _
  rw [← closed_cone_volume hc hc']
  apply measure_congr
  have hae : ∀ᵐ x ∂(volume : Measure Space), x ∉ sphere (0 : Space) 1 :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hn)
  filter_upwards [hae] with x hx
  have h : ‖x‖ ≠ 1 := fun he => hx ((eq x).mp he)
  change (‖x‖ < 1 ∧ c * ‖x‖ ≤ x 0) ↔ (‖x‖ ≤ 1 ∧ c * ‖x‖ ≤ x 0)
  exact and_congr_left' ⟨le_of_lt, fun z => lt_of_le_of_ne z h⟩


end

end LeanEinstein.Stage2.NewtonShell
