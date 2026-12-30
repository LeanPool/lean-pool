/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BK.Quantile
import Mathlib.MeasureTheory.Measure.Interval

/-! Randomized distribution ranks for weight laws with atoms (pl:3898). -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open AhlbergHoffman.Strict.BK AhlbergHoffman.R413.WeightedBK

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
private theorem rank_mass_add (x : ℝ≥0) :
    F (Iio x) + F {x} = F (Iic x) := by
  rw [← Iio_union_right, measure_union _ (measurableSet_singleton x)]
  simp

private theorem rank_mass_add_nnreal (x : ℝ≥0) :
    (F (Iio x)).toNNReal + (F {x}).toNNReal = (F (Iic x)).toNNReal := by
  rw [← ENNReal.toNNReal_add (measure_ne_top F _) (measure_ne_top F _), rank_mass_add]

/-- Spread the mass at the input weight uniformly across its distribution-function jump. -/
def couplingRank (q : ℝ≥0 × unitInterval) : ℝ≥0 :=
  (F (Iio q.1)).toNNReal + uniformValue q.2 * (F {q.1}).toNNReal

theorem measurable_couplingRank : Measurable (couplingRank F) := by
  have hlo : Measurable fun x : ℝ≥0 => (F (Iio x)).toNNReal :=
    (show Monotone fun x : ℝ≥0 => F (Iio x) from
      fun _ _ h => measure_mono (Iio_subset_Iio h)).measurable.ennreal_toNNReal
  have hhi : Measurable fun x : ℝ≥0 => (F (Iic x)).toNNReal :=
    (show Monotone fun x : ℝ≥0 => F (Iic x) from
      fun _ _ h => measure_mono (Iic_subset_Iic.mpr h)).measurable.ennreal_toNNReal
  have hatom : Measurable fun x : ℝ≥0 => (F {x}).toNNReal := by
    convert hhi.sub hlo using 1
    funext x
    change (F {x}).toNNReal = (F (Iic x)).toNNReal - (F (Iio x)).toNNReal
    rw [← rank_mass_add_nnreal F, add_tsub_cancel_left]
  exact (hlo.comp measurable_fst).add
    ((measurable_uniformValue.comp measurable_snd).mul (hatom.comp measurable_fst))

theorem couplingRank_le_cdf (q : ℝ≥0 × unitInterval) :
    couplingRank F q ≤ (F (Iic q.1)).toNNReal := by
  rw [← rank_mass_add_nnreal F]
  exact add_le_add_right (mul_le_of_le_one_left (by positivity)
    (show uniformValue q.2 ≤ 1 from q.2.property.2)) _

private theorem quantile_le_iff_rank_mass {t x : ℝ≥0} (ht : t < 1) :
    quantile F t ≤ x ↔ t ≤ (F (Iic x)).toNNReal := by
  rw [quantile_le_iff ht, ← ofReal_G]
  change (t : ℝ) ≤ G F x ↔ t ≤ (G F x).toNNReal
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (G_nonneg F x)]

private theorem rank_mass_below_quantile {t : ℝ≥0} (ht : t < 1) :
    F (Iio (quantile F t)) ≤ (t : ℝ≥0∞) := by
  let x := quantile F t
  obtain ⟨d, hdc, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let s := d ∩ Iio x
  have heq : Iio x = ⋃ y ∈ s, Iic y := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hyd, hzy, hyx⟩ := hd.exists_between (show z < x from hz)
      exact mem_iUnion₂.mpr ⟨y, ⟨hyd, hyx⟩, hzy.le⟩
    · intro hz
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
      exact (show z ≤ y from hzy).trans_lt hy.2
  have hdir : DirectedOn (fun a b : ℝ≥0 => Iic a ⊆ Iic b) s :=
    fun a ha b hb => (le_total a b).elim
      (fun h => ⟨b, hb, Iic_subset_Iic.mpr h, Subset.rfl⟩)
      (fun h => ⟨a, ha, Subset.rfl, Iic_subset_Iic.mpr h⟩)
  rw [heq, measure_biUnion_eq_iSup (hdc.mono inter_subset_left) hdir]
  refine iSup₂_le fun y hy => ?_
  have hlt : (F (Iic y)).toNNReal < t :=
    lt_of_not_ge (fun h => (not_le_of_gt hy.2) ((quantile_le_iff_rank_mass F ht).2 h))
  exact (ENNReal.toNNReal_le_toNNReal (measure_ne_top F _) ENNReal.coe_ne_top).1 hlt.le

private theorem couplingRank_section (x t : ℝ≥0)
    (hl : (F (Iio x)).toNNReal ≤ t) (hr : t ≤ (F (Iic x)).toNNReal) :
    F {x} * volume {u : unitInterval | couplingRank F (x, u) < t} =
      (t : ℝ≥0∞) - F (Iio x) := by
  let a := (F (Iio x)).toNNReal
  let b := (F {x}).toNNReal
  have hcoe : ∀ s : Set ℝ≥0, ((F s).toNNReal : ℝ≥0∞) = F s :=
    fun s => ENNReal.coe_toNNReal (measure_ne_top F s)
  have he : a + b = (F (Iic x)).toNNReal := rank_mass_add_nnreal F x
  have hr' : t ≤ a + b := hr.trans_eq he.symm
  have hb : (b : ℝ≥0∞) = F {x} := hcoe _
  have ha : (a : ℝ≥0∞) = F (Iio x) := hcoe _
  have hl' : a ≤ t := hl
  by_cases hb0 : b = 0
  · have ht : t = a := le_antisymm (by simpa only [hb0, add_zero] using hr') hl'
    rw [← hb, hb0, ENNReal.coe_zero, zero_mul, ht, ← ha, tsub_self]
  · have hbpos : 0 < (b : ℝ) := by exact_mod_cast pos_of_ne_zero hb0
    let r : ℝ := ((t : ℝ) - a) / b
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl')) hbpos.le
    have hr1 : r ≤ 1 := by
      apply (div_le_iff₀ hbpos).2
      have hh : (t : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hr'
      linarith
    have hset : {u : unitInterval | couplingRank F (x, u) < t} =
        Iio (⟨r, hr0, hr1⟩ : unitInterval) := by
      ext u
      change a + uniformValue u * b < t ↔ (u : ℝ) < r
      change (a : ℝ) + (u : ℝ) * (b : ℝ) < (t : ℝ) ↔ _
      rw [lt_div_iff₀ hbpos]
      constructor <;> intro h <;> linarith
    rw [hset, unitInterval.volume_Iio, ← hb, ← ha, ← ENNReal.coe_sub]
    change (↑b : ℝ≥0∞) * ENNReal.ofReal r = ↑(t - a)
    rw [← ENNReal.ofReal_coe_nnreal (p := b), ← ENNReal.ofReal_mul hbpos.le,
      ← ENNReal.ofReal_coe_nnreal (p := t - a), NNReal.coe_sub hl']
    congr 1
    dsimp [r]
    field_simp

private theorem map_couplingRank_Iio (t : ℝ≥0) (ht : t < 1) :
    (F.prod (volume : Measure unitInterval)).map (couplingRank F) (Iio t) = (t : ℝ≥0∞) := by
  let x := quantile F t
  let s := {q : ℝ≥0 × unitInterval | couplingRank F q < t}
  let w (y : ℝ≥0) := volume (Prod.mk y ⁻¹' s)
  have hs : MeasurableSet s := measurable_couplingRank F measurableSet_Iio
  have hlo := rank_mass_below_quantile F ht
  have hhi : t ≤ (F (Iic x)).toNNReal := (quantile_le_iff_rank_mass F ht).1 le_rfl
  have hlow (y : ℝ≥0) (hy : y < x) : w y = 1 := by
    have hy' : (F (Iic y)).toNNReal < t :=
      lt_of_not_ge (fun h => (not_le_of_gt hy) ((quantile_le_iff_rank_mass F ht).2 h))
    have hset : Prod.mk y ⁻¹' s = univ := eq_univ_of_forall (fun u =>
      (couplingRank_le_cdf F (y, u)).trans_lt hy')
    rw [show w y = volume (Prod.mk y ⁻¹' s) from rfl, hset, measure_univ]
  have hhigh (y : ℝ≥0) (hy : x < y) : w y = 0 := by
    have hy' : t ≤ (F (Iio y)).toNNReal := hhi.trans
      ((ENNReal.toNNReal_le_toNNReal (measure_ne_top F _) (measure_ne_top F _)).2
        (measure_mono (Iic_subset_Iio.2 hy)))
    have hset : Prod.mk y ⁻¹' s = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun u hu => ?_
      exact (not_lt_of_ge (hy'.trans le_self_add)) hu
    rw [show w y = volume (Prod.mk y ⁻¹' s) from rfl, hset, measure_empty]
  have hw : w = (Iio x).indicator (fun _ => 1) + ({x} : Set ℝ≥0).indicator (fun _ => w x) := by
    funext y
    rcases lt_trichotomy y x with h | rfl | h
    · simp [hlow y h, h, h.ne]
    · simp
    · simp [hhigh y h, h.not_gt, h.ne']
  have hleft : (F (Iio x)).toNNReal ≤ t := by
    rwa [← ENNReal.toNNReal_le_toNNReal (measure_ne_top F _) ENNReal.coe_ne_top] at hlo
  rw [Measure.map_apply (measurable_couplingRank F) measurableSet_Iio]
  change (F.prod (volume : Measure unitInterval)) s = _
  rw [Measure.prod_apply hs]
  change (∫⁻ y, w y ∂F) = _
  rw [hw]
  simp only [Pi.add_apply]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator measurableSet_Iio, lintegral_const, Measure.restrict_apply_univ, one_mul,
      lintegral_indicator (measurableSet_singleton x),
    lintegral_const, Measure.restrict_apply_univ, mul_comm (w x)]
  change F (Iio x) + F {x} * volume {u : unitInterval | couplingRank F (x, u) < t} = _
  rw [couplingRank_section F x t hleft hhi, add_tsub_cancel_of_le hlo]

/-- The randomized rank of a weight and an independent uniform is itself uniform. -/
theorem map_couplingRank :
    (F.prod (volume : Measure unitInterval)).map (couplingRank F) = uniformLaw := by
  let μ := (F.prod (volume : Measure unitInterval)).map (couplingRank F)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_couplingRank F).aemeasurable).2 inferInstance
  have hu (t : ℝ≥0) (ht : t < 1) : uniformLaw (Iio t) = (t : ℝ≥0∞) := by
    rw [uniformLaw, Measure.map_apply measurable_uniformValue measurableSet_Iio]
    change volume (Iio (⟨t, t.val_nonneg, ht.le⟩ : unitInterval)) = _
    rw [unitInterval.volume_Iio, ENNReal.ofReal_coe_nnreal]
  apply Measure.ext_of_Ici
  intro t
  rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio,
    prob_compl_eq_one_sub measurableSet_Iio]
  congr 1
  by_cases ht : t < 1
  · exact (map_couplingRank_Iio F t ht).trans (hu t ht).symm
  · have key (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
        (hν : ∀ v : ℝ≥0, v < 1 → ν (Iio v) = (v : ℝ≥0∞)) : ν (Iio t) = 1 := by
      apply le_antisymm prob_le_one
      by_contra! h
      have hn : (ν (Iio t)).toNNReal < 1 := by
        exact (ENNReal.toNNReal_lt_toNNReal (measure_ne_top ν _) ENNReal.one_ne_top).2 h
      obtain ⟨v, hnv, hv⟩ := exists_between hn
      have hm : (v : ℝ≥0∞) ≤ ν (Iio t) :=
        (hν v hv).symm.trans_le (measure_mono (Iio_subset_Iio (hv.le.trans (le_of_not_gt ht))))
      exact (not_le_of_gt hnv)
        ((ENNReal.toNNReal_le_toNNReal ENNReal.coe_ne_top (measure_ne_top ν _)).2 hm)
    exact (key μ (map_couplingRank_Iio F)).trans (key uniformLaw hu).symm

end FPPCurvature
