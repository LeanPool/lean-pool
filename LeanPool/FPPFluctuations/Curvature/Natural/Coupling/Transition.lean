/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Natural.Coupling.RandomizedRank
public import LeanPool.FPPFluctuations.Lattice.IntCondition.Product

/-! A conditional quantile update for one coordinate of an antitone density (pl:2203–2205). -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open FPPLattice AhlbergHoffman.Strict.BK AhlbergHoffman.R413.WeightedBK

variable {α : Type*} [MeasurableSpace α]

/-- Pull a density back along a measurable map before taking its pushforward. -/
theorem coupling_map_withDensity {β : Type*} [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs,
    lintegral_map (hg.indicator hs) hf]
  rfl

variable (F : Measure ℝ≥0)

/-- Use the base law at histories whose conditional mass is zero or infinite. -/
def couplingNextLaw (g : α × ℝ≥0 → ℝ≥0∞) (x : α) : Measure ℝ≥0 :=
  if intPrefixDensity F g x = 0 ∨ intPrefixDensity F g x = ∞ then F
  else intDensityLaw F (fun v => g (x, v))

/-- Keep the output history and append the conditional sample coupled to the next input. -/
def couplingStep (g : α × ℝ≥0 → ℝ≥0∞) (p : α × (ℝ≥0 × unitInterval)) : α × ℝ≥0 :=
  (p.1, quantile (couplingNextLaw F g p.1) (couplingRank F p.2))

variable [IsProbabilityMeasure F] {g : α × ℝ≥0 → ℝ≥0∞}

omit [MeasurableSpace α] in
private theorem nextLaw_probability (x : α) : IsProbabilityMeasure (couplingNextLaw F g x) := by
  unfold couplingNextLaw
  split_ifs with h
  · infer_instance
  · refine ⟨?_⟩
    rw [intDensityLaw, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel (fun hz => h (Or.inl hz)) (fun ht => h (Or.inr ht))

private theorem nextLaw_Iic_measurable (hg : Measurable g) (t : ℝ≥0) :
    Measurable fun x => couplingNextLaw F g x (Iic t) := by
  simp only [couplingNextLaw, apply_ite (fun μ : Measure ℝ≥0 => μ (Iic t)), intDensityLaw,
    smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iic]
  have hm : Measurable (intPrefixDensity F g) := int_measurable_prefix_density hg
  exact Measurable.ite ((measurableSet_eq_fun hm measurable_const).union
    (measurableSet_eq_fun hm measurable_const)) measurable_const
    (hm.inv.mul (hg.lintegral_prod_right' (ν := F.restrict (Iic t))))

theorem measurable_couplingStep (hg : Measurable g) : Measurable (couplingStep F g) := by
  refine measurable_fst.prodMk ?_
  let r (p : α × (ℝ≥0 × unitInterval)) := couplingRank F p.2
  have hr : Measurable r := (measurable_couplingRank F).comp measurable_snd
  apply measurable_of_Iic
  intro t
  have heq : (fun p : α × (ℝ≥0 × unitInterval) => quantile (couplingNextLaw F g p.1) (r p)) ⁻¹' Iic
    t =
      {p | (r p : ℝ) ≤ (couplingNextLaw F g p.1 (Iic t)).toReal} ∩ r ⁻¹' Iio 1 ∪ r ⁻¹' Ici 1 := by
    ext p
    have := nextLaw_probability (g := g) F p.1
    have hG : G (couplingNextLaw F g p.1) t = (couplingNextLaw F g p.1 (Iic t)).toReal := by
      rw [← ofReal_G, ENNReal.toReal_ofReal (G_nonneg _ _)]
    by_cases h : r p < 1
    · simp [h, not_le_of_gt h, quantile_le_iff, hG]
    · simp [quantile, h, le_of_not_gt h]
  rw [heq]
  exact ((measurableSet_le (measurable_coe_nnreal_real.comp hr)
    ((nextLaw_Iic_measurable F hg t).ennreal_toReal.comp measurable_fst)).inter
    (hr measurableSet_Iio)).union (hr measurableSet_Ici)

private theorem nextLaw_Iic_ge [Preorder α] (hg : Measurable g) (ha : Antitone g)
    (x : α) (t : ℝ≥0) : F (Iic t) ≤ couplingNextLaw F g x (Iic t) := by
  unfold couplingNextLaw
  split_ifs with h
  · exact le_rfl
  let s := Iic t
  let f (v : ℝ≥0) := g (x, v)
  have hf : Measurable f := hg.comp (measurable_const.prodMk measurable_id)
  have hs : MeasurableSet s := measurableSet_Iic
  have hcross : F s * (∫⁻ y in sᶜ, f y ∂F) ≤
      F sᶜ * (∫⁻ y in s, f y ∂F) := by
    calc
      _ = ∫⁻ z in s, ∫⁻ y in sᶜ, f y ∂F ∂F := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ z in s, ∫⁻ _ in sᶜ, f z ∂F ∂F := by
        apply setLIntegral_mono' hs
        intro z hz
        apply setLIntegral_mono' hs.compl
        intro y hy
        exact ha (show (x, z) ≤ (x, y) from ⟨le_rfl, hz.trans (le_of_not_ge hy)⟩)
      _ = _ := by
        simp_rw [lintegral_const, Measure.restrict_apply_univ, mul_comm _ (F sᶜ),
          lintegral_const_mul _ hf]
  have hmass : F s * (∫⁻ y, f y ∂F) ≤ ∫⁻ y in s, f y ∂F := by
    rw [← lintegral_add_compl f hs, mul_add]
    calc
      _ ≤ F s * (∫⁻ y in s, f y ∂F) + F sᶜ * (∫⁻ y in s, f y ∂F) :=
        add_le_add_right hcross _
      _ = _ := by rw [← add_mul, prob_add_prob_compl hs, one_mul]
  change F s ≤ intDensityLaw F f s
  rw [intDensityLaw, smul_apply, smul_eq_mul, withDensity_apply _ hs]
  calc
    F s = (∫⁻ y, f y ∂F)⁻¹ * (F s * ∫⁻ y, f y ∂F) := by
      rw [mul_comm (F s), ← mul_assoc]
      change F s = ((intPrefixDensity F g x)⁻¹ * intPrefixDensity F g x) * F s
      rw [ENNReal.inv_mul_cancel (fun hz => h (Or.inl hz)) (fun ht => h (Or.inr ht)), one_mul]
    _ ≤ _ := by gcongr

theorem couplingStep_snd_le [Preorder α] (hg : Measurable g) (ha : Antitone g)
    (p : α × (ℝ≥0 × unitInterval)) : (couplingStep F g p).2 ≤ p.2.1 := by
  change quantile (couplingNextLaw F g p.1) (couplingRank F p.2) ≤ p.2.1
  by_cases h : couplingRank F p.2 < 1
  · have := nextLaw_probability (g := g) F p.1
    apply (quantile_le_iff h).2
    rw [← ENNReal.ofReal_le_ofReal_iff (G_nonneg _ _), ofReal_G, ENNReal.ofReal_coe_nnreal]
    exact ((ENNReal.toNNReal_le_toNNReal ENNReal.coe_ne_top (measure_ne_top F _)).1
      (couplingRank_le_cdf F p.2)).trans (nextLaw_Iic_ge F hg ha p.1 p.2.1)
  · rw [quantile, ite_eq_right h]
    exact zero_le

omit [MeasurableSpace α] [IsProbabilityMeasure F] in
private theorem nextLaw_mul_apply (x : α) (hfin : intPrefixDensity F g x ≠ ∞)
    {s : Set ℝ≥0} (hs : MeasurableSet s) :
    intPrefixDensity F g x * couplingNextLaw F g x s = ∫⁻ v in s, g (x, v) ∂F := by
  by_cases hz : intPrefixDensity F g x = 0
  · have hzero : (∫⁻ v in s, g (x, v) ∂F) = 0 :=
      le_antisymm ((setLIntegral_le_lintegral s _).trans_eq hz) bot_le
    rw [hz, zero_mul, hzero]
  · rw [couplingNextLaw, ite_eq_right (not_or.mpr ⟨hz, hfin⟩), intDensityLaw, smul_apply,
      smul_eq_mul]
    change intPrefixDensity F g x *
      ((intPrefixDensity F g x)⁻¹ * (F.withDensity fun v => g (x, v)) s) = _
    rw [← mul_assoc, ENNReal.mul_inv_cancel hz hfin, one_mul, withDensity_apply _ hs]

/-- The transition multiplies the prefix law by its conditional density in the new coordinate. -/
theorem map_couplingStep (μ : Measure α) (hg : Measurable g)
    (hfin : (∫⁻ p, g p ∂μ.prod F) ≠ ∞) :
    (((μ.withDensity (intPrefixDensity F g)).prod (F.prod (volume : Measure unitInterval))).map
      (couplingStep F g)) = (μ.prod F).withDensity g := by
  ext s hs
  have hm := measurable_couplingStep F hg
  have hsec : Measurable fun x =>
      (F.prod (volume : Measure unitInterval)) (Prod.mk x ⁻¹' (couplingStep F g ⁻¹' s)) :=
    measurable_measure_prodMk_left (hm hs)
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs),
    lintegral_withDensity_eq_lintegral_mul _ (int_measurable_prefix_density hg) hsec,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hg.indicator hs).aemeasurable]
  apply lintegral_congr_ae
  rw [int_prefix_density_mass μ hg] at hfin
  filter_upwards [ae_lt_top (int_measurable_prefix_density hg) hfin] with x hx
  have hslice := measurable_prodMk_left (x := x) hs
  have := nextLaw_probability (g := g) F x
  have hmap : (F.prod (volume : Measure unitInterval)).map
      (quantile (couplingNextLaw F g x) ∘ couplingRank F) = couplingNextLaw F g x := by
    rw [← Measure.map_map measurable_quantile (measurable_couplingRank F), map_couplingRank,
      map_quantile_uniformLaw]
  change intPrefixDensity F g x * (F.prod (volume : Measure unitInterval))
    ((quantile (couplingNextLaw F g x) ∘ couplingRank F) ⁻¹' (Prod.mk x ⁻¹' s)) = _
  rw [← Measure.map_apply (measurable_quantile.comp (measurable_couplingRank F)) hslice,
    hmap, nextLaw_mul_apply F x hx.ne hslice, ← lintegral_indicator hslice]
  rfl

end FPPCurvature
