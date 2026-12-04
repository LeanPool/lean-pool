/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalBandPairing
public import LeanPool.HalflineCapacityBounds.C112BandRegulator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The literal band kernel is the compression of the physical corrected
backflow to the same positive momentum band. -/

@[expose] public section

noncomputable section

namespace C112

open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

private theorem band_abs_add_le (a b : ℝ) {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    |u + v| ≤ 2 * (|a| + |b|) := by
  have hu' : |u| ≤ |a| + |b| := by
    rw [abs_le]
    constructor
    · linarith [hu.1, neg_abs_le a, abs_nonneg b]
    · linarith [hu.2, le_abs_self b, abs_nonneg a]
  have hv' : |v| ≤ |a| + |b| := by
    rw [abs_le]
    constructor
    · linarith [hv.1, neg_abs_le a, abs_nonneg b]
    · linarith [hv.2, le_abs_self b, abs_nonneg a]
  linarith [abs_add_le u v]

private theorem bandKernel_bound (u v : ℝ) :
    |bandBackflowKernel u v| ≤ |u + v| / Real.pi := by
  by_cases h : u = v
  · subst v
    rw [bandBackflowKernel, ite_eq_left rfl, abs_div, abs_of_pos Real.pi_pos, ← two_mul]
    rw [abs_mul, abs_mul]
    norm_num
  · rw [bandBackflowKernel, ite_eq_right h, abs_div, abs_mul, abs_neg,
      abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr (sub_ne_zero.mpr h)))).mpr
    have hs : |Real.sin (u ^ 2 - v ^ 2)| ≤ |u ^ 2 - v ^ 2| := Real.abs_sin_le_abs
    calc
      |Real.sin (u ^ 2 - v ^ 2)| ≤ |u ^ 2 - v ^ 2| := hs
      _ = |u + v| / Real.pi * (Real.pi * |u - v|) := by
        rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
        field_simp

private theorem bandWeight_integrable (a b : ℝ) (f g : BandL2 a b) :
    Integrable (fun z : ℝ × ℝ => ‖f z.1‖ * ‖g z.2‖) ((BandMeasure a b).prod (BandMeasure a b)) := by
  let : IsFiniteMeasure (BandMeasure a b) := ⟨by simp [BandMeasure, Real.volume_Ioo]⟩
  exact ((Lp.memLp f).integrable (by norm_num)).norm.mul_prod
    ((Lp.memLp g).integrable (by norm_num)).norm

private theorem bandKernel_measurable : Measurable (fun z : ℝ × ℝ =>
    (bandBackflowKernel z.1 z.2 : ℂ)) := by
  apply Complex.continuous_ofReal.measurable.comp
  unfold bandBackflowKernel
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
  · fun_prop
  · fun_prop

private theorem bandKernel_pair_integrable (a b : ℝ) (f g : BandL2 a b) :
    Integrable (fun z : ℝ × ℝ => conj (f z.1) * g z.2 * (bandBackflowKernel z.1 z.2 : ℂ))
      ((BandMeasure a b).prod (BandMeasure a b)) := by
  let C : ℝ := 2 * (|a| + |b|) / Real.pi
  refine ((bandWeight_integrable a b f g).mul_const C).mono' ?_ ?_
  · exact ((Complex.continuous_conj.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable
    f).comp_fst)).mul
      (Lp.aestronglyMeasurable g).comp_snd).mul bandKernel_measurable.aestronglyMeasurable
  · have hband : ∀ᵐ z : ℝ × ℝ ∂(BandMeasure a b).prod (BandMeasure a b),
        z.1 ∈ Ioo a b ∧ z.2 ∈ Ioo a b := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
      exact ⟨hu, hv⟩
    filter_upwards [hband] with z hz
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((bandKernel_bound _ _).trans (div_le_div_of_nonneg_right
        (band_abs_add_le a b hz.1 hz.2) Real.pi_pos.le))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem regulatedBand_tendsto (a b : ℝ) (f g : BandL2 a b) :
    Tendsto (fun ε : ℝ => ∫ z : ℝ × ℝ, conj (f z.1) * g z.2 * regulatedKernel ε z.1 z.2
      ∂(BandMeasure a b).prod (BandMeasure a b))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z : ℝ × ℝ,
        conj (f z.1) * g z.2 * (bandBackflowKernel z.1 z.2 : ℂ)
        ∂(BandMeasure a b).prod (BandMeasure a b))) := by
  let μ := BandMeasure a b
  let C : ℝ := 2 * (|a| + |b|) / Real.pi
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ.prod μ)
    (fun z : ℝ × ℝ => ‖f z.1‖ * ‖g z.2‖ * C)
  · exact Eventually.of_forall fun ε =>
      ((Complex.continuous_conj.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable
        f).comp_fst)).mul
        (Lp.aestronglyMeasurable g).comp_snd).mul
        (show Measurable (fun z : ℝ × ℝ => regulatedKernel ε z.1 z.2) by
          unfold regulatedKernel
          fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hband : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ∈ Ioo a b ∧ z.2 ∈ Ioo a b := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
      exact ⟨hu, hv⟩
    filter_upwards [hband] with z hz
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left
      ((norm_regulatedKernel_le ε z.1 z.2).trans
        (div_le_div_of_nonneg_right (band_abs_add_le a b hz.1 hz.2) Real.pi_pos.le))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact (bandWeight_integrable a b f g).mul_const C
  · have hd : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ≠ z.2 := by
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst
        measurable_snd).compl).mpr
        (Eventually.of_forall fun u => (μ.ae_ne u).mono fun v h => h.symm)
    filter_upwards [hd] with z hz
    exact (regulatedKernel_tendsto hz).const_mul _

private theorem dampedBand_integrand_integrable (ε r a b : ℝ) (hε : 0 < ε)
    (f g : BandL2 a b) :
    Integrable (fun z : ℝ × ℝ => conj (f z.1) * g z.2 *
      (Complex.exp ((r * (z.1 ^ 2 - z.2 ^ 2) : ℝ) * Complex.I) /
        ((ε : ℂ) + (2 * Real.pi * (z.2 - z.1) : ℝ) * Complex.I)))
      ((BandMeasure a b).prod (BandMeasure a b)) := by
  refine ((bandWeight_integrable a b f g).mul_const ε⁻¹).mono' ?_ ?_
  · exact ((Complex.continuous_conj.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable
    f).comp_fst)).mul
      (Lp.aestronglyMeasurable g).comp_snd).mul
      (show Measurable (fun z : ℝ × ℝ =>
        Complex.exp ((r * (z.1 ^ 2 - z.2 ^ 2) : ℝ) * Complex.I) /
          ((ε : ℂ) + (2 * Real.pi * (z.2 - z.1) : ℝ) * Complex.I)) by
        fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_div]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hp (r' : ℝ) : ‖Complex.exp ((r' : ℂ) * Complex.I)‖ = 1 := by
        simp [Complex.norm_exp, Complex.mul_re]
      rw [hp, one_div]
      apply inv_anti₀ hε
      have hh := Complex.abs_re_le_norm ((ε : ℂ) +
        (2 * Real.pi * (z.2 - z.1) : ℝ) * Complex.I)
      simpa [Complex.mul_re, abs_of_pos hε] using hh

private theorem dampedBand_difference (ε a b : ℝ) (hε : 0 < ε) (f g : BandL2 a b) :
    (∫ x in Iio (0 : ℝ), (Real.exp (ε * x) : ℂ) * endpointPair 1 a b f g x) -
      (∫ x in Iio (0 : ℝ), (Real.exp (ε * x) : ℂ) * endpointPair (-1) a b f g x) =
        ∫ z : ℝ × ℝ, conj (f z.1) * g z.2 * regulatedKernel ε z.1 z.2
          ∂(BandMeasure a b).prod (BandMeasure a b) := by
  rw [damped_endpointPair_eq_band_integral 1 a b ε hε,
    damped_endpointPair_eq_band_integral (-1) a b ε hε,
    ← integral_sub (dampedBand_integrand_integrable ε 1 a b hε f g)
      (dampedBand_integrand_integrable ε (-1) a b hε f g)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    unfold regulatedKernel
    dsimp only
    rw [← mul_sub, ← sub_div]
    congr 2
    simp only [one_mul, neg_mul, Complex.ofReal_neg]
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring

/-- Equality of the physical endpoint difference and the manuscript band
kernel in matrix elements, obtained by removing the exponential regulator. -/
theorem physical_band_kernel_pairing (a b : ℝ) (f g : BandL2 a b) :
    inner ℂ (extendRegion _ measurableSet_Ioo f)
      ((leftProjectionAt 1 - leftProjectionAt (-1)) (extendRegion _ measurableSet_Ioo g)) =
      ∫ z : ℝ × ℝ, conj (f z.1) * g z.2 * (bandBackflowKernel z.1 z.2 : ℂ)
        ∂(BandMeasure a b).prod (BandMeasure a b) := by
  simp only [sub_apply, inner_sub_right, leftProjectionAt_band_inner]
  have h := (tendsto_damped_endpointPair 1 a b f g).sub
    (tendsto_damped_endpointPair (-1) a b f g)
  apply tendsto_nhds_unique h
  exact (regulatedBand_tendsto a b f g).congr'
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using
      (dampedBand_difference ε a b hε f g).symm)

theorem physical_band_compression_eq_bandBackflow {a b : ℝ} (ha : 0 ≤ a) :
    let e := (extendRegion (Ioo a b) measurableSet_Ioo).toContinuousLinearMap
    e.adjoint ∘L correctedBackflow ∘L e = bandBackflow a b := by
  intro e
  ext g : 1
  apply ext_inner_left ℂ
  intro f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (extendRegion _ measurableSet_Ioo f)
    (correctedBackflow (extendRegion _ measurableSet_Ioo g)) = _
  have hcut : lineCut (Iio (0 : ℝ)) measurableSet_Iio (extendRegion _ measurableSet_Ioo g) = 0 := by
    apply Lp.ext
    filter_upwards [lineCut_apply_ae _ measurableSet_Iio (extendRegion _ measurableSet_Ioo g),
      extendRegion_apply_ae (Ioo a b) measurableSet_Ioo g,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with u hp hz hzero
    rw [hp, hzero]
    by_cases hu : u < 0
    · have hb : u ∉ Ioo a b := fun h => hu.not_ge (ha.trans h.1.le)
      simp [hu, hz, hb]
    · simp [hu]
  unfold correctedBackflow
  rw [sub_apply, hcut, sub_zero, physical_band_kernel_pairing]
  rw [L2.inner_def, integral_prod _ (bandKernel_pair_integrable a b f g)]
  apply integral_congr_ae
  filter_upwards [bandBackflow_ae ha g] with u hu
  simp only [RCLike.inner_apply']
  rw [hu, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by ring

end C112

end

end
