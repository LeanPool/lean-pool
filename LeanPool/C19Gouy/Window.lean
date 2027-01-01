/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Fixed
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Error control for every tick of the same free evolution -/

@[expose] public section

namespace Gouy

open C19Airy Complex Ehrenfest MeasureTheory Set

noncomputable section

/-- The exact scaled chart signal on a fixed orbit. -/
def fixedSignal (two : Bool) (level n : ℕ) (k : Fin 3 → ℝ) : ℂ :=
  (scaledCell (packetScale two level)).indicator
    (fun v => relativeRoot (beamStep 1 level) (liftScaled (packetScale two level) v) ^ n *
      (gaussianEnvelope v : ℂ)) k

/-- Normalized Gaussian predictions for one or two resolved axes. -/
def windowComparator (two : Bool) (t : ℝ) : ℂ :=
  if two then gaussianRatio t ^ 2 else gaussianRatio t

/-- The full-space, unnormalized comparator integrand. -/
def windowGaussian (two : Bool) (t : ℝ) (k : Fin 3 → ℝ) : ℂ :=
  phase (-t * resolvedSquare two k) * (gaussianEnvelope k : ℂ)

private theorem fixed_chart_envelope (two : Bool) (level : ℕ) (k : Fin 3 → ℝ)
    (hk : k ∈ scaledCell (packetScale two level)) :
    gaussianWeight (packetWidth two level) (toTorus (liftScaled (packetScale two level) k)) =
      gaussianEnvelope k := by
  let u := liftScaled (packetScale two level) k
  have hu (i : Fin 3) : |u i| ≤ 1 / 2 := by
    have hi := hk i (mem_univ i)
    exact abs_le.mpr ⟨hi.1.le, hi.2⟩
  rw [gaussianWeight_on_chart _ _ hu, gaussianEnvelope]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change (packetWidth two level i * radians (liftScaled (packetScale two level) k) i) ^ 2 = _
  rw [packet_radian_rescale]
  field_simp [(packetWidth_pos two level i).ne']

private theorem chart_lift_continuous : Continuous toTorus :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

private theorem continuous_relativeRoot (dt : ℝ) : Continuous (relativeRoot dt) :=
  ((timeRoot_continuous dt).comp chart_lift_continuous).div_const _

private theorem continuous_fixed_chart (dt : ℝ) (width : Fin 3 → ℝ) (n : ℕ) :
    Continuous (chartSignal dt width n) :=
  ((continuous_relativeRoot dt).pow n).mul
    (Complex.continuous_ofReal.comp ((continuous_gaussianWeight width).comp chart_lift_continuous))

private theorem fixed_chart_integral (two : Bool) (level n : ℕ) :
    (∫ u, chartSignal (beamStep 1 level) (packetWidth two level) n u ∂chartMeasure) =
      (|(LinearMap.det (diagonalScale (packetScale two level)
        (fun i => (packetScale_pos two level i).ne')).toLinearMap)⁻¹| : ℝ) •
        ∫ k, fixedSignal two level n k := by
  rw [chart_change (packetScale two level) (fun i => (packetScale_pos two level i).ne') _
    (continuous_fixed_chart _ _ _)]
  congr 1
  unfold fixedSignal
  rw [integral_indicator (measurable_scaledCell _)]
  apply setIntegral_congr_fun (measurable_scaledCell _)
  intro k hk
  change relativeRoot (beamStep 1 level) (liftScaled (packetScale two level) k) ^ n *
    (gaussianWeight (packetWidth two level) (toTorus (liftScaled (packetScale two level) k)) : ℂ) =
      _
  rw [fixed_chart_envelope _ _ _ hk]

theorem fixedReadout_integral (two : Bool) (level n : ℕ) :
    fixedReadout two level n = (∫ k, fixedSignal two level n k) /
      ∫ k, fixedSignal two level 0 k := by
  rw [fixedReadout, readout_from_chart _ _ _ (beam_stable (time := 1) (by norm_num) le_rfl level),
    fixed_chart_integral, fixed_chart_integral]
  let he := diagonalScale (packetScale two level) (fun i => (packetScale_pos two level i).ne')
  have hdet : LinearMap.det he.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  simp only [Complex.real_smul]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (inv_ne_zero hdet)))]

private theorem fixedSignal_norm (two : Bool) (level n : ℕ) (k : Fin 3 → ℝ) :
    ‖fixedSignal two level n k‖ ≤ gaussianEnvelope k := by
  have hp : 0 ≤ gaussianEnvelope k := (Real.exp_pos _).le
  unfold fixedSignal
  by_cases hk : k ∈ scaledCell (packetScale two level)
  · rw [indicator_of_mem hk, norm_mul, norm_pow,
      relative_norm _ (beam_stable (time := 1) (by norm_num) le_rfl level), one_pow, one_mul,
      norm_real, Real.norm_of_nonneg hp]
  · simpa only [indicator_of_notMem hk, norm_zero]

private theorem continuous_gaussianEnvelope : Continuous gaussianEnvelope := by
  unfold gaussianEnvelope
  fun_prop

private theorem fixedSignal_integrable (two : Bool) (level n : ℕ) :
    Integrable (fixedSignal two level n) := by
  have hc := (((continuous_relativeRoot (beamStep 1 level)).comp
    (continuous_liftScaled (packetScale two level))).pow n).mul
      (Complex.continuous_ofReal.comp continuous_gaussianEnvelope)
  exact envelope_integrable.mono'
    (hc.aestronglyMeasurable.indicator (measurable_scaledCell _))
    (ae_of_all _ (fixedSignal_norm two level n))

private theorem windowGaussian_norm (two : Bool) (t : ℝ) (k : Fin 3 → ℝ) :
    ‖windowGaussian two t k‖ = gaussianEnvelope k := by
  have hp : 0 ≤ gaussianEnvelope k := (Real.exp_pos _).le
  rw [windowGaussian, norm_mul, norm_phase, one_mul, norm_real, Real.norm_of_nonneg hp]

private theorem windowGaussian_integrable (two : Bool) (t : ℝ) :
    Integrable (windowGaussian two t) := by
  have hp : Continuous (fun k : Fin 3 → ℝ => phase (-t * resolvedSquare two k)) := by
    cases two <;> unfold phase resolvedSquare <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      fun_prop
  exact envelope_integrable.mono'
    (hp.mul (Complex.continuous_ofReal.comp continuous_gaussianEnvelope)).aestronglyMeasurable
    (ae_of_all _ (fun k => (windowGaussian_norm two t k).le))

private theorem two_axis_product (t : ℝ) :
    (∫ k, windowGaussian true t k) = gaussianReadout t * gaussianReadout t * gaussianReadout 0 := by
  let f := fun (i : Fin 3) (x : ℝ) =>
    Complex.exp (-(1 + I * ((if i = 2 then 0 else t : ℝ) : ℂ)) * (x : ℂ) ^ 2)
  have he (k : Fin 3 → ℝ) : windowGaussian true t k = ∏ i, f i (k i) := by
    rw [Fin.prod_univ_three]
    unfold f windowGaussian phase resolvedSquare gaussianEnvelope
    rw [Fin.sum_univ_three, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true]
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  rfl

private theorem integrated_comparator (two : Bool) (t : ℝ) :
    (∫ k, windowGaussian two t k) / (envelopeMass : ℂ) = windowComparator two t := by
  have hd : (envelopeMass : ℂ) = gaussianReadout 0 ^ 3 := by
    rw [envelopeMass, ← integral_complex_ofReal, gaussian_mass_product]
  rw [hd]
  cases two
  · have h : (∫ k, windowGaussian false t k) =
        gaussianReadout t * gaussianReadout 0 * gaussianReadout 0 := by
      simpa [windowGaussian, resolvedSquare] using gaussian_product t
    rw [h]
    simp only [windowComparator, Bool.false_eq_true, ite_false, gaussianRatio]
    field_simp [gaussianReadout_ne_zero 0]
  · rw [two_axis_product]
    simp only [windowComparator, ite_true, gaussianRatio]
    field_simp [gaussianReadout_ne_zero 0]

private theorem fixed_band_subset {R : ℝ} {level : ℕ} (two : Bool)
    (hc : R < Real.pi * (resolution level : ℝ)) :
    retainedBand R ⊆ scaledCell (packetScale two level) := by
  intro k hk i hi
  have hscale := packetScale_pos two level i
  have hwidth := packetWidth_lower two level i
  have hki := abs_le.mpr (hk i hi)
  have hb : |k i / packetScale two level i| < 1 / 2 := by
    rw [abs_div, abs_of_pos hscale]
    apply (div_lt_iff₀ hscale).2
    unfold packetScale
    nlinarith [mul_le_mul_of_nonneg_left hwidth Real.pi_pos.le]
  exact ⟨(abs_lt.mp hb).1, (abs_lt.mp hb).2.le⟩

private theorem integrated_envelope_error (R E B : ℝ) {f g : (Fin 3 → ℝ) → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hE : 0 ≤ E)
    (inside : ∀ k ∈ retainedBand R, ‖f k - g k‖ ≤ E * gaussianEnvelope k)
    (outside : ∀ k ∉ retainedBand R, ‖f k - g k‖ ≤ B * gaussianEnvelope k) :
    ‖(∫ k, f k) - ∫ k, g k‖ ≤ E * envelopeMass + B * gaussianTail R := by
  let tail := (retainedBand R)ᶜ
  have hm : MeasurableSet tail := (measurable_retainedBand R).compl
  let H := (fun k => E * gaussianEnvelope k) + tail.indicator (fun k => B * gaussianEnvelope k)
  have hH : Integrable H :=
    (envelope_integrable.const_mul E).add ((envelope_integrable.const_mul B).indicator hm)
  rw [← integral_sub hf hg]
  apply (norm_integral_le_of_norm_le hH ?_).trans
  · unfold H
    simp only [Pi.add_apply]
    rw [integral_add (envelope_integrable.const_mul E)
      ((envelope_integrable.const_mul B).indicator hm), integral_indicator hm,
      integral_const_mul, integral_const_mul]
    rfl
  · filter_upwards with k
    change ‖f k - g k‖ ≤ H k
    have hp : 0 ≤ E * gaussianEnvelope k := mul_nonneg hE (Real.exp_pos _).le
    unfold H
    simp only [Pi.add_apply]
    by_cases hk : k ∈ retainedBand R
    · simpa only [indicator_of_notMem (show k ∉ tail from fun h => h hk), add_zero]
        using inside k hk
    · rw [indicator_of_mem (show k ∈ tail from hk)]
      exact (outside k hk).trans (le_add_of_nonneg_left hp)

private theorem window_numerator_error (two : Bool) (n : ℕ) (hn : n ≤ beamTick 99900) :
    ‖(∫ k, fixedSignal two 99900 n k) -
      ∫ k, windowGaussian two (elapsedSpread 99900 n) k‖ ≤
      envelopeMass / 15000 + 2 * gaussianTail 8 := by
  rw [div_eq_mul_inv, mul_comm envelopeMass]
  apply integrated_envelope_error 8 _ 2 (fixedSignal_integrable ..)
    (windowGaussian_integrable ..) (by norm_num)
  · intro k hk
    have hr : (8 : ℝ) < Real.pi * (resolution 99900 : ℝ) := by
      norm_num [resolution]
      linarith [Real.pi_gt_three]
    have hp : 0 ≤ gaussianEnvelope k := (Real.exp_pos _).le
    have hh := (fixed_phase_error (R := 8) (by norm_num) two _ _ hn k hk)
      .trans fixed_budget_certificate
    rw [fixedSignal, indicator_of_mem (fixed_band_subset two hr hk), windowGaussian,
      ← sub_mul, norm_mul, norm_real, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hh) hp
  · intro k _
    calc
      _ ≤ ‖fixedSignal two 99900 n k‖ + ‖windowGaussian two (elapsedSpread 99900 n) k‖ :=
        norm_sub_le _ _
      _ ≤ gaussianEnvelope k + gaussianEnvelope k :=
        add_le_add (fixedSignal_norm ..) (windowGaussian_norm ..).le
      _ = _ := by ring

private theorem window_denominator_error (two : Bool) :
    ‖(∫ k, fixedSignal two 99900 0 k) - (envelopeMass : ℂ)‖ ≤ gaussianTail 8 := by
  let g := fun k : Fin 3 → ℝ => (gaussianEnvelope k : ℂ)
  have hmatch : (∫ k, g k) = (envelopeMass : ℂ) := by
    rw [envelopeMass, ← integral_complex_ofReal]
  rw [← hmatch]
  have hh := integrated_envelope_error 8 0 1 (fixedSignal_integrable two 99900 0)
    envelope_integrable.ofReal (by norm_num : (0 : ℝ) ≤ 0) (g := g)
  suffices hinside : ∀ k ∈ retainedBand 8, ‖fixedSignal two 99900 0 k - g k‖ ≤
      0 * gaussianEnvelope k by
    simpa using hh hinside (fun k _ => by
      by_cases hk : k ∈ scaledCell (packetScale two 99900)
      · simpa [fixedSignal, hk, g, indicator_of_mem] using
          (show 0 ≤ gaussianEnvelope k from (Real.exp_pos _).le)
      · have h := (Real.exp_pos (-(∑ i, k i ^ 2))).le
        simp [fixedSignal, hk, g, indicator_of_notMem, norm_neg, norm_real,
          Real.norm_of_nonneg (show 0 ≤ gaussianEnvelope k from h)])
  intro k hk
  have hr : (8 : ℝ) < Real.pi * (resolution 99900 : ℝ) := by
    norm_num [resolution]
    linarith [Real.pi_gt_three]
  simp [fixedSignal, indicator_of_mem (fixed_band_subset two hr hk), g]

theorem windowComparator_norm_le (two : Bool) (t : ℝ) : ‖windowComparator two t‖ ≤ 1 := by
  cases two
  · exact gaussianRatio_norm_le t
  · change ‖gaussianRatio t ^ 2‖ ≤ 1
    rw [norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (gaussianRatio_norm_le t) 2

/-- A certified complex-amplitude error at every integer tick of either fixed packet. -/
theorem certified_window_complex (two : Bool) (n : ℕ) (hn : n ≤ beamTick 99900) :
    ‖fixedReadout two 99900 n - windowComparator two (elapsedSpread 99900 n)‖ ≤ 1 / 10000 := by
  let a := ∫ k, fixedSignal two 99900 n k
  let b := ∫ k, fixedSignal two 99900 0 k
  let c := ∫ k, windowGaussian two (elapsedSpread 99900 n) k
  let d : ℂ := envelopeMass
  have hden := window_denominator_error two
  have htail := radius_eight_tail
  have hmass := envelopeMass_pos
  have hbd : envelopeMass - gaussianTail 8 ≤ ‖b‖ := by
    have h := norm_sub_norm_le d b
    rw [norm_sub_rev] at h
    change ‖(envelopeMass : ℂ)‖ - ‖b‖ ≤ _ at h
    rw [norm_real, Real.norm_of_nonneg hmass.le] at h
    change ‖b - d‖ ≤ _ at hden
    linarith
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hbd
    linarith
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr hmass.ne'
  have he : c / d = windowComparator two (elapsedSpread 99900 n) := integrated_comparator _ _
  rw [fixedReadout_integral, ← he]
  change ‖a / b - c / d‖ ≤ _
  apply (ratio_error a b c d hb hd).trans
  apply (div_le_iff₀ (norm_pos_iff.mpr hb)).2
  have hnum := window_numerator_error two n hn
  change ‖a - c‖ ≤ _ at hnum
  change ‖b - d‖ ≤ _ at hden
  rw [he]
  have hmul := mul_le_mul (windowComparator_norm_le two (elapsedSpread 99900 n)) hden
    (norm_nonneg _) zero_le_one
  linarith

end

end Gouy
