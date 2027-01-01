/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Convergence
public import LeanPool.C19Airy.Preparation

/-! # Finite-tick error from native dispersion, transverse spreading, and Gaussian tails -/

@[expose] public section

namespace Gouy

open C19Airy Complex Ehrenfest MeasureTheory Set

noncomputable section

/-- The box on which native dispersion is compared to the axial quadratic phase. -/
def retainedBand (radius : ℝ) : Set (Fin 3 → ℝ) :=
  univ.pi fun _ => Icc (-radius) radius

theorem measurable_retainedBand (radius : ℝ) : MeasurableSet (retainedBand radius) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- The spectral mass outside the chosen retained band. -/
def gaussianTail (radius : ℝ) : ℝ :=
  ∫ k in (retainedBand radius)ᶜ, gaussianEnvelope k

/-- The unnormalized mass of the three-dimensional reference Gaussian. -/
def envelopeMass : ℝ := ∫ k : Fin 3 → ℝ, gaussianEnvelope k

/-- A sum of the native phase error and the real transverse phase budget. -/
def finiteBudget (time : ℝ) (level : ℕ) (radius : ℝ) : ℝ :=
  let r := radius / (resolution level : ℝ)
  (beamTick level : ℝ) * (3 * beamStep time level * r *
    velocityBudget (beamStep time level) r) + 2 * time * r ^ 2

/-- The band stays within the actual half-open chart at the given resolution. -/
theorem retainedBand_subset_cell {level : ℕ} {radius : ℝ}
    (hr : radius < Real.pi * (resolution level : ℝ)) :
    retainedBand radius ⊆ scaledCell (beamScale level) := by
  intro k hk i hi
  have hk' := abs_le.mpr (hk i hi)
  have hw : (resolution level : ℝ) ≤ beamWidth level i := by
    have hm := resolution_lower level
    unfold beamWidth
    split
    · rfl
    · nlinarith
  have hscale := beamScale_pos level i
  have hb : |k i / beamScale level i| < 1 / 2 := by
    rw [abs_div, abs_of_pos hscale]
    apply (div_lt_iff₀ hscale).2
    unfold beamScale
    nlinarith [mul_le_mul_of_nonneg_left hw Real.pi_pos.le]
  exact ⟨(abs_lt.mp hb).1, (abs_lt.mp hb).2.le⟩

/-- Pointwise error of the carrier-relative native dynamics on the retained band. -/
theorem finite_phase_budget {time radius : ℝ} (ht : 0 < time) (ht' : time ≤ 1)
    (hr : 0 ≤ radius) (level : ℕ) (k : Fin 3 → ℝ) (hk : k ∈ retainedBand radius) :
    ‖relativeRoot (beamStep time level) (liftScaled (beamScale level) k) ^
        beamTick level - phase (-time * k 0 ^ 2)‖ ≤ finiteBudget time level radius := by
  let r := radius / (resolution level : ℝ)
  have hm := resolution_pos level
  have hk' (i : Fin 3) : |k i| ≤ radius := abs_le.mpr (hk i (mem_univ i))
  let theta := (beamTick level : ℝ) *
    parabolicAngle (beamStep time level) (liftScaled (beamScale level) k)
  have hp := native_tick_angle_error _ r (beamStep_pos ht level) (beamStep_small ht' level)
    (by positivity) _ (band_bound level k radius hr hk') (beamTick level)
  have hphase := phase_lipschitz (-theta) (-time * k 0 ^ 2)
  have hangle : -theta - (-time * k 0 ^ 2) =
      -(time * ((k 1) ^ 2 + (k 2) ^ 2) / (resolution level : ℝ) ^ 2) := by
    unfold theta
    rw [rescaled_parabolic]
    ring
  have hsq (i : Fin 3) : k i ^ 2 ≤ radius ^ 2 :=
    sq_le_sq.mpr ((hk' i).trans (le_abs_self _))
  rw [hangle, abs_neg, abs_of_nonneg (by positivity)] at hphase
  have hspread : time * (k 1 ^ 2 + k 2 ^ 2) / (resolution level : ℝ) ^ 2 ≤ 2 * time * r ^ 2 := by
    unfold r
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (hsq 1) ht.le,
      mul_le_mul_of_nonneg_left (hsq 2) ht.le]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (phase (-theta)) _).trans
    (add_le_add hp (hphase.trans hspread))

private theorem reference_integrand_integrable (time : ℝ) :
    Integrable (fun k : Fin 3 → ℝ => phase (-time * k 0 ^ 2) *
      (gaussianEnvelope k : ℂ)) := by
  have hc : Continuous (fun k : Fin 3 → ℝ => phase (-time * k 0 ^ 2)) := by
    unfold phase
    fun_prop
  have he : Continuous gaussianEnvelope := by unfold gaussianEnvelope; fun_prop
  refine envelope_integrable.mono'
    (hc.mul (Complex.continuous_ofReal.comp he)).aestronglyMeasurable ?_
  filter_upwards with k
  rw [norm_mul, norm_phase, one_mul, norm_real]
  exact (Real.norm_of_nonneg (show 0 ≤ gaussianEnvelope k from (Real.exp_pos _).le)).le

private theorem signal_integrable {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1)
    (level n : ℕ) : Integrable (scaledSignal time level n) :=
  envelope_integrable.mono' (scaledSignal_measurable time level n)
    (ae_of_all _ (scaledSignal_norm_le ht ht' level n))

/-- Both parts of the amplitude error are explicit integrals or elementary quantities.
The factor two on the tail uses only the two unit-phase envelopes. -/
theorem finite_numerator_error {time radius : ℝ} (ht : 0 < time) (ht' : time ≤ 1)
    (hr : 0 ≤ radius) (level : ℕ) (hc : radius < Real.pi * (resolution level : ℝ)) :
    ‖(∫ k, scaledSignal time level (beamTick level) k) -
      gaussianReadout time * gaussianReadout 0 * gaussianReadout 0‖ ≤
      finiteBudget time level radius * envelopeMass + 2 * gaussianTail radius := by
  let f := scaledSignal time level (beamTick level)
  let g := fun k : Fin 3 → ℝ => phase (-time * k 0 ^ 2) * (gaussianEnvelope k : ℂ)
  let tail := (retainedBand radius)ᶜ
  have hm : MeasurableSet tail := (measurable_retainedBand radius).compl
  let H := (fun k => finiteBudget time level radius * gaussianEnvelope k) +
    tail.indicator (fun k => 2 * gaussianEnvelope k)
  have hH : Integrable H :=
    (envelope_integrable.const_mul _).add ((envelope_integrable.const_mul _).indicator hm)
  rw [← gaussian_product]
  change ‖(∫ k, f k) - ∫ k, g k‖ ≤ _
  rw [← integral_sub (signal_integrable ht ht' level _) (reference_integrand_integrable _)]
  apply (norm_integral_le_of_norm_le hH ?_).trans
  · change (∫ k, H k) ≤ _
    unfold H
    simp only [Pi.add_apply]
    rw [integral_add (envelope_integrable.const_mul _)
      ((envelope_integrable.const_mul _).indicator hm), integral_indicator hm, integral_const_mul,
      integral_const_mul]
    rfl
  · filter_upwards with k
    have hpos : 0 ≤ gaussianEnvelope k := (Real.exp_pos _).le
    have hgn : ‖g k‖ = gaussianEnvelope k := by
      unfold g
      rw [norm_mul, norm_phase, one_mul, norm_real, Real.norm_of_nonneg hpos]
    have hn : 0 ≤ finiteBudget time level radius := by
      have hres := resolution_pos level
      have hstep := beamStep_pos ht level
      unfold finiteBudget velocityBudget
      positivity
    change ‖f k - g k‖ ≤ H k
    by_cases hk : k ∈ retainedBand radius
    · have hk' := retainedBand_subset_cell hc hk
      have hnottail : k ∉ tail := fun hh => hh hk
      unfold H
      rw [Pi.add_apply, indicator_of_notMem hnottail, add_zero]
      unfold f g scaledSignal
      rw [indicator_of_mem hk', ← sub_mul, norm_mul, norm_real, Real.norm_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right (finite_phase_budget ht ht' hr level k hk) hpos
    · unfold H
      rw [Pi.add_apply, indicator_of_mem (show k ∈ tail from hk)]
      have hf : ‖f k‖ ≤ gaussianEnvelope k := scaledSignal_norm_le ht ht' _ _ _
      have hb := (norm_sub_le (f k) (g k)).trans (add_le_add hf hgn.le)
      nlinarith [mul_nonneg hn hpos]

/-- Gaussian mass removed by the chart is bounded by all mass outside the retained band. -/
theorem finite_denominator_error {time radius : ℝ} (level : ℕ)
    (hc : radius < Real.pi * (resolution level : ℝ)) :
    ‖(∫ k, scaledSignal time level 0 k) - (envelopeMass : ℂ)‖ ≤ gaussianTail radius := by
  let cell := scaledCell (beamScale level)
  let g := fun k : Fin 3 → ℝ => (gaussianEnvelope k : ℂ)
  have hm : MeasurableSet cell := measurable_scaledCell _
  have hg : Integrable g := envelope_integrable.ofReal
  have he : scaledSignal time level 0 = cell.indicator g := by
    funext k
    unfold scaledSignal
    simp [g, cell]
  rw [he, envelopeMass, ← integral_complex_ofReal, integral_indicator hm]
  change ‖(∫ k in cell, g k) - ∫ k, g k‖ ≤ _
  rw [← integral_add_compl hm hg, sub_add_cancel_left, norm_neg]
  unfold gaussianTail
  have hn : ‖(∫ k in cellᶜ, g k)‖ ≤ ∫ k in cellᶜ, gaussianEnvelope k := by
    apply norm_integral_le_of_norm_le envelope_integrable.integrableOn
    filter_upwards with k
    change ‖(gaussianEnvelope k : ℂ)‖ ≤ gaussianEnvelope k
    rw [norm_real, Real.norm_of_nonneg (show 0 ≤ gaussianEnvelope k from (Real.exp_pos _).le)]
  exact hn.trans (setIntegral_mono_set envelope_integrable.integrableOn
    (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    (ae_of_all _ (fun _ hk hband => hk (retainedBand_subset_cell hc hband))))

/-- A ratio estimate isolates the separate errors in numerator and phase reference. -/
theorem ratio_error (a b exactNum exactDen : ℂ) (hb : b ≠ 0) (hden : exactDen ≠ 0) :
    ‖a / b - exactNum / exactDen‖ ≤
      (‖a - exactNum‖ + ‖exactNum / exactDen‖ * ‖b - exactDen‖) / ‖b‖ := by
  have he : a / b - exactNum / exactDen =
      ((a - exactNum) - exactNum / exactDen * (b - exactDen)) / b := by
    field_simp [hb, hden]
    ring
  rw [he, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])

private theorem envelopeMass_as_cube :
    (envelopeMass : ℂ) = gaussianReadout 0 ^ 3 := by
  rw [envelopeMass, ← integral_complex_ofReal, gaussian_mass_product]

/-- Finite-tick error of the normalized reading, with the exact reference
denominator and the two independently bounded contributions displayed. -/
theorem finite_readout_error {time radius : ℝ} (ht : 0 < time) (ht' : time ≤ 1)
    (hr : 0 ≤ radius) (level : ℕ) (hc : radius < Real.pi * (resolution level : ℝ))
    (hm : gaussianTail radius < envelopeMass) :
    ‖packetReadout (beamStep time level) (beamWidth level) (beamTick level) -
      gaussianReadout time / gaussianReadout 0‖ ≤
      (finiteBudget time level radius * envelopeMass +
        (2 + ‖gaussianReadout time / gaussianReadout 0‖) * gaussianTail radius) /
        (envelopeMass - gaussianTail radius) := by
  let a := ∫ k, scaledSignal time level (beamTick level) k
  let b := ∫ k, scaledSignal time level 0 k
  let c := gaussianReadout time * gaussianReadout 0 * gaussianReadout 0
  let d : ℂ := envelopeMass
  have hdreal : 0 ≤ envelopeMass := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hd : d ≠ 0 := by
    change (envelopeMass : ℂ) ≠ 0
    rw [envelopeMass_as_cube]
    exact pow_ne_zero _ (gaussianReadout_ne_zero 0)
  have hbd : ‖b - d‖ ≤ gaussianTail radius := finite_denominator_error level hc
  have hdb : envelopeMass - gaussianTail radius ≤ ‖b‖ := by
    have hh : ‖d‖ - ‖b‖ ≤ ‖d - b‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at hh
    change ‖(envelopeMass : ℂ)‖ - ‖b‖ ≤ _ at hh
    rw [norm_real, Real.norm_of_nonneg hdreal] at hh
    linarith
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hdb
    linarith
  have ha : ‖a - c‖ ≤ _ := finite_numerator_error ht ht' hr level hc
  have he : c / d = gaussianReadout time / gaussianReadout 0 := by
    dsimp [c, d]
    rw [envelopeMass_as_cube]
    field_simp [gaussianReadout_ne_zero 0]
  rw [readout_rescaled ht ht']
  change ‖a / b - gaussianReadout time / gaussianReadout 0‖ ≤ _
  have hsum := add_le_add ha (mul_le_mul_of_nonneg_left hbd (norm_nonneg (c / d)))
  have hn : 0 ≤ ‖a - c‖ + ‖c / d‖ * ‖b - d‖ := by positivity
  have hsmall : 0 < envelopeMass - gaussianTail radius := sub_pos.mpr hm
  rw [← he]
  apply (ratio_error _ _ _ _ hb hd).trans
  apply (div_le_div_of_nonneg_left hn hsmall hdb).trans
  apply (div_le_div_of_nonneg_right hsum hsmall.le).trans_eq
  congr 1
  ring


end

end Gouy
