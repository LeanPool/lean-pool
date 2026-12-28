/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Spectrum

/-! # A second frequency-gap gain from time variation of the source -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex C19Core.CoarseGraining MeasureTheory Filter
noncomputable section

/-- Total variation of the first `n` increments of a complex forcing history. -/
def inputVariation (f : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ‖f (j + 1) - f j‖

private theorem increment_bound {w : ℂ} {g f : ℕ → ℂ}
    (hw : ‖w‖ = 1) (step : ∀ j, g (j + 1) = w * g j + f j)
    (hg0 : g 0 = 0) (n : ℕ) :
    ‖g (n + 1) - g n‖ ≤ ‖f 0‖ + inputVariation f n := by
  induction n with
  | zero => simp [step 0, hg0, inputVariation]
  | succ n ih =>
    have hstep : g (n + 2) - g (n + 1) =
        w * (g (n + 1) - g n) + (f (n + 1) - f n) := by
      linear_combination step (n + 1) - step n
    rw [hstep]
    calc
      _ ≤ ‖w * (g (n + 1) - g n)‖ + ‖f (n + 1) - f n‖ := norm_add_le _ _
      _ ≤ _ := by
        have hv : inputVariation f (n + 1) =
            inputVariation f n + ‖f (n + 1) - f n‖ := by
          unfold inputVariation
          rw [Finset.sum_range_succ]
        rw [norm_mul, hw, one_mul, hv]
        linarith only [ih]

/-- Summation by parts for a unit rotation with arbitrary initial data.
The endpoint and variation costs give a bound without counting steps. -/
theorem rotation_input_variation_bound {w : ℂ} {g f : ℕ → ℂ}
    (hw : ‖w‖ = 1) (step : ∀ j, g (j + 1) = w * g j + f j) (n : ℕ) :
    ‖1 - w‖ * ‖g n‖ ≤ ‖1 - w‖ * ‖g 0‖ + (‖f 0‖ + ‖f n‖ + inputVariation f n) := by
  let a := fun j => g j - w ^ j * g 0
  have ha0 : a 0 = 0 := by simp [a]
  have hast (j : ℕ) : a (j + 1) = w * a j + f j := by
    dsimp only [a]
    rw [step j, pow_succ]
    ring
  have he : (1 - w) * a n = f n - (a (n + 1) - a n) := by
    linear_combination hast n
  have hA : ‖1 - w‖ * ‖a n‖ ≤ ‖f 0‖ + ‖f n‖ + inputVariation f n := by
    rw [← norm_mul, he]
    exact (norm_sub_le _ _).trans (by linarith only [increment_bound hw hast ha0 n])
  have hn : ‖g n‖ ≤ ‖a n‖ + ‖g 0‖ := by
    have hdecomp : g n = a n + w ^ n * g 0 := by unfold a; ring
    simpa only [norm_mul, norm_pow, hw, one_pow, one_mul] using
      (calc ‖g n‖ = ‖a n + w ^ n * g 0‖ := congrArg norm hdecomp
            _ ≤ ‖a n‖ + ‖w ^ n * g 0‖ := norm_add_le _ _)
  calc
    _ ≤ ‖1 - w‖ * (‖a n‖ + ‖g 0‖) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ ≤ _ := by rw [mul_add]; linarith only [hA]

private theorem first_difference_variation {z w : ℂ} {u f : ℕ → ℂ}
    (roots : z * w = 1) (hw : ‖w‖ = 1) (evolves : DrivenMode z w u f)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (n : ℕ) :
    ‖1 - w‖ * ‖frequencyDifference z u n‖ ≤ ‖f 0‖ + ‖f n‖ + inputVariation f n := by
  let g := frequencyDifference z u
  have step : ∀ j, g (j + 1) = w * g j + f j :=
    frequency_difference_step roots evolves
  have hg0 : g 0 = 0 := by simp [g, frequencyDifference, hu0, hu1]
  have h : (1 - w) * g n = f n - (g (n + 1) - g n) := by
    linear_combination step n
  change ‖1 - w‖ * ‖g n‖ ≤ _
  rw [← norm_mul, h]
  calc
    _ ≤ ‖f n‖ + ‖g (n + 1) - g n‖ := norm_sub_le _ _
    _ ≤ _ := by linarith only [increment_bound hw step hg0 n]

/-- For conjugate roots, slow variation gives one additional denominator
gain. The estimate includes both roots and the exact preparation terms.
It controls a driven linear row without prescribing a source in the
nonlinear native equations. -/
theorem conjugate_mode_variation_bound {z : ℂ} {u f : ℕ → ℂ}
    (roots : z * star z = 1) (hz : ‖z‖ = 1)
    (evolves : DrivenMode z (star z) u f)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (n : ℕ) :
    (‖1 - z‖ * ‖z - star z‖) * ‖u n‖ ≤
      2 * (‖f 0‖ + ‖f n‖ + inputVariation f n) := by
  have hs : ‖star z‖ = 1 := by simpa only [norm_star] using hz
  have heq : ‖1 - star z‖ = ‖1 - z‖ := by
    simpa only [star_sub, star_one] using (norm_star (1 - z))
  have hp := first_difference_variation roots hs evolves hu0 hu1 n
  rw [heq] at hp
  have hevolves : DrivenMode (star z) z u f := by
    intro j
    simpa only [add_comm (star z) z] using evolves j
  have hm := first_difference_variation ((mul_comm (star z) z).trans roots) hz hevolves hu0 hu1 n
  have hx : (z - star z) * u n = frequencyDifference (star z) u n -
      frequencyDifference z u n := by unfold frequencyDifference; ring
  rw [mul_assoc, ← norm_mul, hx]
  calc
    _ ≤ ‖1 - z‖ * (‖frequencyDifference (star z) u n‖ + ‖frequencyDifference z u n‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ _ := by rw [mul_add]; linarith only [hm, hp]

/-- For the centered C19 wave in a stable mode, temporal variation turns
the pair of square-root denominators into the single elliptic denominator. -/
theorem centered_mode_variation_bound {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (hCFL : h ^ 2 * K ≤ 2) {u f : ℕ → ℂ}
    (evolves : ∀ j, u (j + 2) =
      (2 - ((h ^ 2 * K : ℝ) : ℂ)) * u (j + 1) - u j + f j)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (n : ℕ) :
    h ^ 2 * K * ‖u n‖ ≤ 2 * (‖f 0‖ + ‖f n‖ + inputVariation f n) := by
  let z := harmonicPhaseStep h K
  have hrate : 0 ≤ centeredPhaseRateSq h K := by
    unfold centeredPhaseRateSq
    apply mul_nonneg hK.le
    linarith
  have hzSq : normSq z = 1 := (harmonicPhaseStep_laws h K hrate).1
  have hz : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hzSq
    nlinarith [norm_nonneg z]
  have hroots : z * star z = 1 := by
    rw [Complex.star_def, mul_conj, hzSq, ofReal_one]
  have htrace : z + star z = 2 - ((h ^ 2 * K : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [z, harmonicPhaseStep, pow_two, Complex.mul_re, Complex.mul_im]
      ring
    · simp [z, harmonicPhaseStep, pow_two, Complex.mul_re, Complex.mul_im]
  have hre : z.re = 1 - h ^ 2 * K / 2 := rfl
  have hshift : ‖1 - z‖ = h * Real.sqrt K := by
    have hsquare : ‖1 - z‖ ^ 2 = (h * Real.sqrt K) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, mul_pow, Real.sq_sqrt hK.le]
      rw [Complex.normSq_apply] at hzSq ⊢
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      nlinarith only [hzSq, hre]
    exact le_antisymm (le_of_sq_le_sq hsquare.le (by positivity))
      (le_of_sq_le_sq hsquare.ge (norm_nonneg _))
  have hgap : h * Real.sqrt K ≤ ‖z - star z‖ := by
    have hR : Real.sqrt K ≤ 2 * Real.sqrt (centeredPhaseRateSq h K) := by
      have hs := Real.sq_sqrt hrate
      have hk := Real.sq_sqrt hK.le
      have hm : K ≤ 4 * centeredPhaseRateSq h K := by
        unfold centeredPhaseRateSq
        nlinarith only [mul_le_mul_of_nonneg_right hCFL hK.le, hK]
      exact le_of_sq_le_sq (by nlinarith only [hm, hs, hk]) (by positivity)
    have hc := Complex.abs_im_le_norm (z - star z)
    have him : (z - star z).im = 2 * h * Real.sqrt (centeredPhaseRateSq h K) := by
      simp [z, harmonicPhaseStep]
      ring
    rw [him, abs_of_nonneg (by positivity)] at hc
    calc
      _ ≤ h * (2 * Real.sqrt (centeredPhaseRateSq h K)) := mul_le_mul_of_nonneg_left hR hh.le
      _ = 2 * h * Real.sqrt (centeredPhaseRateSq h K) := by ring
      _ ≤ _ := hc
  have hinput : DrivenMode z (star z) u f := by
    intro j
    rw [htrace]
    exact evolves j
  have hb := conjugate_mode_variation_bound hroots hz hinput hu0 hu1 n
  have hprod : (h * Real.sqrt K) * (h * Real.sqrt K) = h ^ 2 * K := by
    rw [← pow_two, mul_pow, Real.sq_sqrt hK.le]
  rw [← hprod]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgap (show 0 ≤ h * Real.sqrt K by positivity))
    (norm_nonneg _)).trans (by simpa only [hshift] using hb)

theorem regulator_mode_adiabatic {h eps M : ℝ} (hh : 0 < h) (hhmax : h ≤ 1 / 16)
    (he : 0 < eps) (k : Momentum) (hk : k ∈ frequencyCube eps) (hk0 : k ≠ 0)
    {u f : ℕ → ℂ}
    (evolves : ∀ j, u (j + 2) =
      (2 - ((h ^ 2 * regulatorSymbol (eps • k) : ℝ) : ℂ)) * u (j + 1) - u j + f j)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (n : ℕ)
    (hf : ‖f 0‖ + ‖f n‖ + inputVariation f n ≤ h ^ 2 * eps ^ 6 * M) :
    ‖u n‖ / eps ^ 2 ≤ (2 * Real.pi ^ 2 * eps ^ 2) * (M / ‖k‖ ^ 2) := by
  let K := regulatorSymbol (eps • k)
  let L := K / eps ^ 2
  have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hrad : ‖k‖ ≤ Real.pi * Real.sqrt L := scaled_regulator_symbol_lower eps he k hk
  have hL : 0 < L := by
    by_contra! hn
    rw [Real.sqrt_eq_zero_of_nonpos hn, mul_zero] at hrad
    exact (not_lt_of_ge hrad) hkpos
  have hEq : K = eps ^ 2 * L := by
    dsimp [L]
    field_simp
  have hK : 0 < K := by rw [hEq]; positivity
  have hCFL : h ^ 2 * K ≤ 2 := by
    have hs : K ≤ 96 := regulator_symbol_upper (eps • k)
    have ht := pow_le_pow_left₀ hh.le hhmax 2
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans (by linarith)
  have hb := centered_mode_variation_bound hh hK hCFL evolves hu0 hu1 n
  have hforced := hb.trans (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 2))
  have hrad2 := pow_le_pow_left₀ hkpos.le hrad 2
  rw [mul_pow, Real.sq_sqrt hL.le] at hrad2
  have hs : (‖k‖ ^ 2 / Real.pi ^ 2) * ‖u n‖ ≤ L * ‖u n‖ :=
    mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).2 (by simpa [mul_comm] using hrad2))
      (norm_nonneg _)
  have hscaled : L * ‖u n‖ ≤ 2 * eps ^ 4 * M := by
    apply le_of_mul_le_mul_left _ (show 0 < h ^ 2 * eps ^ 2 by positivity)
    rw [hEq] at hforced
    convert hforced using 1 <;> ring
  have hcombined := hs.trans hscaled
  have hcross : ‖k‖ ^ 2 * ‖u n‖ ≤ 2 * Real.pi ^ 2 * eps ^ 4 * M := by
    have hp := mul_le_mul_of_nonneg_left hcombined (sq_nonneg Real.pi)
    convert hp using 1 <;> field_simp [Real.pi_pos.ne']
  apply (div_le_iff₀ (sq_pos_of_pos he)).2
  rw [show (2 * Real.pi ^ 2 * eps ^ 2 * (M / ‖k‖ ^ 2)) * eps ^ 2 =
    (2 * Real.pi ^ 2 * eps ^ 4 * M) / ‖k‖ ^ 2 by ring]
  exact (le_div_iff₀ (sq_pos_of_pos hkpos)).2 (by simpa [mul_comm] using hcross)

/-- Improved regulator response under a bound on the *total temporal
variation of the input*, including the two endpoints. The integrable
inverse-square majorant retains arbitrarily low frequencies. -/
theorem regulator_synthesis_adiabatic {h eps : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps)
    (u f : Momentum → ℕ → ℂ) (M : Momentum → ℝ) (phase : Momentum → ℂ)
    (hM : ∀ k, 0 ≤ M k) (hphase : ∀ k, ‖phase k‖ = 1)
    (hint : Integrable (fun k => M k / ‖k‖ ^ 2))
    (evolves : ∀ k ∈ frequencyCube eps, ∀ j, u k (j + 2) =
      (2 - ((h ^ 2 * regulatorSymbol (eps • k) : ℝ) : ℂ)) * u k (j + 1) - u k j + f k j)
    (hu0 : ∀ k, u k 0 = 0) (hu1 : ∀ k, u k 1 = 0) (n : ℕ)
    (hf : ∀ k ∈ frequencyCube eps,
      ‖f k 0‖ + ‖f k n‖ + inputVariation (f k) n ≤ h ^ 2 * eps ^ 6 * M k) :
    ‖∫ k in frequencyCube eps, phase k * (u k n / (eps : ℂ) ^ 2)‖ ≤
      2 * Real.pi ^ 2 * eps ^ 2 * ∫ k, M k / ‖k‖ ^ 2 := by
  let C := 2 * Real.pi ^ 2 * eps ^ 2
  have hrest : volume.restrict (frequencyCube eps) ≤ volume := Measure.restrict_le_self
  have hmajor : Integrable (fun k => M k / ‖k‖ ^ 2) (volume.restrict (frequencyCube eps)) :=
    hint.mono_measure hrest
  have hpoint : ∀ᵐ k ∂volume.restrict (frequencyCube eps),
      ‖phase k * (u k n / (eps : ℂ) ^ 2)‖ ≤ C * (M k / ‖k‖ ^ 2) := by
    have hcube : MeasurableSet (frequencyCube eps) :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    filter_upwards [ae_restrict_mem hcube,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : Momentum))] with k hk hn
    rw [norm_mul, hphase, one_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos he]
    exact regulator_mode_adiabatic hh hhmax he k hk hn
      (evolves k hk) (hu0 k) (hu1 k) n (hf k hk)
  calc
    _ ≤ ∫ k in frequencyCube eps, C * (M k / ‖k‖ ^ 2) :=
      norm_integral_le_of_norm_le (hmajor.const_mul C) hpoint
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
      exact integral_mono_measure hrest
        (Eventually.of_forall fun k => div_nonneg (hM k) (sq_nonneg _)) hint

end
end C19SchrodingerPoisson
