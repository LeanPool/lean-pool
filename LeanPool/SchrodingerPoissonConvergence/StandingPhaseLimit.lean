/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StandingTimeBudget

/-! # Slow phase of the exact centered standing carrier -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex C19Core.CoarseGraining Filter
open scoped Topology
noncomputable section

/-- Sum of the two positive radial factors in the standing phase comparison. -/
def phaseRadialSum (freq : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.sqrt (centeredPhaseRateSq x.1 (361 + 38 * x.2 * freq)) +
    Real.sqrt (centeredPhaseRateSq x.1 361)

/-- A continuous extension of the normalized one-tick phase increment.
    The chart coordinates are the native step and the weak amplitude. -/
def standingPhaseSlope (freq : ℝ) (x : ℝ × ℝ) : ℂ :=
  star (carrierStep x.1) * ((↑(-19 * x.1 * freq : ℝ) : ℂ) - I *
    (↑((38 * freq * (1 - x.1 ^ 2 * ((361 + 38 * x.2 * freq) + 361) / 4)) / phaseRadialSum freq x :
      ℝ) : ℂ))

theorem standing_phase_slope_exact (h e freq : ℝ)
    (hr : 0 ≤ centeredPhaseRateSq h 361)
    (hs : 0 ≤ centeredPhaseRateSq h (361 + 38 * e * freq))
    (hden : phaseRadialSum freq (h, e) ≠ 0) :
    star (carrierStep h) * standingRoot h (361 + 38 * e * freq) - 1 =
      (↑(h * e : ℝ) : ℂ) * standingPhaseSlope freq (h, e) := by
  let k := 361 + 38 * e * freq
  let a := Real.sqrt (centeredPhaseRateSq h k)
  let b := Real.sqrt (centeredPhaseRateSq h 361)
  let f := 38 * freq * (1 - h ^ 2 * (k + 361) / 4) / phaseRadialSum freq (h, e)
  have hR : a - b = e * f := by
    have hq : (a - b) * (a + b) = e * (38 * freq * (1 - h ^ 2 * (k + 361) / 4)) := by
      have ht : centeredPhaseRateSq h k - centeredPhaseRateSq h 361 =
          e * (38 * freq * (1 - h ^ 2 * (k + 361) / 4)) := by
        dsimp only [k, centeredPhaseRateSq]
        ring
      linear_combination Real.sq_sqrt hs - Real.sq_sqrt hr + ht
    dsimp only [f]
    calc
      _ = (e * (38 * freq * (1 - h ^ 2 * (k + 361) / 4))) / phaseRadialSum freq (h,
        e) := (eq_div_iff hden).mpr hq
      _ = _ := by ring
  have hroot : standingRoot h k - carrierStep h =
      (↑(h * e : ℝ) : ℂ) * ((↑(-19 * h * freq : ℝ) : ℂ) - I * (f : ℂ)) := by
    apply Complex.ext
    · simp only [standingRoot, carrierStep, harmonicPhaseStep, Complex.star_def, conj_re, sub_re,
      mul_re,
        ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero, sub_zero, k]
      ring
    · simp only [standingRoot, carrierStep, harmonicPhaseStep, Complex.star_def, conj_im, sub_im,
      mul_im,
        ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero, zero_add, add_zero, one_mul]
      change -(h * a) - (-(h * b)) = h * e * (0 - f)
      linear_combination -h * hR
  have hz : star (carrierStep h) * carrierStep h = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, normSq_eq_norm_sq,
      (carrier_exact h hr).unit, one_pow, ofReal_one]
  change star (carrierStep h) * standingRoot h k - 1 = _
  rw [← hz]
  rw [← mul_sub, hroot]
  change _ = (↑(h * e : ℝ) : ℂ) * (star (carrierStep h) * ((↑(-19 * h * freq : ℝ) : ℂ) - I * (f :
    ℂ)))
  ring

theorem standing_phase_slope_tendsto (freq : ℝ) :
    Tendsto (standingPhaseSlope freq) (𝓝 (0, 0)) (𝓝 (-I * (freq : ℂ))) := by
  have hd : ContinuousAt (phaseRadialSum freq) (0, 0) := by
    unfold phaseRadialSum centeredPhaseRateSq
    fun_prop
  have h38 : phaseRadialSum freq (0, 0) = 38 := by norm_num [phaseRadialSum, centeredPhaseRateSq]
  have hq : ContinuousAt (fun x : ℝ × ℝ => (38 * freq * (1 - x.1 ^ 2 * ((361 + 38 * x.2 * freq) +
    361) / 4)) /
      phaseRadialSum freq x) (0, 0) := by
    apply ContinuousAt.div (by fun_prop) hd
    rw [h38]
    norm_num
  have hz : ContinuousAt (fun x : ℝ × ℝ => star (carrierStep x.1)) (0, 0) := by
    have hrep (x : ℝ × ℝ) : star (carrierStep x.1) =
        (↑(1 - x.1 ^ 2 * 361 / 2 : ℝ) : ℂ) + I * (↑(x.1 * Real.sqrt (centeredPhaseRateSq x.1 361)
          : ℝ) : ℂ) := by
      rw [carrierStep, star_star, harmonicPhaseStep]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two]
    simp_rw [hrep]
    unfold centeredPhaseRateSq
    fun_prop
  have hcont : ContinuousAt (standingPhaseSlope freq) (0, 0) := by
    unfold standingPhaseSlope
    apply hz.mul
    exact (Complex.continuous_ofReal.continuousAt.comp (by fun_prop)).sub
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hq))
  have hval : standingPhaseSlope freq (0, 0) = -I * (freq : ℂ) := by
    have ht : 38 * freq / 38 = freq := by ring
    norm_num [standingPhaseSlope, h38, carrierStep, harmonicPhaseStep, ht]
    change (1 : ℂ) * (I * (freq : ℂ)) = I * (freq : ℂ)
    exact one_mul _
  exact hval ▸ hcont.tendsto

private theorem unit_powers_distance (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show z ^ n * z - w ^ n * w = (z ^ n - w ^ n) * z + w ^ n * (z - w) by
      ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hz, hw, one_pow, mul_one, one_mul, Nat.cast_succ, add_mul,
      one_mul]
    exact add_le_add ih le_rfl

/-- A local phase error divided by the slow tick controls the phase error
    at every sample of a prescribed slow interval. -/
theorem standing_phase_window (d T freq : ℝ) (hd : 0 < d) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (n : ℕ) (ht : (n : ℝ) * d ≤ T) :
    ‖(star z * w) ^ n - Complex.exp (-I * (↑(freq * ((n : ℝ) * d)) : ℂ))‖ ≤
      T * (‖star z * w - Complex.exp (-I * (↑(freq * d) : ℂ))‖ / d) := by
  let r := Complex.exp (-I * (↑(freq * d) : ℂ))
  have hr : ‖r‖ = 1 := by
    dsimp only [r]
    rw [norm_exp]
    simp [Complex.mul_re]
  have heq : r ^ n = Complex.exp (-I * (↑(freq * ((n : ℝ) * d)) : ℂ)) := by
    dsimp only [r]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [← heq]
  refine (unit_powers_distance (star z * w) r (by simp [hz, hw]) hr n).trans ?_
  change (n : ℝ) * ‖star z * w - r‖ ≤ T * (‖star z * w - r‖ / d)
  apply (le_of_mul_le_mul_right · hd)
  calc
    _ = (n : ℝ) * d * ‖star z * w - r‖ := by ring
    _ ≤ T * ‖star z * w - r‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ = _ := by field_simp [hd.ne']

/-- Uniform phase error of the standing profile. The right side tends to
    zero as the native step and weak amplitude tend to zero. -/
theorem standing_exact_phase_error (h e freq T : ℝ) (hh : 0 < h) (hh₁ : h ≤ 1 / 32) (he : 0 < e)
    (hsmall : h * e * |freq| ≤ 1) (hr : 0 ≤ centeredPhaseRateSq h 361)
    (hs : 0 ≤ centeredPhaseRateSq h (361 + 38 * e * freq))
    (n : ℕ) (ht : (n : ℝ) * (h * e) ≤ T) :
    let z := carrierStep h
    let w := standingRoot h (361 + 38 * e * freq)
    ‖(star z * w) ^ n - Complex.exp (-I * (↑(freq * ((n : ℝ) * (h * e))) : ℂ))‖ ≤
      T * (‖standingPhaseSlope freq (h, e) - (-I * (freq : ℂ))‖ + h * e * freq ^ 2) := by
  intro z w
  let d := h * e
  let x := -I * (↑(freq * d) : ℂ)
  let S := standingPhaseSlope freq (h, e)
  have hd : 0 < d := mul_pos hh he
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg _) hd.le).trans ht
  have hunit := (standing_root_laws h (361 + 38 * e * freq) hs).1
  have hwin := standing_phase_window d T freq hd z w (carrier_exact h hr).unit hunit n ht
  have hden : phaseRadialSum freq (h, e) ≠ 0 := by
    have h₂ : h ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hh.le hh₁ 2
    have hp : 0 < centeredPhaseRateSq h 361 := by unfold centeredPhaseRateSq; nlinarith only [h₂]
    exact ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hp))
  have hx : ‖x‖ = d * |freq| := by
    dsimp only [x]
    rw [norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hd,
      mul_comm]
  have hxSmall : ‖x‖ ≤ 1 := by rw [hx]; exact hsmall
  have hRema := norm_exp_sub_one_sub_id_le hxSmall
  have hlin := standing_phase_slope_exact h e freq hr hs hden
  have heq : star z * w - Complex.exp x = (d : ℂ) * (S - (-I * (freq : ℂ))) - (Complex.exp x - 1 -
    x) := by
    change star z * w - 1 = (d : ℂ) * S at hlin
    dsimp only [x]
    push_cast
    linear_combination hlin
  have hbound : ‖star z * w - Complex.exp x‖ / d ≤ ‖S - (-I * (freq : ℂ))‖ + d * freq ^ 2 := by
    apply (div_le_iff₀ hd).mpr
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hd]
    rw [hx, mul_pow, sq_abs] at hRema
    nlinarith only [hRema]
  exact hwin.trans (mul_le_mul_of_nonneg_left hbound hT)

end
end C19SchrodingerPoisson
