/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Window

/-! # Explicit finite-tick Gouy phases in one and two diffracting dimensions -/

@[expose] public section

namespace Gouy

open Complex

noncomputable section

/-- Principal angle read by the continuum comparator over the certified window. -/
def windowAngle (two : Bool) (t : ℝ) : ℝ :=
  if two then -Real.arctan t else -Real.arctan t / 2

theorem windowComparator_re_lower (two : Bool) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 / 2 ≤ (windowComparator two t).re := by
  cases two
  · exact gaussianRatio_re_lower ht ht'
  · exact gaussianRatio_square_re ht ht'

theorem gaussianRatio_square_arg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (gaussianRatio t ^ 2).arg = -Real.arctan t := by
  have hp : 0 < (gaussianRatio t ^ 2).re :=
    lt_of_lt_of_le (by norm_num) (gaussianRatio_square_re ht ht')
  rw [arg_eq_arctan_ratio hp, gaussianRatio_sq, Complex.inv_re, Complex.inv_im]
  have hn : Complex.normSq (1 + I * (t : ℂ)) ≠ 0 := by
    have hpos : 0 < Complex.normSq (1 + I * (t : ℂ)) := by
      rw [Complex.normSq_apply]
      have hreal : (1 + I * (t : ℂ)).re = 1 := by simp [Complex.mul_re]
      rw [hreal]
      nlinarith [sq_nonneg (1 + I * (t : ℂ)).im]
    exact hpos.ne'
  have hrec : (-(1 + I * (t : ℂ)).im / Complex.normSq (1 + I * (t : ℂ))) /
      ((1 + I * (t : ℂ)).re / Complex.normSq (1 + I * (t : ℂ))) = -t := by
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, one_mul, zero_add, sub_zero, add_zero, one_div]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ hn]
  rw [hrec, Real.arctan_neg]

theorem windowComparator_arg (two : Bool) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (windowComparator two t).arg = windowAngle two t := by
  cases two
  · exact gaussianRatio_arg t
  · exact gaussianRatio_square_arg ht ht'

/-- Both the principal angle and a nonzero amplitude floor hold for every native
tick, on either fixed initial spectrum, with one common constant timestep. -/
theorem certified_window_angle (two : Bool) (n : ℕ) (hn : n ≤ beamTick 99900) :
    ‖fixedReadout two 99900 n‖ ≥ 49 / 100 ∧
      |(fixedReadout two 99900 n).arg - windowAngle two (elapsedSpread 99900 n)| ≤ 1 / 500 := by
  let t := elapsedSpread 99900 n
  let z := fixedReadout two 99900 n
  let w := windowComparator two t
  have h0 : 0 ≤ t := elapsedSpread_nonneg _ _
  have h1 : t ≤ 1 := elapsedSpread_le_one hn
  have hw := windowComparator_re_lower two h0 h1
  have hwi : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans (windowComparator_norm_le _ _)
  have he : ‖z - w‖ ≤ 1 / 10000 := certified_window_complex two n hn
  have hzr : |z.re - w.re| ≤ ‖z - w‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
  have hz : z.re ≤ ‖z‖ := Complex.re_le_norm _
  have harg := detector_angle_error hw hwi he
  change ‖z‖ ≥ 49 / 100 ∧ |z.arg - windowAngle two t| ≤ 1 / 500
  rw [← windowComparator_arg two h0 h1]
  constructor <;> linarith only [hw, hz, (abs_le.mp (hzr.trans he)).1, he, harg]

/-- There are exactly 10^20 centered updates in the certified observation window. -/
theorem explicit_last_tick : beamTick 99900 = 10 ^ 20 := by
  norm_num [beamTick, resolution]

/-- The deterministic one-axis witness, at one spreading time. -/
theorem explicit_one_axis_tick :
    ‖fixedReadout false 99900 (10 ^ 20)‖ ≥ 49 / 100 ∧
      |(fixedReadout false 99900 (10 ^ 20)).arg + Real.pi / 8| ≤ 1 / 500 := by
  rw [← explicit_last_tick]
  have h := certified_window_angle false (beamTick 99900) le_rfl
  have ha : windowAngle false 1 = -Real.pi / 8 := by
    change -Real.arctan 1 / 2 = -Real.pi / 8
    rw [Real.arctan_one]
    ring
  rwa [elapsedSpread_last, ha, neg_div, sub_neg_eq_add] at h

/-- Resolving a second axis doubles the one-axis Gaussian reference angle
and gives a two-axis endpoint near minus pi over four. -/
theorem explicit_two_axis_tick :
    ‖fixedReadout true 99900 (10 ^ 20)‖ ≥ 49 / 100 ∧
      |(fixedReadout true 99900 (10 ^ 20)).arg + Real.pi / 4| ≤ 1 / 500 := by
  rw [← explicit_last_tick]
  have h := certified_window_angle true (beamTick 99900) le_rfl
  have ha : windowAngle true 1 = -Real.pi / 4 := by
    change -Real.arctan 1 = -Real.pi / 4
    rw [Real.arctan_one, neg_div]
  rwa [elapsedSpread_last, ha, neg_div, sub_neg_eq_add] at h

/-- Readings on the same fixed orbit are strictly ordered whenever the
reference angles are separated by more than the combined detector errors. -/
theorem fixed_window_order (two : Bool) {early late : ℕ}
    (he : early ≤ beamTick 99900) (hl : late ≤ beamTick 99900)
    (hsep : 1 / 250 < windowAngle two (elapsedSpread 99900 early) -
        windowAngle two (elapsedSpread 99900 late)) :
    (fixedReadout two 99900 late).arg < (fixedReadout two 99900 early).arg := by
  have h1 := abs_le.mp (certified_window_angle two early he).2
  have h2 := abs_le.mp (certified_window_angle two late hl).2
  linarith

end

end Gouy
