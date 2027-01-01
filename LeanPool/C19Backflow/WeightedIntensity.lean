/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBackflowDerivation at commit
295f968139b947175e52c32c5e420bd67a734324.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Backflow.ReadoutBridge

/-! # Spatial intensity throughout the open amplitude window -/

@[expose] public section

namespace Backflow

open C19SpeedLimit C19Core.CoarseGraining Complex
open scoped RCLike

noncomputable section

private theorem weighted_two_mode_intensity (a b : ℂ) (w : ℝ) :
    normSq (a - (w : ℂ) * b) =
      normSq a + w ^ 2 * normSq b - 2 * w * (star a * b).re := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem weighted_site_interference {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) (x : Axis) :
    weightedSiteIntensity w h n x = 1 + w ^ 2 - 2 * w *
      (character (-1) x * (star (C19Wigner.root 8 h slow ^ n) *
        C19Wigner.root 8 h fast ^ n)).re := by
  unfold weightedSiteIntensity weightedLine
  rw [weighted_two_mode_intensity]
  have hslow := character_norm (-1) x
  have hfast := character_norm (-2) x
  have hrslow := root_band_norm hs slow
  have hrfast := root_band_norm hs fast
  have hphase := character_phase_ratio x
  simp only [Complex.normSq_eq_norm_sq, norm_mul, norm_pow, hslow, hfast,
    hrslow, hrfast, one_pow, mul_one]
  rw [star_mul]
  rw [show (star (C19Wigner.root 8 h slow ^ n) * star (character (-1) x)) *
      (character (-2) x * C19Wigner.root 8 h fast ^ n) =
      character (-1) x * (star (C19Wigner.root 8 h slow ^ n) *
        C19Wigner.root 8 h fast ^ n) by
        calc
          _ = (star (character (-1) x) * character (-2) x) *
              (star (C19Wigner.root 8 h slow ^ n) * C19Wigner.root 8 h fast ^ n) := by ring
          _ = _ := by rw [hphase]]

theorem weighted_regional_interference {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) :
    weightedRegionalIntensity w h n = 4 * (1 + w ^ 2) - 2 * w *
      (slabCharacter * (star (C19Wigner.root 8 h slow ^ n) *
        C19Wigner.root 8 h fast ^ n)).re := by
  unfold weightedRegionalIntensity slabCharacter
  rw [weighted_site_interference hs w n 5,
    weighted_site_interference hs w n 6,
    weighted_site_interference hs w n 7,
    weighted_site_interference hs w n 0]
  simp only [add_mul, Complex.add_re]
  ring

/-- Every positive weight in the current window also has a regional
intensity rise on the first exact tick. -/
theorem weighted_regional_intensity_rises {w : ℝ} (hw : 0 < w) :
    weightedRegionalIntensity w specimenStep 0 <
      weightedRegionalIntensity w specimenStep 1 := by
  let b := star (C19Wigner.root 8 specimenStep slow) *
    C19Wigner.root 8 specimenStep fast
  have hbi : 0 < b.im := specimen_root_cross_im_positive
  have hbn : ‖b‖ = 1 := by
    dsimp [b]
    simp [root_band_norm specimen_stable]
  have hbr : b.re ≤ 1 := (Complex.re_le_norm b).trans_eq hbn
  have hs : 0 < diagonalPart := diagonalPart_positive
  rw [weighted_regional_interference specimen_stable w 0,
    weighted_regional_interference specimen_stable w 1,
    slab_character_exact]
  simp only [pow_zero, pow_one, star_one, mul_one]
  change 4 * (1 + w ^ 2) - 2 * w * (1 + (1 + 2 * diagonalPart : ℂ) * I).re <
    4 * (1 + w ^ 2) - 2 * w * ((1 + (1 + 2 * diagonalPart : ℂ) * I) * b).re
  simp only [add_re, one_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
    mul_zero, sub_zero, I_re, add_im, one_im, mul_im, zero_mul, add_zero,
    I_im, mul_one, sub_self, one_mul, zero_add, sub_lt_sub_iff_left]
  have hp : 0 < 1 + 2 * diagonalPart := by linarith
  have hsum : 0 < (1 - b.re) + (1 + 2 * diagonalPart) * b.im := by
    nlinarith [mul_pos hp hbi]
  nlinarith [mul_pos hw hsum]

/-- Both effects occur in a non-singleton neighborhood of amplitudes on
one and the same exact free packet preparation. -/
theorem weighted_both_effects {w : ℝ}
    (hwlo : 799 / 1000 < w) (hwhi : w < 801 / 1000) :
    (∀ n ≤ 16, weightedPlaneFlux w specimenStep n 0 < 0) ∧
    weightedRegionalIntensity w specimenStep 0 <
      weightedRegionalIntensity w specimenStep 1 := by
  constructor
  · intro n hn
    exact (weighted_sustained_cuts hwlo hwhi n hn).1.trans_lt (by norm_num)
  · exact weighted_regional_intensity_rises (by linarith)

end

end Backflow
