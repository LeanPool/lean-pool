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

public import LeanPool.C19Backflow.Interference

/-! # Spatial intensity of the exact two-mode packet -/

@[expose] public section

namespace Backflow

open C19SpeedLimit C19Core.CoarseGraining Complex
open scoped RCLike

noncomputable section

/-- Spatially averaged squared amplitude on the whole periodic lattice. -/
def totalIntensity (h : ℝ) (n : ℕ) : ℝ :=
  (nativeOverlap 8 (packet 8 h amplitudes n) (packet 8 h amplitudes n)).re

/-- The exact native Fourier modes remain orthogonal at every layer. -/
theorem total_intensity_modal {h : ℝ} (hs : StableBand h) (n : ℕ) :
    (totalIntensity h n : ℂ) = ∑ k : PacketMode 8, normSq (amplitudes k) := by
  classical
  unfold totalIntensity nativeOverlap packet
  simp_rw [synthesis_parseval]
  have hm (k : PacketMode 8) :
      normSq (modeAt h (packetRates 8) amplitudes n k) = normSq (amplitudes k) := by
    unfold modeAt
    rw [Complex.normSq_eq_norm_sq, norm_mul, norm_pow,
      show ‖harmonicPhaseStep h (packetRates 8 k)‖ = 1 by
        exact root_band_norm hs k.1, one_pow, one_mul,
      ← Complex.normSq_eq_norm_sq]
  have hconj (z : ℂ) : (star z * z).re = normSq z := by
    simp [Complex.normSq_apply, Complex.mul_re]
  simp only [Complex.re_sum, hconj, hm]
  rw [Fintype.sum_prod_type_right]

theorem modal_intensity_exact :
    (∑ k : PacketMode 8, normSq (amplitudes k)) = 41 / 25 := by
  classical
  have he (k : PacketMode 8) : normSq (amplitudes k) =
      (if k = (slow, 0) then 1 else 0) + (if k = (fast, 0) then 16 / 25 else 0) := by
    by_cases hslow : k = (slow, 0)
    · subst k
      simp [amplitudes, distinct_modes, Complex.normSq_apply]
    · by_cases hfast : k = (fast, 0)
      · subst k
        have hf : fast ≠ slow := Ne.symm distinct_modes
        simp [amplitudes, hf, Complex.normSq_apply]
        norm_num
      · simp [amplitudes, hslow, hfast]
  simp_rw [he, Finset.sum_add_distrib]
  simp
  norm_num

theorem total_intensity_exact {h : ℝ} (hs : StableBand h) (n : ℕ) :
    totalIntensity h n = 41 / 25 := by
  have hm := total_intensity_modal hs n
  rw [modal_intensity_exact] at hm
  exact_mod_cast hm

/-- The faster spatial mode has a strictly higher native squared frequency. -/
theorem slow_modal_rate : modalRate 8 slow = 385 - 24 * diagonalPart := by
  rw [modalRate, c19_symbol_cos]
  simp only [momentum, slow, axial, Fin.isValue, Matrix.cons_val_zero, ZMod.val_neg_one,
    Nat.cast_ofNat, Matrix.cons_val_one, ZMod.val_zero, CharP.cast_eq_zero, mul_zero,
    zero_div, Real.cos_zero, Matrix.cons_val, mul_one, diagonalPart]
  rw [show 2 * Real.pi * (7 : ℝ) / 8 = 2 * Real.pi - Real.pi / 4 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_four]
  ring

theorem fast_modal_rate : modalRate 8 fast = 385 := by
  rw [modalRate, c19_symbol_cos]
  have hv : ((-2 : ZMod 8).val : ℝ) = 6 := by
    exact_mod_cast (show (-2 : ZMod 8).val = 6 by decide)
  simp only [momentum, fast, axial, Fin.isValue, Matrix.cons_val_zero, hv, Nat.cast_ofNat,
    Matrix.cons_val_one, ZMod.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
    Real.cos_zero, Matrix.cons_val, mul_one]
  rw [show 2 * Real.pi * (6 : ℝ) / 8 = 2 * Real.pi - Real.pi / 2 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_two]
  ring

/-- Four slices between the two cuts used in the charge balance. -/
def regionalIntensity (h : ℝ) (n : ℕ) : ℝ :=
  normSq (line h n 5) + normSq (line h n 6) +
    normSq (line h n 7) + normSq (line h n 0)

theorem character_mode_add (k l x : Axis) :
    character (k + l) x = character k x * character l x := by
  simp [character, add_mul, AddChar.map_add_eq_mul]

theorem character_phase_ratio (x : Axis) :
    star (character (-1) x) * character (-2) x = character (-1) x := by
  have hd : (-2 : Axis) = -1 + -1 := by decide
  rw [hd, character_mode_add]
  have hu : star (character (-1) x) * character (-1) x = 1 := by
    change (starRingEnd ℂ) (character (-1) x) * character (-1) x = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      character_norm]
    norm_num
  rw [← mul_assoc, hu, one_mul]

private theorem two_mode_intensity (a b : ℂ) :
    normSq (a - (4 / 5 : ℂ) * b) =
      normSq a + (16 / 25) * normSq b - (8 / 5) * (star a * b).re := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The change at each site is entirely the interference of the two exact roots. -/
theorem site_intensity_interference {h : ℝ} (hs : StableBand h)
    (n : ℕ) (x : Axis) :
    normSq (line h n x) = 41 / 25 - (8 / 5) *
      (character (-1) x * (star (C19Wigner.root 8 h slow ^ n) *
        C19Wigner.root 8 h fast ^ n)).re := by
  unfold line
  rw [two_mode_intensity]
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
  norm_num

/-- Sum of the slow-mode characters over the four selected slab slices. -/
def slabCharacter : ℂ :=
  character (-1) 5 + character (-1) 6 + character (-1) 7 + character (-1) 0

theorem regional_intensity_interference {h : ℝ} (hs : StableBand h) (n : ℕ) :
    regionalIntensity h n = 164 / 25 - (8 / 5) *
      (slabCharacter * (star (C19Wigner.root 8 h slow ^ n) *
        C19Wigner.root 8 h fast ^ n)).re := by
  unfold regionalIntensity slabCharacter
  rw [site_intensity_interference hs n 5, site_intensity_interference hs n 6,
    site_intensity_interference hs n 7, site_intensity_interference hs n 0]
  simp only [add_mul, Complex.add_re]
  ring

theorem slab_character_exact :
    slabCharacter = 1 + (1 + 2 * diagonalPart : ℂ) * I := by
  have h5 : character (-1) 5 = -character (-1) 1 := by
    rw [show (5 : Axis) = 4 + 1 by decide, character_add, slow_character_four]
    ring
  have h6 : character (-1) 6 = -(character (-1) 1 ^ 2) := by
    rw [show (6 : Axis) = 4 + 2 by decide, character_add, slow_character_four,
      show (2 : Axis) = ((2 : ℕ) : Axis) by norm_num, character_nat]
    ring
  have h7 : character (-1) 7 = -(character (-1) 1 ^ 3) := by
    rw [show (7 : Axis) = 4 + 3 by decide, character_add, slow_character_four,
      show (3 : Axis) = ((3 : ℕ) : Axis) by norm_num, character_nat]
    ring
  have h0 : character (-1) 0 = 1 := by simp [character]
  unfold slabCharacter
  rw [h5, h6, h7, h0, slow_character_one]
  have hd : (diagonalPart : ℂ) ^ 2 = 1 / 2 := by
    simpa using congrArg (fun x : ℝ => (x : ℂ)) diagonalPart_square
  have hz2 : ((diagonalPart : ℂ) - (diagonalPart : ℂ) * I) ^ 2 = -I := by
    linear_combination (diagonalPart : ℂ) ^ 2 * Complex.I_sq - (2 * I) * hd
  have hz3 : ((diagonalPart : ℂ) - (diagonalPart : ℂ) * I) ^ 3 =
      -(diagonalPart : ℂ) - (diagonalPart : ℂ) * I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hz2]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hz2, hz3]
  ring

theorem specimen_root_cross_im_positive :
    0 < (star (C19Wigner.root 8 specimenStep slow) *
      C19Wigner.root 8 specimenStep fast).im := by
  let s := diagonalPart
  have hs : 0 < s := diagonalPart_positive
  have hsupper : s < 17 / 24 := diagonalPart_upper
  have hks : modalRate 8 slow = 385 - 24 * s := slow_modal_rate
  have hkf : modalRate 8 fast = 385 := fast_modal_rate
  have horder : modalRate 8 slow < modalRate 8 fast := by rw [hks, hkf]; linarith
  have hslowpos : 0 < modalRate 8 slow := by rw [hks]; linarith
  have hfastpos : 0 < modalRate 8 fast := by rw [hkf]; norm_num
  let T (k : Site) := modalRate 8 k * (1 - specimenStep ^ 2 * modalRate 8 k / 4)
  have htpos : 0 < T slow := by
    dsimp [T]
    apply mul_pos hslowpos
    have hb := modalRate_upper 8 slow
    norm_num [specimenStep] at *
    linarith
  have htorder : T slow < T fast := by
    dsimp [T]
    rw [hks, hkf]
    norm_num [specimenStep]
    nlinarith [diagonalPart_square]
  have hroot := Real.sqrt_lt_sqrt htpos.le htorder
  have hslowim : 0 ≤ (C19Wigner.root 8 specimenStep slow).im := by
    change 0 ≤ specimenStep * Real.sqrt (T slow)
    exact mul_nonneg (by norm_num [specimenStep]) (Real.sqrt_nonneg _)
  have him : (C19Wigner.root 8 specimenStep slow).im <
      (C19Wigner.root 8 specimenStep fast).im := by
    change specimenStep * Real.sqrt (T slow) < specimenStep * Real.sqrt (T fast)
    exact mul_lt_mul_of_pos_left hroot (by norm_num [specimenStep])
  have hre : 0 < (C19Wigner.root 8 specimenStep slow).re := by
    change 0 < 1 - specimenStep ^ 2 * modalRate 8 slow / 2
    have hb := modalRate_upper 8 slow
    norm_num [specimenStep] at *
    linarith
  have hrediff : (C19Wigner.root 8 specimenStep fast).re <
      (C19Wigner.root 8 specimenStep slow).re := by
    change 1 - specimenStep ^ 2 * modalRate 8 fast / 2 <
      1 - specimenStep ^ 2 * modalRate 8 slow / 2
    nlinarith [horder, (show 0 < specimenStep ^ 2 by norm_num [specimenStep])]
  have hsr : (star (C19Wigner.root 8 specimenStep slow)).re =
      (C19Wigner.root 8 specimenStep slow).re := by simp
  have hsi : (star (C19Wigner.root 8 specimenStep slow)).im =
      -(C19Wigner.root 8 specimenStep slow).im := by simp
  simp only [Complex.mul_im, hsr, hsi]
  nlinarith [mul_pos hre (sub_pos.mpr him),
    mul_nonneg (sub_nonneg.mpr hrediff.le) hslowim]

/-- The same first native tick that has reverse plane current increases the
spatial intensity in the four-slice region between the two cuts. -/
theorem regional_intensity_rises_first_tick :
    regionalIntensity specimenStep 0 < regionalIntensity specimenStep 1 := by
  let b := star (C19Wigner.root 8 specimenStep slow) *
    C19Wigner.root 8 specimenStep fast
  have hbi : 0 < b.im := specimen_root_cross_im_positive
  have hbn : ‖b‖ = 1 := by
    dsimp [b]
    simp [root_band_norm specimen_stable]
  have hbr : b.re ≤ 1 := (Complex.re_le_norm b).trans_eq hbn
  have hs : 0 < diagonalPart := diagonalPart_positive
  rw [regional_intensity_interference specimen_stable 0,
    regional_intensity_interference specimen_stable 1,
    slab_character_exact]
  simp only [pow_zero, pow_one, star_one, mul_one]
  change 164 / 25 - (8 / 5) * (1 + (1 + 2 * diagonalPart : ℂ) * I).re <
    164 / 25 - (8 / 5) * ((1 + (1 + 2 * diagonalPart : ℂ) * I) * b).re
  simp [Complex.mul_re, Complex.add_re]
  nlinarith [mul_pos (by linarith : 0 < 1 + 2 * diagonalPart) hbi]

theorem current_and_intensity_agree_first_tick :
    planeFlux specimenStep 1 0 < 0 ∧
      regionalIntensity specimenStep 0 < regionalIntensity specimenStep 1 := by
  exact ⟨(sustained_cuts 1 (by omega)).1.trans_lt (by norm_num),
    regional_intensity_rises_first_tick⟩

/-- The conserved spatial average supplies a single fixed normalization. -/
def normalizedRegionalIntensity (h : ℝ) (n : ℕ) : ℝ :=
  regionalIntensity h n / (8 * totalIntensity h n)

theorem normalized_regional_intensity_rises_first_tick :
    normalizedRegionalIntensity specimenStep 0 <
      normalizedRegionalIntensity specimenStep 1 := by
  unfold normalizedRegionalIntensity
  rw [total_intensity_exact specimen_stable 0,
    total_intensity_exact specimen_stable 1]
  exact div_lt_div_of_pos_right regional_intensity_rises_first_tick (by norm_num)

end

end Backflow
