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

public import LeanPool.C19Backflow.Current

/-! # An analytic two-mode backflow witness at the initial layer -/

@[expose] public section

namespace Backflow

open C19SpeedLimit C19Core.CoarseGraining Complex

noncomputable section

/-- The common real part of the eighth-root character and minus its imaginary part. -/
def diagonalPart : ℝ := Real.sqrt 2 / 2

theorem diagonalPart_positive : 0 < diagonalPart := by unfold diagonalPart; positivity

theorem diagonalPart_square : diagonalPart ^ 2 = 1 / 2 := by
  rw [diagonalPart, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem diagonalPart_upper : diagonalPart < 17 / 24 := by
  have hh := diagonalPart_positive
  by_contra! hl
  nlinarith [diagonalPart_square, mul_nonneg (sub_nonneg.mpr hl) hh.le]

theorem character_add (k x y : Axis) :
    character k (x + y) = character k x * character k y := by
  simp [character, mul_add, AddChar.map_add_eq_mul]

theorem character_norm (k x : Axis) : ‖character k x‖ = 1 := by
  rw [character, ZMod.stdAddChar_apply]
  simp

theorem character_nat (k : Axis) (n : ℕ) :
    character k (n : Axis) = character k 1 ^ n := by
  induction n with
  | zero => simp [character]
  | succ n ih => rw [Nat.cast_succ, character_add, ih, pow_succ]

private theorem character_integer (k : ℤ) :
    character (k : Axis) 1 = exp (((Real.pi * (k : ℝ) / 4 : ℝ) : ℂ) * I) := by
  unfold character
  rw [mul_one, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem slow_character_one :
    character (-1) 1 = (diagonalPart : ℂ) - (diagonalPart : ℂ) * I := by
  have h := character_integer (-1)
  norm_num only [Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
  rw [show (Real.pi * (-1 : ℝ) / 4) = -(Real.pi / 4) by ring,
    Complex.exp_mul_I] at h
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.ofReal_neg] at h
  simpa [diagonalPart, sub_eq_add_neg] using h

theorem fast_character_one : character (-2) 1 = -I := by
  have h := character_integer (-2)
  norm_num only [Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
  rw [show (Real.pi * (-2 : ℝ) / 4) = -(Real.pi / 2) by ring,
    Complex.exp_mul_I] at h
  simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two] using h

private theorem slow_fourth_power :
    ((diagonalPart : ℂ) - (diagonalPart : ℂ) * I) ^ 4 = -1 := by
  have hd : (diagonalPart : ℂ) ^ 2 = 1 / 2 := by
    simpa using congrArg (fun x : ℝ => (x : ℂ)) diagonalPart_square
  have hs : ((diagonalPart : ℂ) - (diagonalPart : ℂ) * I) ^ 2 = -I := by
    linear_combination (diagonalPart : ℂ) ^ 2 * Complex.I_sq -
      (2 * I) * hd
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs, neg_sq, Complex.I_sq]

theorem slow_character_four : character (-1) 4 = -1 := by
  rw [show (4 : Axis) = ((4 : ℕ) : Axis) by norm_num, character_nat, slow_character_one]
  exact slow_fourth_power

theorem fast_character_four : character (-2) 4 = 1 := by
  rw [show (4 : Axis) = ((4 : ℕ) : Axis) by norm_num, character_nat, fast_character_one]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, neg_sq, I_sq]
  norm_num

/-- Each occupied spatial mode, by itself, has the forward current sign. -/
theorem forward_modes (k : Axis) (hk : k = -1 ∨ k = -2) (x : Axis) :
    0 < rightFlux (character k x) (character k (x + 1)) := by
  rw [rightFlux, LeanGauge.Matter.cross, character_add, ← mul_assoc]
  have hc : star (character k x) * character k x = 1 := by
    change (starRingEnd ℂ) (character k x) * character k x = 1
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, character_norm]
    simp
  rw [hc, one_mul]
  rcases hk with rfl | rfl
  · rw [slow_character_one]
    simp [mul_im, diagonalPart_positive]
  · rw [fast_character_one]
    norm_num

/-- At the prepared layer the line shape is independent of the timestep. -/
theorem initial_line (h : ℝ) (x : Axis) :
    line h 0 x = character (-1) x - (4 / 5 : ℂ) * character (-2) x := by
  simp [line]

theorem initial_right_cut (h : ℝ) : planeFlux h 0 0 = -(12 / 5) * (4 / 5 - diagonalPart) := by
  unfold planeFlux rightFlux LeanGauge.Matter.cross
  have hz (k : Axis) : character k 0 = 1 := by simp [character]
  rw [initial_line, initial_line, zero_add, hz, hz, slow_character_one, fast_character_one]
  simp [Complex.mul_im, Complex.mul_re]
  ring

theorem initial_left_cut (h : ℝ) : planeFlux h 0 4 = (108 / 5) * (diagonalPart + 4 / 5) := by
  unfold planeFlux rightFlux LeanGauge.Matter.cross
  rw [initial_line, initial_line, character_add, character_add,
    slow_character_four, fast_character_four, slow_character_one, fast_character_one]
  simp [Complex.mul_im, Complex.mul_re]
  ring

theorem right_cut_has_margin (h : ℝ) : planeFlux h 0 0 < -1 / 5 := by
  rw [initial_right_cut]
  linarith [diagonalPart_upper]

theorem left_cut_has_margin (h : ℝ) : 1 < planeFlux h 0 4 := by
  rw [initial_left_cut]
  linarith [diagonalPart_positive]

end

end Backflow
