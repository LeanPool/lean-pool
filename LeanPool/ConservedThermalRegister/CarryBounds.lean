/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.CarryEncoding

/-! # Quantitative control of both real, signed boundary coordinates -/

@[expose] public section

namespace C200.Entropy.Pulse
/-- Weighted complex coordinate in which the homogeneous carry update is a rotation. -/
noncomputable def carryCoord (c : Carry) : ℂ := (c.1 : ℂ) + root * (c.2 : ℂ)

private theorem rotated_step (x : ℤ) (c : Carry) :
    carryCoord (carryStep x c) = (1 / 2 - root) * (carryCoord c + ((x - U3.bit (emit x c) : ℤ) :
      ℂ)) := by
  have hr := root_poly
  have hd := congrArg (fun z : ℤ => (z : ℂ)) (digit_split x c)
  unfold carryCoord carryStep
  push_cast at hd ⊢
  linear_combination ((1 : ℂ) / 2 - root) * (-hd) + (c.2 : ℂ) / 2 * hr

private theorem norm_rotation : ‖1 / 2 - root‖ = 1 := by
  have e : (1 / 2 - root : ℂ) = (starRingEnd ℂ) root := by apply Complex.ext <;> norm_num [root]
  rw [e, Complex.norm_conj, root_norm]

private theorem bit_abs (b : Bool) : |((U3.bit b : ℤ) : ℝ)| ≤ 1 := by cases b <;> norm_num [U3.bit]

/-- A single rotor increases the rotation norm by at most |x|+1, not by a multiplicative
constant. -/
theorem carry_step_norm (x : ℤ) (c : Carry) :
    ‖carryCoord (carryStep x c)‖ ≤ ‖carryCoord c‖ + |(x : ℝ)| + 1 := by
  rw [rotated_step, norm_mul, norm_rotation, one_mul]
  have h := norm_add_le (carryCoord c) (((x - U3.bit (emit x c) : ℤ) : ℂ))
  have e : ‖(((x - U3.bit (emit x c) : ℤ) : ℂ))‖ = |(x : ℝ) - (U3.bit (emit x c) : ℝ)| := by
    change ‖(((x - U3.bit (emit x c) : ℤ) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, Int.cast_sub]
  rw [e] at h
  linarith [abs_sub (x : ℝ) (U3.bit (emit x c) : ℝ), bit_abs (emit x c)]

private theorem coord_square (c : Carry) : ‖carryCoord c‖ ^ 2 = (c.1 : ℝ) ^ 2 + (c.1 : ℝ) * (c.2 :
  ℝ) / 2 + (c.2 : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [carryCoord, root, Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]

/-- Each of the two integer coordinates has magnitude at most twice the rotation norm. -/
theorem coord_components (c : Carry) :
    |(c.1 : ℝ)| ≤ 2 * ‖carryCoord c‖ ∧ |(c.2 : ℝ)| ≤ 2 * ‖carryCoord c‖ := by
  have h := coord_square c
  have e : (c.1 : ℝ) ^ 2 ≤ 4 * ‖carryCoord c‖ ^ 2 := by
    nlinarith [sq_nonneg ((c.1 : ℝ) + (c.2 : ℝ)), sq_nonneg (c.1 : ℝ), sq_nonneg (c.2 : ℝ)]
  have e' : (c.2 : ℝ) ^ 2 ≤ 4 * ‖carryCoord c‖ ^ 2 := by
    nlinarith [sq_nonneg ((c.1 : ℝ) + (c.2 : ℝ)), sq_nonneg (c.1 : ℝ), sq_nonneg (c.2 : ℝ)]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [norm_nonneg (carryCoord c)]

/-- Total terminal norm for this actual block, allowing arbitrary incoming carry. -/
theorem normalized_norm (n : ℕ) (x : Fin n → ℤ) (c : Carry) :
    ‖carryCoord (normalize n x c).2‖ ≤ ‖carryCoord c‖ + ∑ i : Fin n, (|(x i : ℝ)| + 1) := by
  induction n generalizing c with
  | zero => simp [normalize]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change ‖carryCoord (normalize n _ (carryStep (x (Fin.last n)) c)).2‖ ≤ _
    linarith [ih (fun i => x i.castSucc) (carryStep (x (Fin.last n)) c),
      carry_step_norm (x (Fin.last n)) c]

/-- Printed zero-start bound for both signed block terminals, using the true integer input. -/
theorem terminal_l1 (n : ℕ) (x : Fin n → ℤ) :
    |((normalize n x (0, 0)).2.1 : ℝ)| + |((normalize n x (0, 0)).2.2 : ℝ)| ≤
        4 * ∑ i : Fin n, (|(x i : ℝ)| + 1) := by
  have h := normalized_norm n x (0, 0)
  have h0 : carryCoord (0, 0) = 0 := by simp [carryCoord]
  rw [h0, norm_zero, zero_add] at h
  obtain ⟨a, b⟩ := coord_components (normalize n x (0, 0)).2
  linarith
end C200.Entropy.Pulse
