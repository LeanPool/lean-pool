/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

/-
Adapted from version 1.1.0 of * A four - piece lower bound for dissections between noncongruent
regular polygons*, https://github.com / kanicoro0 / regular - polygon - dissection / tree/
757b4a18eea87584707afe09edc34cd3d36325cd, under Apache 2.0. The upstream port isolates the
cyclotomic sign argument and transports a square under the two embeddings.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Field.Subfield.Basic

/-! # The step and half - angle cotangent of a regular polygon -/
@[expose] public section

namespace FourTranslations
open scoped ComplexConjugate Real
noncomputable section

open Complex (I)

/-- Rotation through a real angle in radians. -/
def rot (t : ℝ) : ℂ := Complex.exp (t * I)

@[simp] theorem re_rot (t) : (rot t).re = Real.cos t := Complex.exp_ofReal_mul_I_re _
@[simp] theorem im_rot (t) : (rot t).im = Real.sin t := Complex.exp_ofReal_mul_I_im _
@[simp] theorem rot_norm (t) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem rot_zero : rot 0 = 1 := by simp [rot]
@[simp] theorem rot_pi : rot π = -1 := Complex.exp_pi_mul_I
@[simp] theorem rot_tau : rot (2 * π) = 1 := by
  rw [rot, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
theorem rot_add (s t) : rot (s + t) = rot s * rot t := by
  rw [rot, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl
theorem rot_neg (s) : rot (-s) = conj (rot s) := by
  apply Complex.ext <;> simp
variable (A : Subfield ℝ)

/-- Rotation matrices over a real subfield, in units of π. -/
def allowed : AddSubgroup ℝ where
  carrier := {x | (rot (x * π)).re ∈ A ∧ (rot (x * π)).im ∈ A}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, add_mul, rot_add, Complex.mul_re, Complex.mul_im] at *
    exact ⟨A.sub_mem (A.mul_mem ha.1 hb.1) (A.mul_mem ha.2 hb.2),
      A.add_mem (A.mul_mem ha.1 hb.2) (A.mul_mem ha.2 hb.1)⟩
  zero_mem' := by simp [A.one_mem, A.zero_mem]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, neg_mul, rot_neg, Complex.conj_re, Complex.conj_im] at *
    exact ⟨ha.1, A.neg_mem ha.2⟩

/-- The positive counterclockwise step of a regular j - gon. -/
def step (j : ℕ) := rot (2 / (j : ℝ) * π)

/-- Cotangent of the half angle, expressed in the field of the step. -/
def slope (z : ℂ) := (1 + z.re) / z.im

theorem step_pos {j : ℕ} (h : 3 ≤ j) : 0 < (step j).im := by
  rw [step, im_rot]
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have t : (2 : ℝ) < j := by exact_mod_cast (show 2 < j by omega)
  exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by positivity)).mpr t)

theorem unit_sum {z : ℂ} (h : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]

theorem numerator_pos {z : ℂ} (h : ‖z‖ = 1) (ne : z.im ≠ 0) : 0 < 1 + z.re := by
  nlinarith [unit_sum h, sq_pos_of_ne_zero ne]

theorem slope_pos {j : ℕ} (h : 3 ≤ j) : 0 < slope (step j) :=
  div_pos (numerator_pos (rot_norm _) (step_pos h).ne') (step_pos h)


end
end FourTranslations
