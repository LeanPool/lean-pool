/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Explicit configurations attaining equality -/

@[expose] public section

namespace Sept
noncomputable section
open Real

/-- The positive golden ratio. -/
def phi := (1 + Real.sqrt 5) / 2
theorem phi_gt : 1 < phi := by
  unfold phi
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
theorem phi_inv : phi⁻¹ = phi - 1 := by
  apply inv_eq_of_mul_eq_one_right
  unfold phi
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- The cosine of an integer multiple of pi divided by thirty. -/
def c (i : ℤ) := Real.cos (i * π / 30)

theorem c_mem (i : ℤ) : c i ∈ C := by
  refine ⟨(i : ℚ) / 60, ?_⟩
  unfold c; push_cast; congr 1; ring

theorem c_strict {i j : ℤ} (hi : 0 ≤ i) (hj : j ≤ 30) (h : i < j) : c j < c i := by
  have H : (i : ℝ) < j := by exact_mod_cast h
  have H' : (j : ℝ) ≤ 30 := by exact_mod_cast hj
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

theorem c_add (i j : ℤ) : 2 * c j * c i = c (i + j) + c (i - j) := by
  unfold c
  push_cast
  rw [add_mul, sub_mul, add_div, sub_div, Real.cos_add, Real.cos_sub]
  ring

theorem c_flip (i : ℤ) : c (30 - i) = -c i := by
  unfold c; push_cast
  rw [show (30 - (i : ℝ)) * π / 30 = π - i * π / 30 by ring, Real.cos_pi_sub]

theorem c_flip' (i : ℤ) : c (30 + i) = -c i := by
  unfold c; push_cast
  rw [show (30 + (i : ℝ)) * π / 30 = π + i * π / 30 by ring, Real.cos_add]
  simp

theorem c_neg (i : ℤ) : c (-i) = c i := by simp [c, neg_div]
theorem c0 : c 0 = 1 := by simp [c]
theorem c30 : c 30 = -1 := by simpa [c0] using c_flip 0
theorem c6 : 2 * c 6 = phi := by
  unfold c phi; norm_num
  rw [show (6 : ℝ) * π / 30 = π / 5 by ring, Real.cos_pi_div_five]
  ring
theorem c10 : c 10 = 1 / 2 := by
  unfold c; norm_num
  rw [show (10 : ℝ) * π / 30 = π / 3 by ring, Real.cos_pi_div_three]
theorem c_shift (i : ℤ) : c (i + 10) + c (i - 10) = c i := by
  rw [← c_add, c10]
  ring

theorem c12 : c 12 = c 6 - 1 / 2 := by
  have h := c_add 6 6
  norm_num [c0] at h
  have h' : phi ^ 2 = phi + 1 := by
    unfold phi; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  rw [← c6] at h'
  nlinarith

theorem c18 : 2 * c 18 = -phi⁻¹ := by
  have h := c_flip 12
  norm_num at h
  rw [h, c12, phi_inv, ← c6]
  ring

/-- The seven first-coordinate angle indices in a sharpness configuration. -/
def ix (e : Bool) : Fin 7 → ℤ :=
  if e then ![0, 28, 18, 10, 24, 15, 8] else ![0, 4, 6, 10, 12, 15, 16]
/-- The seven second-coordinate angle indices in a sharpness configuration. -/
def iy (e : Bool) : Fin 7 → ℤ :=
  if e then ![18, 4, 10, 15, 6, 12, 16] else ![6, 8, 10, 15, 18, 24, 28]
/-- The positive golden ratio or its negative reciprocal used in the explicit configurations. -/
def slope (e : Bool) := if e then -phi⁻¹ else phi

theorem model_eq (e : Bool) (i : Fin 7) :
    c (iy e i) = slope e * (c (ix e i) - 1 / 2) := by
  have a := c_shift 12
  have b := c_shift 6
  have h1 := c_flip 6
  have h2 := c_flip 8
  have h3 := c_flip 2
  have h4 := c_flip 12
  have h5 := c_flip 15
  have h6 := c_flip 9
  have h7 := c_flip 4
  have h8 := c_flip 14
  have h9 := c_flip' 16
  have h10 := c_flip' 6
  have h11 := c_flip' 12
  have h12 := c_flip' 3
  have h13 := c_flip 3
  have h14 := c_shift 14
  norm_num [c_neg] at a b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have ht : slope true = 2 * c 18 := c18.symm
  have hf : slope false = 2 * c 6 := c6.symm
  cases e <;> fin_cases i <;>
    norm_num [ix, iy, ht, hf, mul_sub, c_add, c_neg] <;>
    linarith only [a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, c0, c10, c12]
end
end Sept
