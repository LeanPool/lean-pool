/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

/-! Scale separation for the projected geometry. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix
open scoped Pointwise

variable {L u : ℕ}

theorem distortion_cost (lo : 4 ≤ (L : ℝ)) :
    ((L ^ 32 : ℕ) : ℝ) * ((L : ℝ) ^ 200)⁻¹ * (((L ^ 32 : ℕ) : ℝ) * L) = ((L : ℝ) ^ 135)⁻¹ := by
  have lp : 0 < (L : ℝ) := by linarith
  push_cast
  field_simp

theorem path_budget (lo : 4 ≤ (L : ℝ)) (ul : u ≤ L) :
    (((u ^ 6 : ℕ) : ℝ) ^ 2) * (((L : ℝ) ^ 14)⁻¹ + 2 * ((L ^ 24 : ℕ) : ℝ) * ((L : ℝ) ^ 200)⁻¹ +
      2 * (((L ^ 24 : ℕ) : ℝ) * (L : ℝ)) * ((L : ℝ) ^ 5000)⁻¹) ≤ 1 := by
  have one : 1 ≤ (L : ℝ) := by linarith
  have lp : 0 < (L : ℝ) := by linarith
  have ul' : (u : ℝ) ≤ L := by exact_mod_cast ul
  push_cast
  have a : 2 * (L : ℝ) ^ 24 * ((L : ℝ) ^ 200)⁻¹ ≤ ((L : ℝ) ^ 14)⁻¹ := by
    field_simp
    exact (by linarith : 2 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))
  have b : 2 * ((L : ℝ) ^ 24 * L) * ((L : ℝ) ^ 5000)⁻¹ ≤ ((L : ℝ) ^ 14)⁻¹ := by
    field_simp
    exact (by linarith : 2 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))
  calc
    _ ≤ ((L : ℝ) ^ 6) ^ 2 * (3 * ((L : ℝ) ^ 14)⁻¹) := by gcongr; linarith only [a, b]
    _ ≤ _ := by field_simp; nlinarith only [lo]

theorem path_capacity (lo : 4 ≤ (L : ℝ)) (i : Fin L) :
    (4 * (L : ℝ) * i.val) ^ 2 ≤ ((L ^ 24 : ℕ) : ℝ) * ((L : ℝ) ^ 14)⁻¹ := by
  have one : 1 ≤ (L : ℝ) := by linarith
  have lp : 0 < (L : ℝ) := by linarith
  have bd : (i.val : ℝ) ≤ L := by exact_mod_cast i.isLt.le
  push_cast
  calc
    _ ≤ ((L : ℝ) * L * L) ^ 2 := by gcongr
    _ ≤ _ := by field_simp; exact one_le_pow₀ one

theorem rotation_cost (lo : 1048576 ≤ (L : ℝ)) :
    (1000 : ℝ)⁻¹ + 2 * L * ((L : ℝ) ^ 200)⁻¹ ≤ 1 / 100 := by
  have one : 1 ≤ (L : ℝ) := by linarith
  have lp : 0 < (L : ℝ) := by linarith
  have t : 2 * L * ((L : ℝ) ^ 200)⁻¹ ≤ 1 / 1000 := by
    field_simp
    exact (by linarith : 2 * 1000 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))
  linarith only [t]

theorem bracket_cost (lo : 1048576 ≤ (L : ℝ)) :
    6 * L * ((L : ℝ) ^ 200)⁻¹ ≤ ((L : ℝ) ^ 150)⁻¹ := by
  have one : 1 ≤ (L : ℝ) := by linarith
  have lp : 0 < (L : ℝ) := by linarith
  field_simp
  exact (by linarith : 6 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))

theorem final_cost (lo : 1048576 ≤ (L : ℝ)) :
    2 * ((L : ℝ) ^ 120)⁻¹ * (((L ^ 32 : ℕ) : ℝ) * L) + 3 * ((L : ℝ) ^ 135)⁻¹ +
      (2 * (((L : ℝ) ^ 120)⁻¹) ^ 2 + 4 * L * ((L : ℝ) ^ 200)⁻¹) * (((L ^ 32 : ℕ) : ℝ) * L) +
      2 * ((L : ℝ) ^ 135)⁻¹ ≤ ((L : ℝ) ^ 60)⁻¹ := by
  have one : 1 ≤ (L : ℝ) := by linarith
  have lp : 0 < (L : ℝ) := by linarith
  have a : ((L : ℝ) ^ 135)⁻¹ ≤ ((L : ℝ) ^ 87)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by decide))
  have b : 2 * (((L : ℝ) ^ 120)⁻¹) ^ 2 + 4 * L * ((L : ℝ) ^ 200)⁻¹ ≤ 3 * ((L : ℝ) ^ 120)⁻¹ := by
    have q := bracket_cost lo
    have z : ((L : ℝ) ^ 150)⁻¹ ≤ ((L : ℝ) ^ 120)⁻¹ := by
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by decide))
    have r : (((L : ℝ) ^ 120)⁻¹) ^ 2 ≤ ((L : ℝ) ^ 120)⁻¹ := by
      have le : ((L : ℝ) ^ 120)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
      rw [sq]; exact mul_le_of_le_one_right (by positivity) le
    linarith only [q.trans z, r, show 0 ≤ L * ((L : ℝ) ^ 200)⁻¹ by positivity]
  push_cast
  have t : ((L : ℝ) ^ 120)⁻¹ * ((L : ℝ) ^ 32 * L) = ((L : ℝ) ^ 87)⁻¹ := by field_simp
  have w : 10 * ((L : ℝ) ^ 87)⁻¹ ≤ ((L : ℝ) ^ 60)⁻¹ := by
    field_simp
    exact (by linarith : 10 ≤ (L : ℝ)).trans (le_self_pow₀ one (by decide))
  linarith only [a, t, w, mul_le_mul_of_nonneg_right b (show 0 ≤ (L : ℝ) ^ 32 * L by positivity)]

theorem palette_cost (hu : 1048576 ≤ u) :
    (2 * 1 * (1000 * (u ^ 6) ^ 2) + 1) ^ ((u ^ 6) ^ 2 * (u ^ 6) ^ 2) ≤ 2 ^ (u ^ 50) := by
  have up : 0 < u := by omega
  have a : 2 * 1 * (1000 * (u ^ 6) ^ 2) + 1 ≤ u ^ 13 := by
    calc
      _ ≤ u ^ 12 * 2001 := by have := Nat.one_le_pow 12 u up; nlinarith only [this]
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (2 ^ (u ^ 13)) ^ ((u ^ 6) ^ 2 * (u ^ 6) ^ 2) :=
      Nat.pow_le_pow_left (a.trans (Nat.lt_two_pow_self (n := u ^ 13)).le) _
    _ = 2 ^ (u ^ 37) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right up (by decide))

end BGT.Walks
