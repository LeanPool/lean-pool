/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Branches
public import LeanPool.OrdinaryChowla.Transport.UniformMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting subgroups and charging the individual bad-prime lists -/

@[expose] public noncomputable section
open OAI.Erdos3 Real

namespace Chowla.LocalLift

theorem charging {u w T j x : ℝ} {c : ℕ} (hu : 0 ≤ u) (hj : 0 ≤ j)
    (hx : 0 ≤ x) (ht : 1 ≤ T) (hT : T ≤ Real.exp u) :
    ∃ t : ℕ, 0 < t ∧
      2 * T * ((Minimax.subgroupBudget w : ℝ) * (1 : ℕ)) ≤ t ∧
      (t : ℝ) ≤ Real.exp (u + 2 + (w + 4) ^ 4) ∧
      2 * T * (((1 + Minimax.subgroupBudget w *
        (Transport.cap c j * ⌈Real.exp x⌉₊) : ℕ) : ℝ) + 1) ≤
        Real.exp (u + 3 + (w + 4) ^ 4 + ((j + c) ^ c + 1) + (x + 1)) := by
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₆ : 6 ≤ exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
    exact (by norm_num : (6 : ℝ) ≤ 2 * 2 * 2).trans
      (mul_le_mul (mul_le_mul h₂ h₂ (by norm_num) (exp_pos _).le) h₂
        (by norm_num) (by positivity))
  have hT₀ : 0 ≤ T := zero_le_one.trans ht
  have hw : 0 ≤ (w + 4) ^ 4 := by positivity
  let y := u + 1 + (w + 4) ^ 4
  let t := ⌈exp y⌉₊
  refine ⟨t, Nat.ceil_pos.mpr (exp_pos _), ?_, ?_, ?_⟩
  · rw [Nat.cast_one, mul_one]
    calc
      _ ≤ exp 1 * exp u * exp ((w + 4) ^ 4) :=
        mul_le_mul (mul_le_mul h₂ hT hT₀ (exp_pos _).le) (Minimax.subgroupBudget_le w)
          (Nat.cast_nonneg _) (by positivity)
      _ = exp y := by rw [← exp_add, ← exp_add, add_comm 1 u]
      _ ≤ (t : ℝ) := Nat.le_ceil _
  · have hy : 0 ≤ y := add_nonneg (add_nonneg hu zero_le_one) hw
    exact (ceil_exp_le_exp_add_one hy).trans (exp_le_exp.mpr (by unfold y; linarith))
  · let z := (w + 4) ^ 4 + ((j + c) ^ c + 1) + (x + 1)
    have hz : 0 ≤ z := by unfold z; positivity
    have hL : (Minimax.subgroupBudget w : ℝ) *
        ((Transport.cap c j : ℝ) * (⌈exp x⌉₊ : ℝ)) ≤ exp z := by
      unfold z
      rw [exp_add, exp_add, mul_assoc (exp _)]
      exact mul_le_mul (Minimax.subgroupBudget_le w)
        (mul_le_mul (Transport.cap_upper c hj) (ceil_exp_le_exp_add_one hx)
          (Nat.cast_nonneg _) (exp_pos _).le) (by positivity) (exp_pos _).le
    push_cast
    calc
      _ ≤ 2 * exp u * (3 * exp z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num))
          (by linarith [one_le_exp hz]) (by positivity) (by positivity)
      _ = 6 * exp u * exp z := by ring
      _ ≤ exp 3 * exp u * exp z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆ (exp_pos _).le)
          (exp_pos _).le
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; unfold z; ring

end Chowla.LocalLift
