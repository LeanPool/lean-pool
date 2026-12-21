/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! # A product comparison on two uniform meshes

Repeating each entry of the first product as many times as there are
entries in the second gives a common refinement. Only pairs of
intervals meeting in the refinement need be compared. In applications
we use increasing upper bounds evaluated at right endpoints.
-/

public section

namespace LiebAll.Cycles.Mesh

open Finset

variable {l r : ℕ}

theorem repeat_prod (f : ℕ → ℝ) (l : ℕ) (hr : 0 < r) :
    (∏ i ∈ range l, f i)^r = ∏ k ∈ range (l*r), f (k/r) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, mul_pow, ih, Nat.succ_mul, prod_range_add]
    congr 1
    rw [← card_range r, ← prod_const, card_range]
    apply prod_congr rfl
    intro i hi
    rw [Nat.mul_comm l r, Nat.mul_add_div hr, Nat.div_eq_of_lt (mem_range.mp hi), Nat.add_zero]

theorem compare (f g : ℕ → ℝ) (hr : 0 < r) (hf : ∀ i < l, 0 ≤ f i)
    (h : ∀ i < l, ∀ j < r, i * r < (j + 1) * l → f i ≤ g j) :
    (∏ i ∈ range l, f i)^r ≤ (∏ j ∈ range r, g j)^l := by
  rcases Nat.eq_zero_or_pos l with h₀ | hl
  · simp [h₀]
  rw [repeat_prod f l hr, repeat_prod g r hl, Nat.mul_comm r l]
  apply prod_le_prod₀
  · intro k hk
    apply hf
    exact (Nat.div_lt_iff_lt_mul hr).mpr (mem_range.mp hk)
  intro k hk
  have hk' := mem_range.mp hk
  have h₁ := (Nat.div_lt_iff_lt_mul hr).mpr hk'
  rw [Nat.mul_comm] at hk'
  have h₂ := (Nat.div_lt_iff_lt_mul hl).mpr hk'
  exact h _ h₁ _ h₂ ((Nat.div_mul_le_self k r).trans_lt
    ((Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (k/l))))

/-- Distances measured from right endpoints also give lower bounds
for products of decreasing factors. -/
theorem compare_lower (f g : ℕ → ℝ) (hr : 0 < r) (hg : ∀ j < r, 0 ≤ g j)
    (h : ∀ i < l, ∀ j < r, i * r < (j + 1) * l → g j ≤ f i) :
    (∏ j ∈ range r, g j)^l ≤ (∏ i ∈ range l, f i)^r := by
  rcases Nat.eq_zero_or_pos l with h₀ | hl
  · simp [h₀]
  rw [repeat_prod f l hr, repeat_prod g r hl, Nat.mul_comm r l]
  apply prod_le_prod₀
  · intro k hk
    apply hg
    rw [Nat.div_lt_iff_lt_mul hl, Nat.mul_comm]
    exact mem_range.mp hk
  intro k hk
  have hk' := mem_range.mp hk
  have h₁ := (Nat.div_lt_iff_lt_mul hr).mpr hk'
  rw [Nat.mul_comm] at hk'
  have h₂ := (Nat.div_lt_iff_lt_mul hl).mpr hk'
  exact h _ h₁ _ h₂ ((Nat.div_mul_le_self k r).trans_lt
    ((Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (k/l))))

end LiebAll.Cycles.Mesh
