/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Endpoint bounds for the hook estimate

The successive ratios of the exponential divided by a falling factorial
increase with the order. On either side of a fixed order this gives
monotonicity in at least one direction, proving the endpoint bound.
-/

public section

namespace LiebAll.Cycles

open Real

/-- The exponential hook bound divided by the falling factorial for support size l. -/
@[expose] noncomputable def hookCost (a : ℝ) (l n : ℕ) :=
  exp (a*n) / (n.descFactorial l : ℝ)

private noncomputable def ratio (a : ℝ) (l n : ℕ) :=
  exp a * (((n:ℝ) + 1 - l) / (n + 1 : ℝ))

private theorem ratio_mono (a : ℝ) (l : ℕ) : Monotone (ratio a l) := by
  intro n m h
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (n : ℝ) ≤ m := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg l : (0:ℝ) ≤ l)]

private theorem cost_step (a : ℝ) {l n : ℕ} (hl : l ≤ n) :
    hookCost a l (n+1) = hookCost a l n * ratio a l n := by
  have h : (((n:ℝ) + 1 - l) * (n+1).descFactorial l) =
      ((n:ℝ) + 1) * n.descFactorial l := by
    have h' := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_descFactorial n l)
    simpa only [Nat.cast_mul, Nat.cast_sub (hl.trans (Nat.le_succ n)),
      Nat.cast_succ, Nat.cast_add, Nat.cast_one] using h'
  have hn : (0:ℝ) < n.descFactorial l := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hl)
  have hn' : (0:ℝ) < (n+1).descFactorial l :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hl.trans (Nat.le_succ n)))
  unfold hookCost ratio
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
  field_simp
  linarith only [h]

theorem hookCost_le_endpoints (a : ℝ) {l lo n hi : ℕ}
    (hl : l ≤ lo) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    hookCost a l n ≤ max (hookCost a l lo) (hookCost a l hi) := by
  have hnonneg (k : ℕ) : 0 ≤ hookCost a l k := div_nonneg (exp_pos _).le (Nat.cast_nonneg _)
  rcases le_total 1 (ratio a l n) with hr | hr
  · apply le_max_of_le_right
    induction hi, hhi using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      rw [cost_step a ((hl.trans hlo).trans hm)]
      exact ih.trans (le_mul_of_one_le_right (hnonneg m) (hr.trans (ratio_mono a l hm)))
  · apply le_max_of_le_left
    induction hlo using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ m hm ih =>
      apply (ih (hl.trans (Nat.le_succ m))).trans
      rw [cost_step a hl]
      exact mul_le_of_le_one_right (hnonneg m) ((ratio_mono a l hm.le).trans hr)

end LiebAll.Cycles
