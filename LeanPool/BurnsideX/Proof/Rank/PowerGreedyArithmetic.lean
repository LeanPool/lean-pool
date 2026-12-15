/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicCost
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith

/-! # The existing floor transform of the deferred cyclic cost -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Nonnegativity follows from the deferred finite maximum formula, without
implementing the paper's cost. -/
theorem rankCyclicOccurrenceCost_nonneg {m : ℕ} (n s : ℕ) (hn : 16 ≤ n) (hs : 0 < s)
    (B : FreeGroup (Fin m)) : 0 ≤ rankCyclicOccurrenceCost n s B := by
  classical
  rw [rankCyclicOccurrenceCost_eq_max n s hn hs B]
  apply Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.succ_pos _))
  exact Finset.sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The supplied uniform rational margin of at least one gives strict
descent of its natural floor. -/
theorem cyclic_cost_floor_lt_of_margin {m : ℕ} (n s : ℕ) (hn : 491 ≤ n) (hs : 0 < s)
    (B C : FreeGroup (Fin m))
    (hdrop : rankCyclicOccurrenceCost n s C + ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n s B) :
    ⌊rankCyclicOccurrenceCost n s C⌋₊ < ⌊rankCyclicOccurrenceCost n s B⌋₊ := by
  have hnQ : (491 : ℚ) ≤ n :=
    Nat.cast_le.mpr ((Nat.le_add_right 491 0).trans hn)
  have hunit : (1 : ℚ) ≤ (n : ℚ) - 490 := by
    apply le_sub_iff_add_le.mpr
    rw [show (1 : ℚ) + 490 = 491 from (Nat.cast_add 1 490).symm]
    exact hnQ
  have hfloor := Nat.floor_mono ((add_le_add_right hunit (rankCyclicOccurrenceCost n s C)).trans
      hdrop)
  rw [Nat.floor_add_one (rankCyclicOccurrenceCost_nonneg n s
    ((Nat.le_add_right 16 475).trans hn) hs C)] at hfloor
  exact hfloor

/-- The periodic fallback obtained from a 169-bound fits the next greedy move. -/
theorem periodic_fallback_le_greedy_threshold (n : ℕ) (hn : 491 ≤ n) :
    (353 : ℚ) ≤ (n : ℚ) - 138 := by
  apply le_sub_iff_add_le.mpr
  have hsum : (353 : ℚ) + 138 = ((353 + 138 : ℕ) : ℚ) :=
    (Nat.cast_add 353 138).symm
  rw [hsum]
  exact Nat.cast_le.mpr hn

end BurnsideX.Proof
