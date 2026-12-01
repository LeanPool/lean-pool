/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The cyclic greedy cost at threshold forty-seven

The paper's d-prime is the maximum of the actual threshold-47 occurrence
cost over cyclic shifts, separately from certification's threshold-78 cost.
The empty word has one rotation index, so the finite maximum is always
nonempty. Outside n ≥ 16 and s > 0 the cost is extended by zero.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Maximum threshold-47 fractional-occurrence cost over all cyclic
shifts. Outside n ≥ 16 and s > 0 it is extended by zero. -/
noncomputable def rankCyclicOccurrenceCost {m : ℕ} (n s : ℕ) (A : FreeGroup (Fin m)) : ℚ := by
  classical
  exact if h : 16 ≤ n ∧ 0 < s then
    (Finset.range (A.toWord.length + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      (fun k => ∑ p ∈ (finite_maximal_rank_occurrences_at_least n s h.1 h.2
        (FreeGroup.mk (A.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ))
  else 0

/-- The finite maximum and finite-sum meaning of d-prime.
The extra terminal rotation repeats the initial word and makes the indexing
set nonempty, including for the empty word. -/
theorem rankCyclicOccurrenceCost_eq_max {m : ℕ} (n s : ℕ)
    (hn : 16 ≤ n) (hs : 0 < s) (A : FreeGroup (Fin m)) :
    rankCyclicOccurrenceCost n s A =
      (Finset.range (A.toWord.length + 1)).sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        (fun k => ∑ p ∈ (finite_maximal_rank_occurrences_at_least n s hn hs
          (FreeGroup.mk (A.toWord.rotate k)) 47 (by norm_num)).toFinset,
            (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) := by
  classical
  unfold rankCyclicOccurrenceCost
  exact dite_eq_left ⟨hn, hs⟩

end BurnsideX.Proof
