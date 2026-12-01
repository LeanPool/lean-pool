/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicCost
public import Mathlib.Tactic.Linarith

/-! # Finite maximum deductions for the threshold-47 cyclic greedy cost -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A bound on every actual cyclic shift bounds the deferred cyclic cost
through its existing finite-maximum characterization. -/
theorem rankCyclicOccurrenceCost_le_of_rotation_bounds {m : ℕ} (n s : ℕ)
    (hn : 16 ≤ n) (hs : 0 < s) (C : FreeGroup (Fin m)) (bound : ℚ)
    (hrot : ∀ k : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n s hn hs
        (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) ≤ bound) :
    rankCyclicOccurrenceCost n s C ≤ bound := by
  rw [rankCyclicOccurrenceCost_eq_max n s hn hs C]
  exact Finset.sup'_le _ _ (fun k _ => hrot k)

/-- The cost at any actual rotation, including a rotation index outside
the finite indexing range, is bounded by the same cyclic maximum. -/
theorem rotation_occurrence_cost_le_rankCyclicOccurrenceCost {m : ℕ}
    (n s : ℕ) (hn : 16 ≤ n) (hs : 0 < s) (B : FreeGroup (Fin m)) (k : ℕ) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n s hn hs
      (FreeGroup.mk (B.toWord.rotate k)) 47 (by norm_num)).toFinset,
        (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) ≤
      rankCyclicOccurrenceCost n s B := by
  classical
  by_cases hnil : B.toWord = []
  · rw [rankCyclicOccurrenceCost_eq_max n s hn hs B]
    apply Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.succ_pos _))
    simp only [hnil, List.rotate_nil]
    exact le_rfl
  · have hpos : 0 < B.toWord.length := List.length_pos_iff.mpr hnil
    rw [rankCyclicOccurrenceCost_eq_max n s hn hs B]
    apply Finset.le_sup'_of_le _
      (Finset.mem_range.mpr (show k % B.toWord.length < B.toWord.length + 1 by
        have hmod := Nat.mod_lt k hpos
        omega))
    rw [List.rotate_mod]

/-- A direct comparison of paired physical cuts gives cyclic descent.
There is no estimate comparing arbitrary rotations to a fixed base cut.
The source remains the original word B, via its given cyclic rotation D. -/
theorem cyclic_greedy_cost_drop_of_paired_cuts {m : ℕ} (n s : ℕ)
    (hn : 16 ≤ n) (hs : 0 < s) (B C D : FreeGroup (Fin m)) (cut : ℕ)
    (hB : FreeGroup.IsCyclicallyReduced B.toWord)
    (hD : D = FreeGroup.mk (B.toWord.rotate cut))
    (hpaired : ∀ k : ℕ, ∃ j : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n s hn hs
        (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 490) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n s hn hs
        (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ))) :
    rankCyclicOccurrenceCost n s C + ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n s B := by
  have hDword : D.toWord = B.toWord.rotate cut := by
    rw [hD, FreeGroup.toWord_mk, (cyclicallyReduced_rotate B.toWord hB cut).isReduced.reduce_eq]
  have hmax : rankCyclicOccurrenceCost n s C ≤
      rankCyclicOccurrenceCost n s B - ((n : ℚ) - 490) := by
    apply rankCyclicOccurrenceCost_le_of_rotation_bounds n s hn hs C
    intro k
    obtain ⟨j, hlocal⟩ := hpaired k
    have hbefore := rotation_occurrence_cost_le_rankCyclicOccurrenceCost n s hn hs B (cut + j)
    have hmatch : FreeGroup.mk (D.toWord.rotate j) =
        FreeGroup.mk (B.toWord.rotate (cut + j)) := by
      rw [hDword, List.rotate_rotate]
    rw [← hmatch] at hbefore
    exact le_sub_iff_add_le.mpr (hlocal.trans hbefore)
  exact le_sub_iff_add_le.mp hmax

end BurnsideX.Proof
