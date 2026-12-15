/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.IsolationInterface
public import LeanPool.BurnsideX.Proof.Turns.StabilityBounds
public import Mathlib.Data.Finset.Basic

/-! # Proof invariant for a finite family of unturned marked occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section Consequences

variable {ι : Type*} [LinearOrder ι] {m n r : ℕ} {E : ι → ι → Prop} [DecidableRel E]
  {S : Finset ι} {lengths : ι → ℕ} {cores : ι → List (Fin m × Bool)}
  {coreRoots : ι → FreeGroup (Fin m)} {A : FreeGroup (Fin m)}
  {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
  (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)

include h

theorem RankTurnFamilyHypotheses.degree_pos_of_adj {i j : ι} (hi : i ∈ S) (hij : E i j) :
    0 < (S.filter (E j)).card :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h.symmetric i j hij⟩⟩

theorem RankTurnFamilyHypotheses.sixteen_periods {j : ι} (hj : j ∈ S) :
    16 * (roots j).toWord.length ≤ (occ j).2.1.length := by
  rw [h.period_length j hj]
  exact (Nat.mul_le_mul_right (lengths j) (by omega : 16 ≤ 16 + 31 * (S.filter (E j)).card)).trans
      (h.lower j hj)

theorem RankTurnFamilyHypotheses.fortyseven_periods_of_adj {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : E i j) :
    47 * (roots j).toWord.length ≤ (occ j).2.1.length := by
  have hdegree := h.degree_pos_of_adj hi hij
  rw [h.period_length j hj]
  exact (Nat.mul_le_mul_right (lengths j) (by omega : 47 ≤ 16 + 31 * (S.filter (E j)).card)).trans
      (h.lower j hj)

theorem RankTurnFamilyHypotheses.upper_le_n_sub_fortysix {j : ι} (hj : j ∈ S) :
    (occ j).2.1.length ≤ (n - 46) * (roots j).toWord.length := by
  rw [h.period_length j hj]
  exact (h.upper j hj).trans (Nat.mul_le_mul_right (lengths j)
    (Nat.sub_le_sub_left ((Nat.le_add_right 46 14).trans
      (Nat.le_add_right 60 (31 * (S.filter (E j)).card))) n))

/-- The required bounds after deleting an interacting label follow from
the proved thirty-one-period change estimate and the exact finite count. -/
theorem RankTurnFamilyHypotheses.bounds_after_adjacent_step (hn : 491 ≤ n) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : E i j) (v : List (Fin m × Bool))
    (hchange : (occ j).2.1.length < v.length + 31 * lengths j)
    (hchange' : v.length < (occ j).2.1.length + 31 * lengths j) :
    (16 + 31 * ((S.erase i).filter (E j)).card) * lengths j ≤ v.length ∧
      v.length ≤ (n - (60 + 31 * ((S.erase i).filter (E j)).card)) * lengths j := by
  have hmem : i ∈ S.filter (E j) := Finset.mem_filter.mpr ⟨hi, h.symmetric i j hij⟩
  rw [Finset.filter_erase, Finset.card_erase_of_mem hmem]
  exact rank_turn_stability_bounds_after_neighbour n (S.filter (E j)).card (lengths j)
    (occ j).2.1.length v.length hn (h.degree_pos_of_adj hi hij) (h.degree_bound j hj)
    (h.lower j hj) (h.upper j hj) hchange hchange'

end Consequences

end BurnsideX.Proof
