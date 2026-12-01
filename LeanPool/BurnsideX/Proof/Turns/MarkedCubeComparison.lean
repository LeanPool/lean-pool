/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MarkedEndpointUniqueness
public import Mathlib.Data.Finset.Basic

/-! # Comparing finite turn cubes constructed with different protected cores -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The proof data needed to compare two constructions on the same ordered
labels. All words and marked periods are parameters. Only unprocessed labels
are used, so no choice of protected core or inverse witness enters this record. -/
structure RankMarkedTurnCubeHypotheses {ι : Type*} [LinearOrder ι]
    (m n r : ℕ) (words : Finset ι → FreeGroup (Fin m))
    (occ : Finset ι → ι →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : Finset ι → ι → FreeGroup (Fin m)) : Prop where
  maximal : ∀ T j, j ∉ T →
    IsMaximalRankOccurrence n r (words T) (occ T j).1 (occ T j).2.1 (occ T j).2.2
  relator : ∀ T j, j ∉ T → roots T j ^ n ∈ relators n r
  fractional : ∀ T j, j ∉ T →
    ∃ K : ℕ, (occ T j).2.1 <+: (List.replicate K (roots T j).toWord).flatten
  long : ∀ T j, j ∉ T → 16 * (roots T j).toWord.length ≤ (occ T j).2.1.length
  output : ∀ T i, i ∉ T → words (insert i T) = rankCanonicalForm n (r - 1)
    (FreeGroup.mk (occ T i).1 * (roots T i ^ n)⁻¹ *
      FreeGroup.mk (occ T i).2.1 * FreeGroup.mk (occ T i).2.2)
  before : ∀ T i j, i ∉ T → j ∉ insert i T → j < i → (occ (insert i T) j).1 = (occ T j).1
  after : ∀ T i j, i ∉ T → j ∉ insert i T → i < j → (occ (insert i T) j).2.2 = (occ T j).2.2

/-- Equal initial marked occurrences determine the same whole finite cube
and the same surviving aligned marks. At each face the outside context fixes
the maximal occurrence, even when its two constructions chose different cores. -/
theorem rank_marked_turn_cubes_eq_of_initial_data {ι : Type*} [LinearOrder ι]
    {m n r : ℕ} (hn : 16 ≤ n) (hr : 0 < r)
    {words otherWords : Finset ι → FreeGroup (Fin m)}
    {occ otherOcc : Finset ι → ι →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots otherRoots : Finset ι → ι → FreeGroup (Fin m)}
    (h : RankMarkedTurnCubeHypotheses m n r words occ roots)
    (hother : RankMarkedTurnCubeHypotheses m n r otherWords otherOcc otherRoots)
    (hsource : words ∅ = otherWords ∅)
    (hinitial : ∀ j, occ ∅ j = otherOcc ∅ j ∧ roots ∅ j = otherRoots ∅ j) :
    ∀ T : Finset ι, words T = otherWords T ∧
      ∀ j, j ∉ T → occ T j = otherOcc T j ∧ roots T j = otherRoots T j := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨hsource, fun j _ => hinitial j⟩
  | @insert i T hi ih =>
    have hiData := ih.2 i hi
    have hword : words (insert i T) = otherWords (insert i T) := by
      rw [h.output T i hi, hother.output T i hi, hiData.1, hiData.2]
    refine ⟨hword, ?_⟩
    intro j hj
    have hjT : j ∉ T := fun hjT => hj (Finset.mem_insert_of_mem hjT)
    have hji : j ≠ i := fun heq => hj (Finset.mem_insert.mpr (Or.inl heq))
    have hjData := ih.2 j hjT
    obtain ⟨K, hK⟩ := h.fractional (insert i T) j hj
    obtain ⟨J, hJ⟩ := hother.fractional (insert i T) j hj
    apply maximal_rank_occurrence_data_eq_of_common_context n r hn hr (words (insert i T))
      (occ (insert i T) j) (otherOcc (insert i T) j)
      (roots (insert i T) j) (otherRoots (insert i T) j) K J
      (h.maximal (insert i T) j hj)
      (by simpa only [hword] using hother.maximal (insert i T) j hj)
      (h.relator (insert i T) j hj) (hother.relator (insert i T) j hj)
      hK hJ (h.long (insert i T) j hj)
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact Or.inl ((h.before T i j hi hj hlt).trans
        ((congrArg (fun t => t.1) hjData.1).trans (hother.before T i j hi hj hlt).symm))
    · exact Or.inr ((h.after T i j hi hj hgt).trans
        ((congrArg (fun t => t.2.2) hjData.1).trans (hother.after T i j hi hj hgt).symm))

end BurnsideX.Proof
