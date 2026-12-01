/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MarkedCubeComparison

/-! # The exact old-quotient left action of a marked turn cube

Only actual unprocessed marks and their normalized turn equations are used.
Equal actual prefixes and aligned roots give the same action on possibly
different source words. No equality of the sources is assumed.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Read the actual normalized turn as multiplication by its conjugated
relator in the preceding quotient. -/
theorem RankMarkedTurnCubeHypotheses.left_action_at_insert
    {ι : Type*} [LinearOrder ι] {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n (r - 1) triangles)
    {words : Finset ι → FreeGroup (Fin m)}
    {occ : Finset ι → ι →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : Finset ι → ι → FreeGroup (Fin m)}
    (h : RankMarkedTurnCubeHypotheses m n r words occ roots)
    (T : Finset ι) (i : ι) (hi : i ∉ T) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
    f (words (insert i T)) =
      f (FreeGroup.mk (occ T i).1 * (roots T i ^ n)⁻¹ * (FreeGroup.mk (occ T i).1)⁻¹) *
        f (words T) := by
  have hWord := ((isMaximalRankOccurrence_iff n r (words T) _ _ _).mp (h.maximal T i hi)).2.1
  have hSource : words T = FreeGroup.mk (occ T i).1 * FreeGroup.mk (occ T i).2.1 *
      FreeGroup.mk (occ T i).2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hWord
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
  change f (words (insert i T)) = _
  rw [h.output T i hi]
  calc
    f (rankCanonicalForm n (r - 1) (FreeGroup.mk (occ T i).1 * (roots T i ^ n)⁻¹ *
        FreeGroup.mk (occ T i).2.1 * FreeGroup.mk (occ T i).2.2)) =
      f (FreeGroup.mk (occ T i).1 * (roots T i ^ n)⁻¹ *
        FreeGroup.mk (occ T i).2.1 * FreeGroup.mk (occ T i).2.2) :=
      rankCanonicalForm_preserves_coset hCore _
    _ = _ := by
      rw [hSource, ← map_mul]
      simp only [mul_assoc, inv_mul_cancel_left]
      rfl

/-- The actual corresponding turn cubes have the same total LEFT action
relative to their own source, even when those sources differ. -/
theorem rank_marked_turn_cube_relative_left_action_eq
    {ι : Type*} [LinearOrder ι] {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n (r - 1) triangles)
    {words otherWords : Finset ι → FreeGroup (Fin m)}
    {occ otherOcc : Finset ι → ι →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots otherRoots : Finset ι → ι → FreeGroup (Fin m)}
    (h : RankMarkedTurnCubeHypotheses m n r words occ roots)
    (hOther : RankMarkedTurnCubeHypotheses m n r otherWords otherOcc otherRoots)
    (hMarks : ∀ T i, i ∉ T → (occ T i).1 = (otherOcc T i).1 ∧ roots T i = otherRoots T i) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
    ∀ T : Finset ι, f (words T) * (f (words ∅))⁻¹ =
      f (otherWords T) * (f (otherWords ∅))⁻¹ := by
  classical
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
  change ∀ T : Finset ι, f (words T) * (f (words ∅))⁻¹ =
    f (otherWords T) * (f (otherWords ∅))⁻¹
  intro T
  induction T using Finset.induction_on with
  | empty => simp only [mul_inv_cancel]
  | @insert i T hi ih =>
    have hOld := h.left_action_at_insert hCore T i hi
    have hNew := hOther.left_action_at_insert hCore T i hi
    change f (words (insert i T)) = _ at hOld
    change f (otherWords (insert i T)) = _ at hNew
    rw [hOld, hNew, (hMarks T i hi).1, (hMarks T i hi).2]
    simpa only [mul_assoc] using congrArg
      (fun x => f (FreeGroup.mk (otherOcc T i).1 * (otherRoots T i ^ n)⁻¹ *
        (FreeGroup.mk (otherOcc T i).1)⁻¹) * x) ih

end BurnsideX.Proof
