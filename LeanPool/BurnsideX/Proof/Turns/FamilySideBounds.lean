/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides

/-! # Exact toggle faces and reserves for processed marked sides -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A marked side at any corner supplies the actual toggle turn. The
processed case uses its proved inverse formula, not symmetry of a closure. -/
theorem RankTurnFamilySideHypotheses.isRankTurn {ι : Type*} [LinearOrder ι]
    {m n r : ℕ} {lengths : ι → ℕ} {words : Finset ι → FreeGroup (Fin m)}
    {familyOcc : Finset ι → ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset ι → ι → FreeGroup (Fin m)} {T : Finset ι} {i : ι}
    {occ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {root : FreeGroup (Fin m)}
    (h : RankTurnFamilySideHypotheses m n r lengths words familyOcc familyRoots T i occ root) :
    IsRankTurn n r (words T) (words (if i ∈ T then T.erase i else insert i T)) := by
  obtain ⟨K, hp⟩ := h.fractional
  exact (isRankTurn_iff n r _ _).mpr
    ⟨h.canonical, occ.1, occ.2.1, occ.2.2, root, K, h.maximal, h.relator, hp, h.output⟩

end BurnsideX.Proof
