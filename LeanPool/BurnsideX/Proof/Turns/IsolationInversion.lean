/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.IsolationInterface
public import LeanPool.BurnsideX.Proof.Turns.Inversion

/-! # Reflection of an actual isolating gap -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Whole-word inversion reverses two isolated positioned occurrences and
inverts the actual 15-power in their intervening gap. -/
theorem IsRankIsolatedToRight.inv (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)}
    {x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (h : IsRankIsolatedToRight n r A x y) :
    IsRankIsolatedToRight n r A⁻¹
      (FreeGroup.invRev y.2.2, FreeGroup.invRev y.2.1, FreeGroup.invRev y.1)
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1) := by
  obtain ⟨hx, hy, M, d, hd, hL, hR, hgap⟩ := (isRankIsolatedToRight_iff n r A x y).mp h
  have hdInv : d⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (d ^ n) hd
  apply (isRankIsolatedToRight_iff n r A⁻¹ _ _).mpr
  refine ⟨hy.inv m n hm hn hbound r hprev, hx.inv m n hm hn hbound r hprev,
    FreeGroup.invRev M, d⁻¹, hdInv, ?_, ?_, ?_⟩
  · simpa only [FreeGroup.invRev_append, List.append_assoc] using congrArg FreeGroup.invRev hR
  · simpa only [FreeGroup.invRev_append, List.append_assoc] using congrArg FreeGroup.invRev hL
  · simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isInfix hgap

end BurnsideX.Proof
