/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MaximalSeam

/-!
# Left inverse-period caps at maximal occurrences

Maximality belongs to the original occurrence. It prevents cancellation with
an arbitrarily long inverse-period cap; no maximality of an auxiliary cap is
assumed, and the original occurrence is allowed to be empty.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The context before a maximal occurrence beginning in period a can be
followed by any number of inverse a-periods without free cancellation. -/
theorem IsMaximalRankOccurrence.isReduced_left_inverse_cap
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n j A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) (N : ℕ) :
    FreeGroup.IsReduced (L ++ (List.replicate N a⁻¹.toWord).flatten) := by
  have hj := ((isMaximalRankOccurrence_iff n j A L u R).mp hmax).1
  have hacyc := (root_properties_of_pow_mem_relators n j (by omega) hj a ha).2
  have hperiod : (List.replicate N a.toWord).flatten ++ u <:+:
      (List.replicate (N + K) a.toWord).flatten := by
    rw [List.replicate_add, List.flatten_append]
    exact ((List.prefix_append_right_inj _).mpr hu).isInfix
  have hmax' : IsMaximalRankOccurrence n j A (FreeGroup.invRev (FreeGroup.invRev L)) u R := by
    simpa only [FreeGroup.invRev_invRev] using hmax
  have hred := IsMaximalRankOccurrence.isReduced_append_of_periodic_left_context
    m n hm hn hbound j hprev A (FreeGroup.invRev L) u R
      (List.replicate N a.toWord).flatten hmax' a ha (N + K) hperiod
        (hacyc.flatten_replicate N).isReduced
  have hinv : FreeGroup.IsReduced (FreeGroup.invRev
      ((List.replicate N a.toWord).flatten ++ FreeGroup.invRev L)) := by
    apply FreeGroup.isReduced_iff_reduce_eq.mpr
    rw [FreeGroup.reduce_invRev, hred.reduce_eq]
  simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev,
    invRev_flatten_replicate, FreeGroup.toWord_inv] using hinv

end BurnsideX.Proof
