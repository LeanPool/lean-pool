/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport

/-! # Positioned maximal occurrences inside an actual shared word window -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual left cut is retained inside a common prefix. -/
theorem IsMaximalRankOccurrence.in_common_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u R common oldTail newTail : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n s A L u R)
    (hA : A.toWord = common ++ oldTail) (hB : B.toWord = common ++ newTail)
    (hinside : L.length + u.length < common.length) :
    ∃ tail : List (Fin m × Bool), common = L ++ u ++ tail ∧ tail ≠ [] ∧
      R = tail ++ oldTail ∧ IsMaximalRankOccurrence n s B L u (tail ++ newTail) := by
  obtain ⟨tail, hne, hcommon, hR, hnew⟩ := exists_maximalRankOccurrence_in_common_prefix
    m n hm hn hbound s hprev A B common oldTail newTail L u R hA hB hmax hinside
  exact ⟨tail, hcommon, hne, hR, hnew⟩

end BurnsideX.Proof
