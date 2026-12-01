/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.MatchedDeletionCuts
public import Mathlib.Data.List.Flatten

/-! # Match every cut of a contracted periodic word to its original cut -/

@[expose] public section

namespace ART

/-- Deleting whole copies of the SAME period leaves a contiguous deleted
block at a suitable source rotation for every target rotation. No cost
estimate or rank-period hypothesis is part of this literal correspondence. -/
theorem exists_matched_periodic_contraction_cut {α : Type*}
    (P a Q : List α) (k N cut : ℕ) (hN : N ≤ k) :
    ∃ sourceCut : ℕ, ∃ L R : List α,
      (P ++ (List.replicate (k - N) a).flatten ++ Q).rotate cut = L ++ R ∧
        (P ++ (List.replicate k a).flatten ++ Q).rotate sourceCut =
          L ++ (List.replicate N a).flatten ++ R := by
  have hsplit : (List.replicate k a).flatten =
      (List.replicate (k - N) a).flatten ++ (List.replicate N a).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hN]
  simpa only [hsplit, List.append_assoc] using
    exists_matched_cyclic_deletion_cut (P ++ (List.replicate (k - N) a).flatten)
      (List.replicate N a).flatten Q cut

end ART
