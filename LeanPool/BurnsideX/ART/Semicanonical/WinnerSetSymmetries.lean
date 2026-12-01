/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Inverse
public import Mathlib.Data.Finset.Basic

/-! # Literal symmetries of the six-word winner comparison sets

Whole-word inversion reverses both marked endpoints and their orientations.
Each comparison set is unchanged. Exchanging a side with its complement
instead exchanges the two comparison sets.
-/

@[expose] public section

namespace ART

/-- Inverting the ambient word leaves the first six-word set unchanged. -/
theorem winner_left_word_set_inv {α : Type*} [DecidableEq α]
    (u c d : List (α × Bool)) :
    ({FreeGroup.invRev u, FreeGroup.invRev (FreeGroup.invRev u),
      FreeGroup.invRev d ++ FreeGroup.invRev u,
      FreeGroup.invRev u ++ FreeGroup.invRev c,
      FreeGroup.invRev (FreeGroup.invRev u) ++ FreeGroup.invRev (FreeGroup.invRev d),
      FreeGroup.invRev (FreeGroup.invRev c) ++ FreeGroup.invRev (FreeGroup.invRev u)} :
      Finset (List (α × Bool))) =
    {u, FreeGroup.invRev u, c ++ u, u ++ d,
      FreeGroup.invRev u ++ FreeGroup.invRev c,
      FreeGroup.invRev d ++ FreeGroup.invRev u} := by
  ext x
  simp only [FreeGroup.invRev_invRev, Finset.mem_insert, Finset.mem_singleton,
    or_assoc, or_left_comm, or_comm]

/-- Inverting the ambient word also leaves the second six-word set unchanged. -/
theorem winner_right_word_set_inv {α : Type*} [DecidableEq α]
    (v c d : List (α × Bool)) :
    ({FreeGroup.invRev v, FreeGroup.invRev (FreeGroup.invRev v),
      FreeGroup.invRev (FreeGroup.invRev d) ++ FreeGroup.invRev v,
      FreeGroup.invRev v ++ FreeGroup.invRev (FreeGroup.invRev c),
      FreeGroup.invRev (FreeGroup.invRev v) ++ FreeGroup.invRev d,
      FreeGroup.invRev c ++ FreeGroup.invRev (FreeGroup.invRev v)} : Finset (List (α × Bool))) =
    {v, FreeGroup.invRev v, FreeGroup.invRev c ++ v, v ++ FreeGroup.invRev d,
      FreeGroup.invRev v ++ c, d ++ FreeGroup.invRev v} := by
  ext x
  simp only [FreeGroup.invRev_invRev, Finset.mem_insert, Finset.mem_singleton,
    or_assoc, or_left_comm, or_comm]

end ART
