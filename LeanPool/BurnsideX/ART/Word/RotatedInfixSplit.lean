/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.RotationPowers

/-! # Place the SAME literal factor at the beginning of a cyclic cut -/

@[expose] public section

namespace ART

theorem exists_rotated_infix_split {m : ℕ} (R U : FreeGroup (Fin m))
    (hcyc : FreeGroup.IsCyclicallyReduced R.toWord) (hU : U.toWord <:+: R.toWord) :
    ∃ k : ℕ, ∃ V : FreeGroup (Fin m),
      (FreeGroup.mk (R.toWord.rotate k)).toWord = U.toWord ++ V.toWord := by
  obtain ⟨X, Y, hword⟩ := hU
  have hrot : R.toWord.rotate X.length = U.toWord ++ (Y ++ X) := by
    rw [← hword, List.append_assoc, List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have hred : FreeGroup.IsReduced (U.toWord ++ (Y ++ X)) := by
    rw [← hrot]
    exact (cyclicallyReduced_rotate R.toWord hcyc X.length).isReduced
  have hredV : FreeGroup.IsReduced (Y ++ X) := hred.right_of_append
  refine ⟨X.length, FreeGroup.mk (Y ++ X), ?_⟩
  rw [FreeGroup.toWord_mk,
    (cyclicallyReduced_rotate R.toWord hcyc X.length).isReduced.reduce_eq, hrot,
    FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hredV]

end ART
