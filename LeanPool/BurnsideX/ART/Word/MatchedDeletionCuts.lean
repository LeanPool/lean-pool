/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Rotate

/-! # Match each cut after a literal deletion to an original cyclic cut -/

@[expose] public section

namespace ART

/-- Every target rotation has a source rotation with the SAME removed
block still contiguous. The common left and right words are constructed
from the actual cut; this includes empty words and endpoint cuts. -/
theorem exists_matched_cyclic_deletion_cut {α : Type*}
    (P removed Q : List α) (cut : ℕ) :
    ∃ sourceCut : ℕ, ∃ L R : List α,
      (P ++ Q).rotate cut = L ++ R ∧
        (P ++ removed ++ Q).rotate sourceCut = L ++ removed ++ R := by
  let U := (P ++ Q).take (cut % (P ++ Q).length)
  let V := (P ++ Q).drop (cut % (P ++ Q).length)
  have hcut : P ++ Q = U ++ V := (List.take_append_drop _ _).symm
  have hrotate : (P ++ Q).rotate cut = V ++ U := List.rotate_eq_drop_append_take_mod
  rcases List.append_eq_append_iff.mp hcut with ⟨J, hU, hQ⟩ | ⟨J, hP, hV⟩
  · refine ⟨(P ++ removed ++ J).length, V ++ P, J, ?_, ?_⟩
    · simpa only [hU, List.append_assoc] using hrotate
    · have hsource : P ++ removed ++ Q = (P ++ removed ++ J) ++ V := by
        simp only [hQ, List.append_assoc]
      rw [hsource, List.rotate_append_length_eq]
      simp only [List.append_assoc]
  · refine ⟨U.length, J, Q ++ U, ?_, ?_⟩
    · simpa only [hV, List.append_assoc] using hrotate
    · have hsource : P ++ removed ++ Q = U ++ (J ++ removed ++ Q) := by
        simp only [hP, List.append_assoc]
      rw [hsource, List.rotate_append_length_eq]
      simp only [List.append_assoc]

end ART
