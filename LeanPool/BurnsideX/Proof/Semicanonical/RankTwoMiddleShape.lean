/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Basic

/-! # Literal rank-two middle shapes retained through preparation

All words are parameters. The fields are simultaneous proof properties,
not an implementation of a word, a normalization or a preparation algorithm.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At rank two the correcting pieces have at most two constant runs;
the middle is empty or a genuine current-rank fractional power. -/
structure RankTwoMiddleShapeHypotheses (m n : ℕ) (Q : FreeGroup (Fin m))
    (D z E : List (Fin m × Bool)) : Prop where
  word : Q.toWord = D ++ z ++ E
  left : ∃ c d : Fin m × Bool, ∃ K L : ℕ,
    D = List.replicate K c ++ List.replicate L d
  right : ∃ c d : Fin m × Bool, ∃ K L : ℕ,
    E = List.replicate K c ++ List.replicate L d
  periodic : z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
    b ^ n ∈ relators n 2 ∧ z <+: (List.replicate K b.toWord).flatten

/-- A two-run old output initializes the rank-two middle with empty
fractional and right pieces. -/
theorem exists_rankTwo_middle_shape_of_two_runs {m n : ℕ} (Q : FreeGroup (Fin m))
    (hQ : ∃ c d : Fin m × Bool, ∃ K L : ℕ,
      Q.toWord = List.replicate K c ++ List.replicate L d) :
    ∃ D z E, RankTwoMiddleShapeHypotheses m n Q D z E := by
  obtain ⟨c, d, K, L, hword⟩ := hQ
  refine ⟨Q.toWord, [], [], ?_⟩
  exact ⟨by simp only [List.append_nil], ⟨c, d, K, L, hword⟩,
    ⟨c, c, 0, 0, rfl⟩, Or.inl rfl⟩

end BurnsideX.Proof
