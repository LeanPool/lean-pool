/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface

/-! # The actual small-gap configurations in the multiplication proof

The strong separator has exactly the universal meaning in the paper.
All cut words and candidate middle pieces are parameters of proof bundles.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The candidate caps are fifteen-free in the CURRENT rank and the
middle is empty or a literal fraction of a current-rank relator power. -/
structure RankFreePeriodicMiddleHypotheses (m n s : ℕ)
    (F D z E : List (Fin m × Bool)) : Prop where
  word : F = D ++ z ++ E
  left : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
    ¬(List.replicate 15 b.toWord).flatten <:+: D
  right : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
    ¬(List.replicate 15 b.toWord).flatten <:+: E
  periodic : z = [] ∨ ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
    b ^ n ∈ relators n s ∧ z <:+: (List.replicate K b.toWord).flatten

end BurnsideX.Proof
