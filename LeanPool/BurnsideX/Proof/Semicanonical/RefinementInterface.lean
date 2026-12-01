/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface

/-! # The proved invariant for a left-to-right refinement scan

All words and periods are parameters. This Prop structure records proof
obligations only; it defines no new mathematical object or algorithm.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The last retained complement separates the passed bounded prefix from
the remaining bounded literal tail. Its actual two-triangle geometry is
retained so the next turn can be proved to shrink that tail strictly. -/
structure SemicanonicalRefinementHypotheses (m n r : ℕ) (θ κ : ℚ)
    (A : FreeGroup (Fin m)) (P X v Y S M z T : List (Fin m × Bool))
    (a b : FreeGroup (Fin m)) : Prop where
  canonical : A ∈ canonicalWords n (r - 1)
  bounded : ¬HasLargeRankPower n r (κ + 31) A
  word : A.toWord = P ++ X ++ v ++ Y ++ S
  tail_bounded : ¬HasLargeRankPower n r κ (FreeGroup.mk S)
  seed_relator : a ^ n ∈ relators n r
  seed_fractional : ∃ K : ℕ, v <+: (List.replicate K a.toWord).flatten
  seed_long : 16 * a.toWord.length ≤ v.length
  maximal : IsMaximalRankOccurrence n r A M z T
  relator : b ^ n ∈ relators n r
  fractional : ∃ I : ℕ, z <+: (List.replicate I b.toWord).flatten
  long : 47 * b.toWord.length ≤ z.length
  short : (z.length : ℚ) ≤ θ * b.toWord.length
  seed_start : M.length ≤ P.length + X.length
  seed_end : P.length + X.length + v.length ≤ M.length + z.length
  passed : ¬HasLargeRankPower n r (θ + 31) (FreeGroup.mk (M ++ z))
  left_free : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
    ¬(List.replicate 15 d.toWord).flatten <:+: X
  right_free : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
    ¬(List.replicate 15 d.toWord).flatten <:+: Y

end BurnsideX.Proof
