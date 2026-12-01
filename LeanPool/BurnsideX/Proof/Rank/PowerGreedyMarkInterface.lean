/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorInterface
public import LeanPool.BurnsideX.Proof.Turns.Interface

/-! # The positioned oversized greedy mark, with all words as parameters -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Structural proof data for one chosen oversized mark in an actual long
canonical periodic window. All periods, words and cuts are parameters. -/
structure RankGreedyPeriodicMarkHypotheses {m : ℕ} (n r : ℕ)
    (B A : FreeGroup (Fin m)) (X Y L u R : List (Fin m × Bool))
    (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ) : Prop where
  canonical : A ∈ canonicalWords n r
  word : A.toWord = X ++ (List.replicate N B.toWord).flatten ++ Y
  periods : 15 ≤ N
  maximal : IsMaximalRankOccurrence n (r + 1) A L u R
  relator : a ^ n ∈ relators n (r + 1)
  fractional : u <+: (List.replicate J a.toWord).flatten
  large : ((n : ℚ) - 138) * (a.toWord.length : ℚ) < (u.length : ℚ)
  second_start : X.length + B.toWord.length ≤ L.length ∧
    L.length < X.length + 2 * B.toWord.length
  interior_end : L.length + u.length < X.length + N * B.toWord.length
  three_periods : u.length ≤ 3 * B.toWord.length

end BurnsideX.Proof
