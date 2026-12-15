/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyMarkInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicCost

/-! # Actual protected cores and paired-cut finite cost estimates -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- One fixed candidate core C and its actual old-rank periodic family.
The finite threshold-47 estimate matches actual target and source cuts;
old-quotient conjugacy, cyclic canonicality and d-prime descent are deductions,
not fields. All candidate mathematical objects are parameters. -/
structure RankGreedyProtectedCoreHypotheses (m n r : ℕ) (hn : 16 ≤ n)
    (U C D : FreeGroup (Fin m)) : Prop where
  periodic : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
    ∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
      W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord
  paired_splicing : ∀ k : ℕ, ∃ j : ℕ,
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) hn
      (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
        (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)) + ((n : ℚ) - 490) ≤
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) hn
      (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
        (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ))

end BurnsideX.Proof
