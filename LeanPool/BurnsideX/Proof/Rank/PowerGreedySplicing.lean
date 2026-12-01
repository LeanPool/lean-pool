/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyProtectedCoreInterface

/-! # Actual paired-cut estimates in the periodic splicing construction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual old periodic family and its matched physical-cut estimates.
The construction is still Higher in the three local greedy cases. In
particular no unrestricted rotation bound is assumed. -/
structure RankGreedySplicingHypotheses (m n r : ℕ) (hn : 16 ≤ n)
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

/-- Expose the same proved periodic family and finite paired-cut packet
at the protected-core interface; no new geometric law is added. -/
theorem RankGreedySplicingHypotheses.to_protected_core {m n r : ℕ} {hn : 16 ≤ n}
    {U C D : FreeGroup (Fin m)} (h : RankGreedySplicingHypotheses m n r hn U C D) :
    RankGreedyProtectedCoreHypotheses m n r hn U C D :=
  ⟨h.periodic, h.paired_splicing⟩

end BurnsideX.Proof
