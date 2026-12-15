/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorHalfNormalization

/-! # The uniform terminal estimate for an old-normalized relator half -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: the terminal half-fragment estimate, uniformly for every literal
fragment of every earlier/current relator. The same statement applied to raw
prefixes supplies their bounds separately. Earlier relators require the
cross-rank persistence argument; current ones require the actual old caps. -/
theorem not_hasLargeRankPower_normalized_relator_half (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (i : ℕ) (hi : i ≤ s) (R : FreeGroup (Fin m)) (hR : R ∈ relators n i) (hne : R ≠ 1)
    (U : FreeGroup (Fin m)) (hU : U.toWord <:+: R.toWord)
    (hhalf : 2 * U.toWord.length ≤ R.toWord.length + 1) :
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) U) := by
  by_cases hi0 : i = 0
  · subst i
    have hRone : R = 1 := by simpa only [relators_zero, Set.mem_singleton_iff] using hR
    exact False.elim (hne hRone)
  by_cases his : i = s
  · subst i
    exact not_hasLargeRankPower_old_normalized_current_relator_half
      m n hm hn hbound s hs triangles hprev R U hR hU hhalf
  · have hsmall := not_hasLargeRankPower_normalized_earlier_relator_half
      m n hm hn hbound s hs triangles hprev i (by omega) (by omega)
      R U hR hne hU hhalf
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    exact fun h => hsmall (h.mono_threshold (by linarith only [hnQ]))

end BurnsideX.Proof
