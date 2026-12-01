/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyPeriodicCore

/-! # An actual old-rank periodic family of a normalized current-relator turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The earlier rank supplies a literal periodic family of the normalized
turn. Nonvanishing is first transferred through the current quotient, where
the inserted relator is trivial. No current periodicity field is invoked. -/
theorem exists_rank_periodic_family_of_normalized_relator_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankHypotheses m n r triangles)
    (a D U : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n (r + 1))
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D)) :
    ∃ C : FreeGroup (Fin m), ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      (∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord) ∧
      IsCyclicallyCanonical n r C ∧
        C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) := by
  let f := QuotientGroup.mk'
    (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hquot : f U = f ((a ^ n)⁻¹ * D) := by
    rw [hU]
    exact rankCanonicalForm_preserves_coset hprev.toRankCoreHypotheses _
  have hrawU : IsConj (f ((a ^ n)⁻¹ * D)) (f U) := by rw [hquot]
  have hDU := quotient_isConj_of_old_relator_turn_core n r a D U ha hrawU
  have hUnon : U ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    fun h => hDnon (pow_mem_of_quotient_isConj _ D U n hDU h)
  have hUnonOld : U ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
    fun h => hUnon (rankNormalClosure_mono (Nat.le_succ r) h)
  obtain ⟨K, M₀, W, Z, C, hfamily, _hconj⟩ := hprev.powers U hUnonOld
  have hC := rank_greedy_periodic_core_canonical_and_nonvanishing m n hm hn hbound r
    hprev.toRankCoreHypotheses a D U C ha hDnon hU ⟨K, M₀, W, Z, hfamily⟩
  exact ⟨C, K, M₀, W, Z, hfamily, hC⟩

end BurnsideX.Proof
