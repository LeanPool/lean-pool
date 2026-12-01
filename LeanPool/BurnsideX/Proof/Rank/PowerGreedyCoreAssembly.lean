/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyProtectedCoreInterface
public import LeanPool.BurnsideX.Proof.Rank.PowerCyclicCostBounds
public import LeanPool.BurnsideX.Proof.Rank.PowerPeriodExtraction
public import LeanPool.BurnsideX.Proof.Rank.PowerTurnConjugacy

/-! # Old-quotient cores from one normalized turn and its geometric alternatives -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Normalize the SAME raw turn in the old quotient. A protected periodic
family supplies its old-quotient conjugacy and cyclic canonicality; the
paired-cut finite comparison gives cyclic descent. Otherwise use the actual
normalized word with its geometric free-core or bounded fallback. -/
theorem exists_old_greedy_core_of_local_geometry (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : RankCoreHypotheses m n r triangles)
    (B D a : FreeGroup (Fin m)) (cut : ℕ) (U : FreeGroup (Fin m))
    (hBcyc : FreeGroup.IsCyclicallyReduced B.toWord)
    (hDsource : D = FreeGroup.mk (B.toWord.rotate cut))
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (ha : a ^ n ∈ relators n (r + 1))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D)) (fallback : ℚ)
    (hgeometry :
      (∃ C : FreeGroup (Fin m),
        RankGreedyProtectedCoreHypotheses m n r (by omega) U C D) ∨
      ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
          ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically U.toWord) ∨
        ¬HasLargeRankPower n (r + 1) fallback U)) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) ((a ^ n)⁻¹ * D))
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) fallback C))) := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hUcan : U ∈ canonicalWords n r := by
    rw [hU]
    exact rankCanonicalForm_mem hprev _
  have hquot : f U = f ((a ^ n)⁻¹ * D) := by
    rw [hU]
    exact rankCanonicalForm_preserves_coset hprev _
  have hrawU : IsConj (f ((a ^ n)⁻¹ * D)) (f U) := by
    rw [hquot]
  rcases hgeometry with ⟨C, hprotected⟩ | hfallback
  · have hDU := quotient_isConj_of_old_relator_turn_core n r a D U ha hrawU
    have hUnon : U ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) := by
      intro hvanish
      exact hDnon (pow_mem_of_quotient_isConj _ D U n hDU
        (rankNormalClosure_mono (Nat.le_succ r) hvanish))
    have hUC := rank_periodic_description_isConj m n hm hn hbound r hprev U C hprotected.periodic
    have hCnon : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
      fun hvanish => hUnon (pow_mem_of_quotient_isConj _ U C n hUC hvanish)
    have hCcyc := cyclically_canonical_of_eventual_rank_power_shape m n r triangles
      hprev U C hprotected.periodic hCnon
    have hdrop := cyclic_greedy_cost_drop_of_paired_cuts n (r + 1) (by omega) (by omega)
      B C D cut hBcyc hDsource hprotected.paired_splicing
    exact ⟨C, hrawU.trans hUC, Or.inl ⟨hCcyc, hdrop⟩⟩
  · exact ⟨U, hrawU, Or.inr ⟨hUcan, hfallback⟩⟩

end BurnsideX.Proof
