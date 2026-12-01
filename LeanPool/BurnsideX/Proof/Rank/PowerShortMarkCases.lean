/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyCoreGeometry
public import LeanPool.BurnsideX.Proof.Rank.PowerShortMarkPeriod

/-! # Positive-long and short complementary remainders in the short-mark case

The actual proper remainder is fixed before the turn-output case is tested.
Independent periodic descent remains possible in both regimes.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: the raw complement still contains at least fifteen positive periods.
Use the unchanged literal turn output, its periodic shifts and the
threshold-47 cyclic accounting to construct the descent or bounded output. -/
theorem rank_short_greedy_outcome_of_long_positive_remainder (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (hshort : u.length ≤ B.toWord.length)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : n + 15 ≤ k) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  have hprevCore : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨cut, D, hDsource, hposition, hD, hDnon, hprefix, hBD⟩ :=
    exists_rank_short_greedy_period_cut m n hm hn hbound r hprevCore
      B A hB hnon X Y L u R N a J hmark hshort
  obtain ⟨C, hcoreConj, hout⟩ := exists_short_greedy_old_turn_core_of_long_positive_remainder
      m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hshort k b hb hbshort hdecomp hk cut D hDsource hposition hD hDnon
          hprefix
  have hDC := quotient_isConj_of_old_relator_turn_core n r a D C hmark.relator hcoreConj
  exact ⟨C, hBD.trans hDC, hout⟩

/-- Higher: the complement has fewer than fifteen positive periods, or is negative.
Use the actual old two-triangle output, retaining both independent
periodic descent and the source Case 2 bounded fallback of 169. -/
theorem rank_short_greedy_outcome_of_short_complement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B A : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (hshort : u.length ≤ B.toWord.length)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hk : k < n + 15) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  have hprevCore : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨cut, D, hDsource, hposition, hD, hDnon, hprefix, hBD⟩ :=
    exists_rank_short_greedy_period_cut m n hm hn hbound r hprevCore
      B A hB hnon X Y L u R N a J hmark hshort
  obtain ⟨C, hcoreConj, hout⟩ := exists_short_greedy_old_turn_core_of_short_complement
      m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hshort k b hb hbshort hdecomp hk cut D hDsource hposition hD hDnon
          hprefix
  have hDC := quotient_isConj_of_old_relator_turn_core n r a D C hmark.relator hcoreConj
  exact ⟨C, hBD.trans hDC, hout⟩

end BurnsideX.Proof
