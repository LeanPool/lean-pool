/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyCoreGeometry

/-! # The normalized one-period turn in the long-mark greedy branch -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: apply the source's local normalization/turn analysis after
extracting the whole cyclic period. The SAME original marked window is kept,
and both independent cyclic-cost descent and the bounded fallback remain
possible. The normalized complement retains its 169 bound after truncation.
The cost comparison is with the original period B. -/
theorem exists_rank_fractional_period_greedy_turn (m n : ℕ)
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
    (hlong : B.toWord.length < u.length)
    (k : ℕ) (D : FreeGroup (Fin m)) (hDsource : D = FreeGroup.mk (B.toWord.rotate k))
    (hD : IsCyclicallyCanonical n r D)
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hperiod : D.toWord <+: (List.replicate J a.toWord).flatten)
    (hlarge : ((n : ℚ) - 139) * (a.toWord.length : ℚ) < (D.toWord.length : ℚ)) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) D)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  obtain ⟨C, hcoreConj, hout⟩ := exists_fractional_greedy_old_turn_core
    m n hm hn hbound r hr triangles hprev hcore B A hB hnon
      X Y L u R N a J hmark hlong k D hDsource hD hDnon hperiod hlarge
  exact ⟨C, quotient_isConj_of_old_relator_turn_core n r a D C hmark.relator hcoreConj, hout⟩

end BurnsideX.Proof
