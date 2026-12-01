/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerPeriodExtraction
public import LeanPool.BurnsideX.Proof.Rank.PowerTurnConjugacy

/-! # Nonvanishing of the actual old-rank core of a current relator turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- One actual eventual periodic description identifies its core up to
old-quotient conjugacy. The inserted relator dies in the CURRENT quotient,
so the core retains nonvanishing there as well as old cyclic canonicality.
The latter does not by itself exclude a current-rank relator power. -/
theorem rank_greedy_periodic_core_canonical_and_nonvanishing (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (a D U C : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n (r + 1))
    (hDnon : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hU : U = rankCanonicalForm n r ((a ^ n)⁻¹ * D))
    (hperiodic : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord) :
    IsCyclicallyCanonical n r C ∧
      C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hquot : f U = f ((a ^ n)⁻¹ * D) := by
    rw [hU]
    exact rankCanonicalForm_preserves_coset hprev _
  have hrawU : IsConj (f ((a ^ n)⁻¹ * D)) (f U) := by rw [hquot]
  have hUC := rank_periodic_description_isConj m n hm hn hbound r hprev U C hperiodic
  have hDC := quotient_isConj_of_old_relator_turn_core n r a D C ha (hrawU.trans hUC)
  have hCnon : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    fun h => hDnon (pow_mem_of_quotient_isConj _ D C n hDC h)
  have hCnonOld : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
    fun h => hCnon (rankNormalClosure_mono (Nat.le_succ r) h)
  exact ⟨cyclically_canonical_of_eventual_rank_power_shape m n r triangles
    hprev U C hperiodic hCnonOld, hCnon⟩

end BurnsideX.Proof
