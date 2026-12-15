/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyTurnCases
public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyArithmetic

/-! # The next local step of cyclic power descent

The deferred cost's Basic formula is the maximum cyclic-shift cost at
threshold 47. It is distinct from certification's threshold-78 cost. The
natural floor is an existing mathlib transform of that opaque quantity.
The local periodic-turn analysis is Higher at this frontier;
its strong-induction consumer is assembled in `SuccessorPowerIngredients`.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble the local cases of `lem:greedy powers`: either the one-period
turn already supplies a small-core or uniformly bounded representative, or
the simultaneous periodic turn supplies a cyclically canonical conjugate with
strictly smaller actual cyclic cost. This is one local step, not its iteration. -/
theorem exists_rank_power_greedy_step (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
      (((C ∈ canonicalWords n r ∧
          ∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∈ relators n (r + 1) →
            ¬(List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
        (IsCyclicallyCanonical n r C ∧ ∀ M : ℕ, 1 ≤ M →
          ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (C ^ M))) ∨
        (IsCyclicallyCanonical n r C ∧
          ⌊rankCyclicOccurrenceCost n (r + 1) C⌋₊ < ⌊rankCyclicOccurrenceCost n (r + 1) B⌋₊)) := by
  classical
  by_cases hall : ∀ M : ℕ, 1 ≤ M →
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (B ^ M)
  · exact ⟨B, IsConj.refl _, Or.inl (Or.inr ⟨hB, hall⟩)⟩
  · have hbad : ∃ M : ℕ, 1 ≤ M ∧ HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (B ^ M) := by
      simpa only [not_forall, not_imp, not_not, exists_prop] using hall
    obtain ⟨M, hM, hlarge⟩ := hbad
    obtain ⟨C, hconj, hdrop | ⟨hC, hsmall | hbounded⟩⟩ :=
      exists_rank_periodic_greedy_turn_outcome m n hm hn hbound r hr triangles hprev hcore
        B hB hnon M hM hlarge
    · exact ⟨C, hconj, Or.inr ⟨hdrop.1,
        cyclic_cost_floor_lt_of_margin n (r + 1) (by omega) (by omega) B C hdrop.2⟩⟩
    · exact ⟨C, hconj, Or.inl (Or.inl ⟨hC, hsmall⟩)⟩
    · by_cases hfree : ∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∈ relators n (r + 1) →
          ¬(List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord
      · exact ⟨C, hconj, Or.inl (Or.inl ⟨hC, hfree⟩)⟩
      · have hnonC : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
          fun h => hnon (pow_mem_of_quotient_isConj _ B C n hconj h)
        obtain ⟨D, hD, hconjCD, hboundD⟩ := exists_rank_bounded_canonical_power_core
          m n hm hn hbound r hr triangles hprev hcore C hC hnonC hbounded hfree
        refine ⟨D, hconj.trans hconjCD, Or.inl (Or.inr ⟨hD, ?_⟩)⟩
        intro N hN hlargeD
        exact hboundD N hN (hlargeD.mono_threshold
          (periodic_fallback_le_greedy_threshold n ((Nat.le_add_right 491 0).trans hbound)))

end BurnsideX.Proof
