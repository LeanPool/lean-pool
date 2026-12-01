/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorPowerIngredients

/-! # Successor-rank eventual powers: an explicit frontier ingredient -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble IH 13 from the old literal power description, the greedy
conjugate dichotomy, its two periodic cases, and fixed conjugating contexts.
All immediate Higher ingredients are named in `SuccessorPowerIngredients`.
No current-rank power theorem is used as an induction premise. -/
theorem rankHypotheses_succ_of_core (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles) :
    RankHypotheses m n (r + 1) triangles := by
  refine { toRankCoreHypotheses := hcore, powers := ?_ }
  intro A hnonA
  have hcores : ∀ i, i ≤ r + 1 → RankCoreHypotheses m n i triangles := by
    intro i hi
    by_cases hir : i ≤ r
    · exact (hprev i hir).toRankCoreHypotheses
    · have heq : i = r + 1 := by omega
      subst i
      exact hcore
  have hnonOld : A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
    fun h => hnonA (rankNormalClosure_mono (Nat.le_succ r) h)
  obtain ⟨K₀, M₀, W₀, Z₀, B, hshape₀, hconjOld⟩ := (hprev r le_rfl).powers A hnonOld
  have hconjAB := quotient_isConj_mono (rankNormalClosure_mono (Nat.le_succ r)) A B hconjOld
  have hnonB : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    fun h => hnonA (pow_mem_of_quotient_isConj _ A B n hconjAB h)
  have hnonBOld : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
    fun h => hnonB (rankNormalClosure_mono (Nat.le_succ r) h)
  have hcyclicB := cyclically_canonical_of_eventual_rank_power_shape m n r triangles
    (hprev r le_rfl).toRankCoreHypotheses A B ⟨K₀, M₀, W₀, Z₀, hshape₀⟩ hnonBOld
  obtain ⟨C, hconjBC, hcases⟩ := exists_rank_greedy_power_conjugate
    m n hm hn hbound r hr triangles hprev hcore B hcyclicB hnonB
  have hconjAC := hconjAB.trans hconjBC
  have hnonC : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    fun h => hnonA (pow_mem_of_quotient_isConj _ A C n hconjAC h)
  have hperiodic : ∃ b : FreeGroup (Fin m), ∃ K M₁ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₁ ≤ M → (rankCanonicalForm n (r + 1) (C ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
    rcases hcases with ⟨hC, hfree⟩ | ⟨hC, hbounded⟩
    · have hnonCOld : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
        fun h => hnonC (rankNormalClosure_mono (Nat.le_succ r) h)
      obtain ⟨K, M₁, W, Z, b, hshape, hconjCbOld⟩ := (hprev r le_rfl).powers C hnonCOld
      have hconjCb := quotient_isConj_mono (rankNormalClosure_mono (Nat.le_succ r)) C b hconjCbOld
      have hnonb : b ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
        fun h => hnonC (pow_mem_of_quotient_isConj _ C b n hconjCb h)
      have hnonbOld : b ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
        fun h => hnonb (rankNormalClosure_mono (Nat.le_succ r) h)
      have hcyclic := cyclically_canonical_of_eventual_rank_power_shape m n r triangles
        (hprev r le_rfl).toRankCoreHypotheses C b ⟨K, M₁, W, Z, hshape⟩ hnonbOld
      have hfreePeriod := periodic_core_power_free_of_core m n hm hn hbound r hcores C hC hfree
        hnonC b (hcyclic.ne_one (by omega)) hcyclic.cyclicallyReduced ⟨K, M₁, W, Z, hshape⟩
      obtain ⟨K', M₁', W', Z', hshape'⟩ := exists_rank_power_shape_of_free_period
        m n hm hn hbound r hr triangles hprev hcore C b hC hnonC hcyclic
        ⟨K, M₁, W, Z, hshape⟩ hfreePeriod
      exact ⟨b, K', M₁', W', Z', hshape'⟩
    · exact exists_rank_power_shape_of_bounded_powers
        m n hm hn hbound r hr triangles hprev hcore C hC hnonC hbounded
  obtain ⟨b, K, M₁, W, Z, hshape⟩ := hperiodic
  have hconjCb := rank_periodic_description_isConj m n hm hn hbound (r + 1) hcore C b
    ⟨K, M₁, W, Z, hshape⟩
  have hnonb : b ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    fun h => hnonC (pow_mem_of_quotient_isConj _ C b n hconjCb h)
  have hcyclic := cyclically_canonical_of_eventual_rank_power_shape m n (r + 1) triangles hcore
    C b ⟨K, M₁, W, Z, hshape⟩ hnonb
  obtain ⟨K', M₁', W', Z', hshape'⟩ := exists_rank_power_shape_of_conjugating_contexts
    m n hm hn hbound r hr triangles hprev hcore A C b hcyclic hconjAC ⟨K, M₁, W, Z, hshape⟩
  exact ⟨K', M₁', W', Z', b, hshape',
    rank_periodic_description_isConj m n hm hn hbound (r + 1) hcore A b
      ⟨K', M₁', W', Z', hshape'⟩⟩

end BurnsideX.Proof
