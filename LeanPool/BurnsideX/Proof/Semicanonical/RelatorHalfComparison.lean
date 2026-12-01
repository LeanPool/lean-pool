/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorHalfIngredients
public import LeanPool.BurnsideX.ART.Word.BalancedHalves

/-! # The two raw relator halves before the auxiliary kernel proof -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: split a nontrivial earlier/current relator into its two raw
halves. Every old-normalized prefix is κ-bounded, both terminal halves are
λ-bounded, and their terminal normal forms are inverse bounded-turn classes.
This is a word/turn statement, independent of every auxiliary group model. -/
theorem exists_rank_relator_half_comparison (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (i : ℕ) (hi : i ≤ s) (R : FreeGroup (Fin m)) (hR : R ∈ relators n i) (hne : R ≠ 1) :
    ∃ U V : FreeGroup (Fin m), R = U * V ∧
      (rankCanonicalForm n (s - 1) U ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) U)) ∧
      (rankCanonicalForm n (s - 1) V ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) V)) ∧
      (∀ j, j ≤ U.toWord.length → ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
        (rankCanonicalForm n (s - 1) (FreeGroup.mk (U.toWord.take j)))) ∧
      (∀ j, j ≤ V.toWord.length → ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
        (rankCanonicalForm n (s - 1) (FreeGroup.mk (V.toWord.take j)))) ∧
      IsSemicanonicalTurnEquivalent n s (rankCanonicalForm n (s - 1) U)
        (rankCanonicalForm n (s - 1) V)⁻¹ := by
  obtain ⟨U, V, hword, hmul, hU, hV, hUhalf, hVhalf⟩ := exists_balanced_free_group_halves R
  obtain ⟨hUsmall, hUprefix⟩ := rank_normalized_relator_half_fragment_bounds
    m n hm hn hbound s hs triangles hprev i hi R hR hne U hU hUhalf
  obtain ⟨hVsmall, hVprefix⟩ := rank_normalized_relator_half_fragment_bounds
    m n hm hn hbound s hs triangles hprev i hi R hR hne V hV hVhalf
  have hcore := (hprev (s - 1) le_rfl).toRankCoreHypotheses
  have hUcan := rankCanonicalForm_mem hcore U
  have hVcan := rankCanonicalForm_mem hcore V
  refine ⟨U, V, hmul, ⟨hUcan, hUsmall⟩, ⟨hVcan, hVsmall⟩, hUprefix, hVprefix, ?_⟩
  by_cases his : i = s
  · subst i
    exact rank_current_relator_normalized_halves_equivalent
      m n hm hn hbound s hs triangles hprev R U V hR hne hword hUhalf hVhalf
  · have hmem : R ∈ Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j) :=
      Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i,
        Set.mem_iUnion.mpr ⟨by omega, hR⟩⟩)
    have hzero : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) R = 1 :=
      (QuotientGroup.eq_one_iff R).mpr hmem
    rw [hmul, map_mul] at hzero
    have hquot : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) U =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) V⁻¹ := by
      rw [map_inv]
      exact mul_eq_one_iff_eq_inv.mp hzero
    have heq : rankCanonicalForm n (s - 1) U = (rankCanonicalForm n (s - 1) V)⁻¹ := by
      rw [← hcore.inv V]
      exact (hcore.classify U V⁻¹).mpr hquot
    rw [← heq]
    exact IsSemicanonicalTurnEquivalent.refl n s _ hUcan
      (fun h => hUsmall (h.mono_threshold (by linarith)))

end BurnsideX.Proof
