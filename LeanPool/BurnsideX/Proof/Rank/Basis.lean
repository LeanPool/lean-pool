/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Interface

/-!
# Rank: Basis

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The rank-zero induction basis. All nontrivial free-reduction and power
laws are proved through existing free-group APIs; only the trivial initial
definition equations are deferred to phase two. -/
theorem exists_rankHypotheses_zero (m n : ℕ) : ∃ triangles, RankHypotheses m n 0 triangles := by
  classical
  choose p q X hreal using exists_triangleRealizes_zero m n
  let triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) :=
    fun _ A B => (p A B, q A B, X A B, 1, 1, 1)
  have htri : IsCanonicalTriangle (m := m) n 0 1 1 1 := by
    apply (isCanonicalTriangle_iff n 0 1 1 1).mpr
    refine ⟨isPowerFreeModulo_one n 0 15 (by omega),
      isPowerFreeModulo_one n 0 15 (by omega),
      isPowerFreeModulo_one n 0 15 (by omega), ?_⟩
    simp only [one_mul, inv_one]
    exact Subgroup.one_mem _
  refine ⟨triangles, { toRankCoreHypotheses := {
    image := ?_, nested := ?_, rel_inv := ?_, rel_rotate := ?_,
    rel_disjoint := ?_, rel_zero := ?_, rel_power := ?_, immediate := ?_,
    boundary_immediate := fun hzero => (Nat.not_lt_zero _ hzero).elim,
    smallCancellation := ?_, fixed := ?_, inv := ?_, classify := ?_,
    subword_ne_one := ?_, triangle := ?_, triangle_zero := ?_,
    extend := ?_, prefix_triangle := ?_ }, powers := ?_ }⟩
  · ext x
    simp [canonicalWords_zero, rankCanonicalForm_zero]
  · intro hzero
    omega
  · intro x hx
    rw [relators_zero] at hx ⊢
    simpa only [Set.mem_singleton_iff, inv_eq_one] using hx
  · intro x hx k
    rw [relators_zero, Set.mem_singleton_iff] at hx
    rw [hx, FreeGroup.toWord_one, List.rotate_nil, relators_zero, Set.mem_singleton_iff]
    rfl
  · intro i hi
    omega
  · intro _
    exact relators_zero m n
  · intro hzero
    omega
  · intro hzero
    omega
  · intro i hi hizero
    omega
  · intro x _
    exact rankCanonicalForm_zero n x
  · intro x
    rw [rankCanonicalForm_zero, rankCanonicalForm_zero]
  · intro x y
    rw [rankCanonicalForm_zero, rankCanonicalForm_zero]
    have hiff : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 0, relators n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 0, relators n i)) y ↔ x = y := by
      change (QuotientGroup.mk' _ x = QuotientGroup.mk' _ y) ↔ _
      constructor
      · intro hxy
        have hmem := QuotientGroup.eq_iff_div_mem.mp hxy
        rw [rankZero_normalClosure, Subgroup.mem_bot, div_eq_one] at hmem
        exact hmem
      · exact congrArg (QuotientGroup.mk' _)
    exact hiff.symm
  · intro A _ b hb _ hmem
    rw [rankZero_normalClosure, Subgroup.mem_bot] at hmem
    exact hb hmem
  · intro A _ B _
    dsimp only [triangles]
    refine ⟨hreal A B, ?_⟩
    intro hzero
    omega
  · intro _ A B
    exact ⟨rfl, rfl, rfl⟩
  · intro a ha _ L₁ R₁ L₂ R₂ hred₁ hred₂ _ _ N hN
    refine ⟨?_, isReduced_glue_replicate a.toWord L₁.toWord R₁.toWord L₂.toWord R₂.toWord
      (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) hred₁ hred₂ N hN⟩
    rw [canonicalWords_zero]
    exact Set.mem_univ _
  · intro A _ a _
    refine ⟨a, 1, 1, htri, ?_, ?_⟩
    · simp only [FreeGroup.toWord_one, List.append_nil]
    · rw [rankCanonicalForm_zero, FreeGroup.toWord_one, List.append_nil]
  · intro a _
    obtain ⟨W, Z, b, hpowers, hconj⟩ := exists_free_power_description a
    refine ⟨0, 1, W, Z, b, ?_, (QuotientGroup.mk' _).map_isConj hconj⟩
    intro M hM
    rw [rankCanonicalForm_zero, Nat.sub_zero]
    exact hpowers M hM

end BurnsideX.Proof
