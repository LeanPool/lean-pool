/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Equivalence

/-! # Elementary band, inverse and identity consequences for normalization -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The identity cannot contain a fractional power above a nonnegative bound. -/
theorem not_hasLargeRankPower_one {m : ℕ} (n s : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    ¬HasLargeRankPower (m := m) n s q 1 := by
  intro h
  obtain ⟨a, _, _, _, _, u, _, hword, hlen⟩ := (hasLargeRankPower_iff n s q 1).mp h
  have hu := hword.length_le
  simp only [FreeGroup.toWord_one, List.length_nil] at hu
  have hu0 : u.length = 0 := by omega
  rw [hu0, Nat.cast_zero] at hlen
  exact (not_lt_of_ge (mul_nonneg hq (Nat.cast_nonneg _))) hlen

/-- An already constructed Core contains the identity among its canonical
words. Otherwise its representative of 1 would be a nonempty canonical word
vanishing in the quotient, contrary to its proved noncollapse law. -/
theorem one_mem_canonicalWords_of_core {m n s : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n s triangles) : (1 : FreeGroup (Fin m)) ∈ canonicalWords n s := by
  have hcan := rankCanonicalForm_mem h (1 : FreeGroup (Fin m))
  by_cases heq : rankCanonicalForm n s (1 : FreeGroup (Fin m)) = 1
  · simpa only [heq] using hcan
  · have hzero : rankCanonicalForm n s (1 : FreeGroup (Fin m)) ∈
        Subgroup.normalClosure (⋃ i ≤ s, relators n i) := by
      apply (QuotientGroup.eq_one_iff _).mp
      simpa only [map_one, QuotientGroup.mk'_apply] using
        rankCanonicalForm_preserves_coset h (1 : FreeGroup (Fin m))
    exact False.elim (h.subword_ne_one _ hcan _ heq (List.infix_refl _) hzero)

/-- Explicit fractional-power bounds are inverse invariant using the new
relator's independently proved inverse law and bounded preceding Core laws. -/
theorem HasLargeRankPower.inv_of_core {m : ℕ} (n s : ℕ) (hn : 0 < n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {q : ℚ} {A : FreeGroup (Fin m)} (h : HasLargeRankPower n s q A) :
    HasLargeRankPower n s q A⁻¹ := by
  obtain ⟨a, ha, hcyc, hrel, K, u, hperiod, hword, hlen⟩ := (hasLargeRankPower_iff n s q A).mp h
  apply (hasLargeRankPower_iff n s q A⁻¹).mpr
  refine ⟨a⁻¹, ha.inv, cyclicallyReduced_inv a hcyc, ?_, K, FreeGroup.invRev u, ?_, ?_, ?_⟩
  · simpa only [inv_pow] using relators_inv_of_core n s hn hs hprev (a ^ n) hrel
  · simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isInfix hperiod
  · simpa only [FreeGroup.toWord_inv] using invRev_isInfix hword
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlen

/-- A positive measured turn cannot start at the empty word. -/
theorem not_isRankTurnAtLeast_one {m : ℕ} (n s : ℕ) (hn : 0 < n) (B : FreeGroup (Fin m)) :
    ¬IsRankTurnAtLeast n s 15 (1 : FreeGroup (Fin m)) B := by
  intro h
  obtain ⟨_, L, u, R, a, _, hmax, ha, _, hmeasure, _⟩ :=
    (isRankTurnAtLeast_iff n s 15 1 B).mp h
  have hmax' := (isMaximalRankOccurrence_iff n s 1 L u R).mp hmax
  have hlen := congrArg List.length hmax'.2.1
  simp only [FreeGroup.toWord_one, List.length_nil, List.length_append] at hlen
  have hu0 : u.length = 0 := by omega
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun hnil =>
    (root_properties_of_pow_mem_relators n s hn hmax'.1 a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hnil))
  have hnat : 15 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  omega

/-- The identity's bounded-turn class is a singleton: its witnessing path
cannot take even a first measured step. No quotient classification is used. -/
theorem IsSemicanonicalTurnEquivalent.eq_one_of_left_one {m n s : ℕ} (hn : 0 < n)
    {A : FreeGroup (Fin m)} (h : IsSemicanonicalTurnEquivalent n s 1 A) : A = 1 := by
  have hpath := ((isSemicanonicalTurnEquivalent_iff n s 1 A).mp h).2.2
  clear h
  induction hpath with
  | refl => rfl
  | tail _ hstep ih =>
    apply False.elim
    apply not_isRankTurnAtLeast_one n s hn _
    simpa only [ih] using hstep.2.2

end BurnsideX.Proof
