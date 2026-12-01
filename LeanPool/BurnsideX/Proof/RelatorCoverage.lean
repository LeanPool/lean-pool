/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.CyclicCanonical

/-!
# RelatorCoverage

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The repaired proof of `power_subwords_of_can_all_ranks`. A finite upper bound
on all shorter-period ranks replaces the unclear minimal-rank selection. -/
theorem power_subwords_of_can_all_ranks (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hocc : ∀ i, ∃ A ∈ canonicalWords n i,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    ∃ r, a ^ n ∈ relators n r := by
  suffices h : ∀ k, ∀ a : FreeGroup (Fin m), a.toWord.length = k →
      IsPrimitive a →
      (∀ i, ∃ A ∈ canonicalWords n i,
        (List.replicate 15 a.toWord).flatten <:+: A.toWord) →
      ∃ r, a ^ n ∈ relators n r by
    exact h _ a rfl ha hocc
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a hlen ha hocc
    by_contra hnone
    have hnever : ∀ r, a ^ n ∉ relators n r := fun r hr => hnone ⟨r, hr⟩
    have hdeps : ∀ b ∈ {b | IsPrimitive b ∧ IsCyclicPowerSubword b a},
        ∃ r, b ^ n ∈ relators n r := by
      intro b hb
      have hshort : b.toWord.length < k := by
        rw [← hlen]
        exact length_lt_of_isCyclicPowerSubword hb.1 hb.2
      apply ih b.toWord.length hshort b rfl hb.1
      intro i
      obtain ⟨A, hA, haA⟩ := hocc i
      exact ⟨A, hA, power_isInfix_of_isCyclicPowerSubword hb.2 haA⟩
    obtain ⟨R, hR⟩ := exists_uniform_rank_bound (finite_cyclicPowerSubwords a)
      (fun b r => b ^ n ∈ relators n r) hdeps
    have hcan := isCyclicallyCanonical_of_persistent_power n a ha hnever hocc
    apply hnever (max 3 R)
    apply pow_mem_relators_of_earlier_periods n (max 3 R) (le_max_left _ _) a ha
    · exact IsCyclicallyCanonical.pow m n hm hn hbound (max 3 R - 1) a (hcan _) n
        ((Nat.zero_lt_succ 490).trans_le hbound)
    · intro b hb hba
      obtain ⟨r, hr, hrel⟩ := hR b ⟨hb, hba⟩
      exact ⟨r, hr.trans_le (le_max_right _ _), hrel⟩

/-- The primitive-root repair of the persistent-power argument. A general
nontrivial cyclic period need not itself be primitive. Its primitive root yields
a relator, and taking a further power yields normal-closure membership. -/
theorem pow_mem_relatorClosure_of_persistent_power (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n) (hbound : 491 ≤ n) (b : FreeGroup (Fin m)) (hb : b ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hocc : ∀ i, ∃ A ∈ canonicalWords n i,
      (List.replicate 15 b.toWord).flatten <:+: A.toWord) :
    b ^ n ∈ Subgroup.normalClosure (⋃ r, relators n r) := by
  obtain ⟨a, k, ha, hk, hroot⟩ := exists_primitive_root b hb
  have hac : FreeGroup.IsCyclicallyReduced a.toWord := by
    apply cyclicallyReduced_of_pow a k hk
    rw [← hroot]
    exact hcyc
  have hbword : (List.replicate 15 b.toWord).flatten =
      (List.replicate (k * 15) a.toWord).flatten := by
    calc
      _ = (b ^ 15).toWord := (word_pow_of_cyclicallyReduced b hcyc 15).symm
      _ = (a ^ (k * 15)).toWord := by rw [hroot, pow_mul]
      _ = _ := word_pow_of_cyclicallyReduced a hac (k * 15)
  have hprefix : (List.replicate 15 a.toWord).flatten <+:
      (List.replicate 15 b.toWord).flatten := by
    rw [hbword]
    apply flatten_replicate_prefix
    omega
  have haocc : ∀ i, ∃ A ∈ canonicalWords n i,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord := by
    intro i
    obtain ⟨A, hA, hsub⟩ := hocc i
    exact ⟨A, hA, hprefix.isInfix.trans hsub⟩
  obtain ⟨r, hr⟩ := power_subwords_of_can_all_ranks m n hm hn hbound a ha haocc
  have hmem : a ^ n ∈ Subgroup.normalClosure (⋃ r, relators n r) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨r, hr⟩)
  have hpow : b ^ n = (a ^ n) ^ k := by
    rw [hroot, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
  rw [hpow]
  exact Subgroup.pow_mem _ hmem k

end BurnsideX.Proof
