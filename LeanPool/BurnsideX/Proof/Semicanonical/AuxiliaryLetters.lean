/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.ShortWords
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryInverseClasses
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryLetterInterface
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Actual positive generators and their signed auxiliary classes -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_auxiliary_letter_domain {m : ℕ} (n s : ℕ) (hbound : 491 ≤ n)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (x : Fin m × Bool) :
    FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x]) := by
  have hword : (FreeGroup.mk [x]).toWord = [x] := by
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq FreeGroup.IsCyclicallyReduced.singleton.isReduced]
  constructor
  · apply canonicalWords_of_short_word_upto n (s - 1) triangles hprev
    rw [hword, List.length_singleton]
    rw [Nat.cast_one]
    apply (le_sub_iff_add_le).mpr
    rw [show (1 : ℚ) + 77 = 78 from (Nat.cast_add (R := ℚ) 1 77).symm]
    exact auxiliary_nat_le_half (a := 78) ((Nat.le_add_right 156 335).trans hbound)
  · apply not_hasLargeRankPower_of_word_length_le n s
    rw [hword, List.length_singleton]
    rw [Nat.cast_one]
    exact auxiliary_nat_le_half_add (a := 1) ((Nat.le_add_right 2 489).trans hbound) 46

theorem exists_rank_auxiliary_signed_generators (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (hletters : ∀ x : Fin m × Bool, FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x])) :
    ∃ generators : Fin m → RankAuxiliaryClass m n s, ∀ x : Fin m × Bool,
      cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1)) =
        rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hletters x⟩ := by
  let generators : Fin m → RankAuxiliaryClass m n s := fun i =>
    rankAuxiliaryClassOf n s ⟨FreeGroup.mk [(i, true)], hletters (i, true)⟩
  refine ⟨generators, ?_⟩
  rintro ⟨i, bit⟩
  cases bit with
  | true => rfl
  | false =>
    change rankAuxiliaryInv n s
      (rankAuxiliaryClassOf n s ⟨FreeGroup.mk [(i, true)], hletters (i, true)⟩) = _
    apply rankAuxiliaryInv_classOf_of_previous m n hm hn hbound s hs hprev
    rw [FreeGroup.inv_mk]
    rfl

theorem rank_auxiliary_letter_lambda_bound {m : ℕ} (n s : ℕ)
    (hbound : 491 ≤ n) (x : Fin m × Bool) :
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x]) := by
  apply not_hasLargeRankPower_of_word_length_le n s
  rw [FreeGroup.toWord_mk,
    FreeGroup.IsReduced.reduce_eq FreeGroup.IsCyclicallyReduced.singleton.isReduced,
    List.length_singleton]
  rw [Nat.cast_one]
  exact auxiliary_nat_le_half_add (a := 1) ((Nat.le_add_right 2 489).trans hbound) 46

/-- Even an independently selected family satisfying collection has the
actual signed-letter classes. This is derived from the one-letter fold and
the separately proved left-unit law, rather than assumed as coherence. -/
theorem RankAuxiliaryLetterCollectionHypotheses.signed_classOf {m n s : ℕ}
    {hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1}
    {generators : Fin m → RankAuxiliaryClass m n s}
    (h : RankAuxiliaryLetterCollectionHypotheses m n s hOne generators)
    (hunit : ∀ a, rankAuxiliaryMul n s (rankAuxiliaryOne n s hOne) a = a)
    (x : Fin m × Bool)
    (hdomain : FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x]))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x])) :
    cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1)) =
      rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hdomain⟩ := by
  have hword : (FreeGroup.mk [x]).toWord = [x] := by
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq FreeGroup.IsCyclicallyReduced.singleton.isReduced]
  have hcollect := h.collects ⟨FreeGroup.mk [x], hdomain⟩ hsmall
  simpa only [hword, List.foldl_cons, List.foldl_nil, hunit] using hcollect

end BurnsideX.Proof
