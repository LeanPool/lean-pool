/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryProductDescent
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryLetters
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryPrefixBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryPrefixFold
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryRightLetterSeam
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # The seam laws, finite collection and right-letter associativity

These are the next geometric obligations. No Group instance is available to
their proofs. Collection is for one selected generator family.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: prove the explicit seam product's left and right unit and
inverse laws from actual representatives and their bounded turn histories.
No auxiliary Group instance, relator kernel or current classification is used. -/
theorem rank_auxiliary_seam_unit_inverse_laws_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1) :
    (∀ a, rankAuxiliaryMul n s (rankAuxiliaryOne n s hOne) a = a) ∧
    (∀ a, rankAuxiliaryMul n s a (rankAuxiliaryOne n s hOne) = a) ∧
    (∀ a, rankAuxiliaryMul n s (rankAuxiliaryInv n s a) a =
      rankAuxiliaryOne n s hOne) := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hmul := rankAuxiliaryMul_spec n s
    (exists_rank_auxiliary_mul_realization_succ m n hm hn hbound s hs triangles hprev)
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s
    ((Nat.succ_pos 1).trans_le hs) hcores ((n : ℚ) / 2 + 46) (auxiliary_half_add_le
        (Nat.le_add_right 46 31))
  have hclosed (A : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X}) :
      A.val⁻¹ ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val⁻¹ := by
    refine ⟨canonicalWords_inv (hcores (s - 1) le_rfl) _ A.property.1, ?_⟩
    intro hlarge
    have hback := hlarge.inv_of_core n s (by omega) (by omega) hcores
    exact A.property.2 (by simpa only [inv_inv] using hback)
  have hrespect (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
      (hAB : IsSemicanonicalTurnEquivalent n s A.val B.val) :
      IsSemicanonicalTurnEquivalent n s A.val⁻¹ B.val⁻¹ :=
    hAB.inv m n hm hn hbound s (by omega) hcores
  refine ⟨?_, ?_, ?_⟩
  · intro a
    obtain ⟨A, rfl⟩ := rankAuxiliaryClassOf_surjective n s a
    rw [rankAuxiliaryOne_eq_class n s hOne]
    apply hmul.bounded_product ⟨1, hOne⟩ A A
    simpa only [one_mul] using ((hcores (s - 1) le_rfl).fixed A.val A.property.1).symm
  · intro a
    obtain ⟨A, rfl⟩ := rankAuxiliaryClassOf_surjective n s a
    rw [rankAuxiliaryOne_eq_class n s hOne]
    apply hmul.bounded_product A ⟨1, hOne⟩ A
    simpa only [mul_one] using ((hcores (s - 1) le_rfl).fixed A.val A.property.1).symm
  · intro a
    obtain ⟨A, rfl⟩ := rankAuxiliaryClassOf_surjective n s a
    rw [rankAuxiliaryInv_classOf n s heq hclosed hrespect A,
      rankAuxiliaryOne_eq_class n s hOne]
    apply hmul.bounded_product ⟨A.val⁻¹, hclosed A⟩ A ⟨1, hOne⟩
    simpa only [inv_mul_cancel] using ((hcores (s - 1) le_rfl).fixed 1 hOne.1).symm

/-- Higher: construct the actual generator classes and prove the paper's
prefix-fold induction, before associativity or a Group instance is available.
The lambda case needs the old correcting-cap bound on every raw prefix. -/
theorem exists_rank_auxiliary_collected_letters_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1) :
    ∃ generators : Fin m → RankAuxiliaryClass m n s,
      RankAuxiliaryLetterCollectionHypotheses m n s hOne generators := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hcore := hcores (s - 1) le_rfl
  have hmul := rankAuxiliaryMul_spec n s
    (exists_rank_auxiliary_mul_realization_succ m n hm hn hbound s hs triangles hprev)
  have hletters := rank_auxiliary_letter_domain n s hbound triangles hcores
  obtain ⟨generators, hsigned⟩ := exists_rank_auxiliary_signed_generators
    m n hm hn hbound s (by omega) hcores hletters
  refine ⟨generators, ?_⟩
  constructor
  · intro A hsmallA
    have hsPos : 0 < s := (Nat.succ_pos 1).trans_le hs
    have hprefix (j : ℕ) (_hj : j ≤ A.val.toWord.length) :
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
          (rankCanonicalForm n (s - 1) (FreeGroup.mk (A.val.toWord.take j))) ∧
        ∃ B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
            ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
          IsSemicanonicalTurnEquivalent n s
            (rankCanonicalForm n (s - 1) (FreeGroup.mk (A.val.toWord.take j))) B.val ∧
          Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15))
            (rankCanonicalForm n (s - 1) (FreeGroup.mk (A.val.toWord.take j))) B.val := by
      have hred : FreeGroup.IsReduced (A.val.toWord.take j ++ A.val.toWord.drop j) := by
        rw [List.take_append_drop]
        exact FreeGroup.isReduced_toWord
      have hword : (FreeGroup.mk (A.val.toWord.take j)).toWord = A.val.toWord.take j := by
        rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append]
      have hpre : (FreeGroup.mk (A.val.toWord.take j)).toWord <+: A.val.toWord :=
        ⟨A.val.toWord.drop j, by rw [hword, List.take_append_drop]⟩
      exact exists_rank_normalized_prefix_auxiliary_refinement m n hm hn hbound s hsPos
        hcores A.val _ A.property.1 hsmallA hpre
    have hWhole : rankCanonicalForm n (s - 1) (FreeGroup.mk A.val.toWord) = A.val := by
      rw [FreeGroup.mk_toWord, hcore.fixed A.val A.property.1]
    have hWide : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) A.val :=
      fun h => A.property.2 (h.mono_threshold
        (add_le_add_right (Nat.cast_le.mpr (Nat.le_add_right 46 31)) _))
    apply rank_auxiliary_prefix_fold_eq_refined_class hm hn hbound hs hprev hOne hmul
      generators hletters hsigned A.val.toWord hprefix A
    · rw [hWhole]
      exact IsSemicanonicalTurnEquivalent.refl n s A.val A.property.1 hWide
    · rw [hWhole]
  · intro C hC hprefix
    have hpairs (j : ℕ) (hj : j ≤ C.toWord.length) :
        rankCanonicalForm n (s - 1) (FreeGroup.mk (C.toWord.take j)) ∈
          canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
          (rankCanonicalForm n (s - 1) (FreeGroup.mk (C.toWord.take j))) :=
      ⟨rankCanonicalForm_mem hcore _, hprefix j hj⟩
    have hwhole : rankCanonicalForm n (s - 1) (FreeGroup.mk C.toWord) ∈
        canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
          (rankCanonicalForm n (s - 1) (FreeGroup.mk C.toWord)) := by
      simpa only [FreeGroup.mk_toWord] using hC
    have hfold := rank_auxiliary_prefix_fold_eq_class hcore hOne hmul generators hletters hsigned
      C.toWord hpairs hwhole
    simpa only [FreeGroup.mk_toWord] using hfold

/-- Higher: the actual right-letter seam comparison of the paper's
associativity proof, for the SAME collected letter family. Its proof must
justify descent of the prepared product through bounded turn classes; the
whole associativity law is neither assumed nor taken from an instance. -/
theorem rank_auxiliary_right_letter_assoc_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1)
    (generators : Fin m → RankAuxiliaryClass m n s)
    (hletters : RankAuxiliaryLetterCollectionHypotheses m n s hOne generators) :
    ∀ a b : RankAuxiliaryClass m n s, ∀ x : Fin m × Bool,
      rankAuxiliaryMul n s (rankAuxiliaryMul n s a b)
          (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))) =
        rankAuxiliaryMul n s a (rankAuxiliaryMul n s b
          (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1)))) := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hmul := rankAuxiliaryMul_spec n s
    (exists_rank_auxiliary_mul_realization_succ m n hm hn hbound s hs triangles hprev)
  have hunit := (rank_auxiliary_seam_unit_inverse_laws_succ
    m n hm hn hbound s hs triangles hprev hOne).1
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s
    ((Nat.succ_pos 1).trans_le hs) hcores ((n : ℚ) / 2 + 46) (auxiliary_half_add_le
        (Nat.le_add_right 46 31))
  intro a b x
  obtain ⟨A, rfl⟩ := rankAuxiliaryClassOf_surjective n s a
  obtain ⟨B, rfl⟩ := rankAuxiliaryClassOf_surjective n s b
  obtain ⟨A', hA', hsmallA', hAA'⟩ := exists_lambda_representative_in_auxiliary_class
    m n hm hn hbound s (by omega) hcores A.val A.property.1 A.property.2
  obtain ⟨B', hB', hsmallB', hBB'⟩ := exists_lambda_representative_in_auxiliary_class
    m n hm hn hbound s (by omega) hcores B.val B.property.1 B.property.2
  let A₀ : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X} :=
    ⟨A', hA', fun h => hsmallA' (h.mono_threshold (auxiliary_half_add_le le_rfl))⟩
  let B₀ : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X} :=
    ⟨B', hB', fun h => hsmallB' (h.mono_threshold (auxiliary_half_add_le le_rfl))⟩
  have hclassA : rankAuxiliaryClassOf n s A = rankAuxiliaryClassOf n s A₀ :=
    (rankAuxiliaryClassOf_eq_iff n s heq A A₀).mpr hAA'
  have hclassB : rankAuxiliaryClassOf n s B = rankAuxiliaryClassOf n s B₀ :=
    (rankAuxiliaryClassOf_eq_iff n s heq B B₀).mpr hBB'
  have hx := rank_auxiliary_letter_domain n s hbound triangles hcores x
  have hsigned := hletters.signed_classOf hunit x hx
    (rank_auxiliary_letter_lambda_bound n s hbound x)
  rw [hclassA, hclassB, hsigned]
  exact rank_auxiliary_right_letter_assoc_of_lambda_representatives
    m n hm hn hbound s hs triangles hprev hmul A₀ B₀ hsmallA' hsmallB' x hx

end BurnsideX.Proof
