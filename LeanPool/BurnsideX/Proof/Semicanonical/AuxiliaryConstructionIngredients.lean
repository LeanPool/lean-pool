/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryLetterIngredients
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryCollectedGeneration
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryFoldEvaluation
public import LeanPool.BurnsideX.ART.Word.LetterAssociativity

/-! # Operation laws and letter collection before the auxiliary kernel

The operation-law child is stated without a Group instance. Only its proved
packet can be supplied to the deferred instance assembler. Collection then
uses that same explicit group datum, not an unrelated model.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: the actual seam product descends to classes and has independent
unit, inverse and associativity laws. The last law follows from the supplied
right-letter case and collection induction, not from a Group assumption. -/
theorem rank_auxiliary_operation_laws_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1) :
    RankAuxiliaryOperationLaws m n s hOne := by
  obtain ⟨hleft, hright, hinverse⟩ := rank_auxiliary_seam_unit_inverse_laws_succ m n hm hn hbound
      s hs triangles hprev hOne
  obtain ⟨generators, hletters⟩ := exists_rank_auxiliary_collected_letters_succ m n hm hn hbound s
      hs triangles hprev hOne
  have hletter := rank_auxiliary_right_letter_assoc_succ m n hm hn hbound s hs triangles hprev
      hOne generators hletters
  have hgenerate := rank_auxiliary_classes_generated_by_letters m n hm hn hbound s hs triangles
      hprev hOne generators hletters
  exact ⟨associative_of_collected_letters (rankAuxiliaryMul n s)
    (rankAuxiliaryOne n s hOne)
    (fun x : Fin m × Bool => cond x.2 (generators x.1)
      (rankAuxiliaryInv n s (generators x.1))) hright hletter hgenerate,
    hleft, hright, hinverse⟩

/-- Higher: actual generator classes and the paper's prefix-fold evaluation.
Every raw-word prefix hypothesis is retained. The relator kernel and the
new-rank quotient classification may not be used to establish collection. -/
theorem exists_rank_auxiliary_collection_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1)
    (laws : RankAuxiliaryOperationLaws m n s hOne) :
    let := rankAuxiliaryGroup n s hOne laws;
    ∃ generators : Fin m → RankAuxiliaryClass m n s,
      (∀ A : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
          ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val →
          FreeGroup.lift generators A.val = rankAuxiliaryClassOf n s A) ∧
      (∀ (C : FreeGroup (Fin m))
        (hC : rankCanonicalForm n (s - 1) C ∈ canonicalWords n (s - 1) ∧
          ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) C)),
        (∀ j, j ≤ C.toWord.length → ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
          (rankCanonicalForm n (s - 1) (FreeGroup.mk (C.toWord.take j)))) →
        FreeGroup.lift generators C =
          rankAuxiliaryClassOf n s ⟨rankCanonicalForm n (s - 1) C, hC⟩) := by
  let := rankAuxiliaryGroup n s hOne laws
  obtain ⟨generators, hletters⟩ := exists_rank_auxiliary_collected_letters_succ m n hm hn hbound s
      hs triangles hprev hOne
  refine ⟨generators, ?_, ?_⟩
  · intro A hsmall
    rw [rank_auxiliary_lift_eq_explicit_fold n s hOne laws generators A.val]
    exact hletters.collects A hsmall
  · intro C hC hprefix
    rw [rank_auxiliary_lift_eq_explicit_fold n s hOne laws generators C]
    exact hletters.collects_prefixes C hC hprefix

end BurnsideX.Proof
