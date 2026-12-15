/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryInterface

/-! # Collected auxiliary letters before any group instance

The selected generator family is a parameter of this proof bundle. Collection
uses a left fold of the explicit multiplication and inverse operations.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Conditions for collecting a word from its letter generators in the auxiliary classes. -/
structure RankAuxiliaryLetterCollectionHypotheses (m n s : ℕ)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1)
    (generators : Fin m → RankAuxiliaryClass m n s) : Prop where
  collects : ∀ A : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val →
      A.val.toWord.foldl (fun a x => rankAuxiliaryMul n s a
        (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))))
        (rankAuxiliaryOne n s hOne) = rankAuxiliaryClassOf n s A
  collects_prefixes : ∀ (C : FreeGroup (Fin m))
      (hC : rankCanonicalForm n (s - 1) C ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) C)),
    (∀ j, j ≤ C.toWord.length → ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
      (rankCanonicalForm n (s - 1) (FreeGroup.mk (C.toWord.take j)))) →
      C.toWord.foldl (fun a x => rankAuxiliaryMul n s a
        (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))))
        (rankAuxiliaryOne n s hOne) =
          rankAuxiliaryClassOf n s ⟨rankCanonicalForm n (s - 1) C, hC⟩

end BurnsideX.Proof
