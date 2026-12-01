/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryLetterInterface
public import LeanPool.BurnsideX.Proof.Rank.SuccessorInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryRefinement
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Every auxiliary class is a finite collected letter fold -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_auxiliary_classes_generated_by_letters (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1)
    (generators : Fin m → RankAuxiliaryClass m n s)
    (hletters : RankAuxiliaryLetterCollectionHypotheses m n s hOne generators) :
    ∀ c : RankAuxiliaryClass m n s, ∃ w : List (Fin m × Bool),
      w.foldl (fun a x => rankAuxiliaryMul n s a
        (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))))
        (rankAuxiliaryOne n s hOne) = c := by
  intro c
  obtain ⟨A, rfl⟩ := rankAuxiliaryClassOf_surjective n s c
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨B, hB, hsmallB, hAB⟩ := exists_lambda_representative_in_auxiliary_class
    m n hm hn hbound s (by omega) hprevCore A.val A.property.1 A.property.2
  have hBband : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B :=
    fun h => hsmallB (h.mono_threshold (auxiliary_half_add_le le_rfl))
  let B' : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X} := ⟨B, hB, hBband⟩
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s
    ((Nat.succ_pos 1).trans_le hs) hprevCore ((n : ℚ) / 2 + 46) (auxiliary_half_add_le
        (Nat.le_add_right 46 31))
  have hclass : rankAuxiliaryClassOf n s A = rankAuxiliaryClassOf n s B' :=
    (rankAuxiliaryClassOf_eq_iff n s heq A B').mpr hAB
  exact ⟨B.toWord, (hletters.collects B' hsmallB).trans hclass.symm⟩

end BurnsideX.Proof
