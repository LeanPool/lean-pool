/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Refinement
public import LeanPool.BurnsideX.Proof.Semicanonical.Equivalence
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Every auxiliary class has a λ-bounded representative -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Refinement of a κ=n/2+46 input stays in the auxiliary n/2+77
band and reaches λ=n/2+46. This is independent of the auxiliary group,
its collection homomorphism and its relator kernel. -/
theorem exists_lambda_representative_with_refinement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B ∧
      IsSemicanonicalTurnEquivalent n s A B ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) A B := by
  have h46 : (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 := auxiliary_half_add_add n 15 31
  have h77 : (n : ℚ) / 2 + 46 + 31 = (n : ℚ) / 2 + 77 := auxiliary_half_add_add n 46 31
  obtain ⟨B, hB, hsmallB, hpath⟩ := exists_semicanonical_refinement_chain m n hm hn hbound
    s hs hprev ((n : ℚ) / 2 + 15) ((n : ℚ) / 2 + 46) le_rfl
    h46.le
    (auxiliary_half_add_le_sub (a := 46) (b := 108)
      ((Nat.le_add_right 308 183).trans hbound)) A hA hsmallA
  have hsmallB' : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B := by
    simpa only [h46] using hsmallB
  refine ⟨B, hB, hsmallB', (isSemicanonicalTurnEquivalent_iff n s A B).mpr ?_,
    Relation.ReflTransGen.mono (fun _ _ hstep => hstep.2.2) _ _ hpath⟩
  refine ⟨⟨hA, fun h => hsmallA (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46
      31)))⟩,
    ⟨hB, fun h => hsmallB' (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 31)))⟩, ?_⟩
  apply Relation.ReflTransGen.mono (r := fun X Y =>
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46 + 31) X ∧
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46 + 31) Y ∧
      IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15) X Y) ?_ A B hpath
  intro X Y hstep
  have hturn := IsRankTurnAtLeast.mono_threshold (auxiliary_nat_le_half_add (a := 15)
      ((Nat.le_add_right 30 461).trans hbound) 15) hstep.2.2
  refine ⟨⟨((isRankTurnAtLeast_iff n s 15 X Y).mp hturn).1, ?_⟩,
    ⟨hturn.isRankTurn.mem_canonicalWords (hprev (s - 1) le_rfl), ?_⟩, hturn⟩
  · simpa only [h77] using hstep.1
  · simpa only [h77] using hstep.2.1

/-- The chosen lambda representative in the auxiliary relation. -/
theorem exists_lambda_representative_in_auxiliary_class (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B ∧
      IsSemicanonicalTurnEquivalent n s A B := by
  obtain ⟨B, hB, hsmallB, hAB, _⟩ :=
    exists_lambda_representative_with_refinement m n hm hn hbound s hs hprev A hA hsmallA
  exact ⟨B, hB, hsmallB, hAB⟩

end BurnsideX.Proof
