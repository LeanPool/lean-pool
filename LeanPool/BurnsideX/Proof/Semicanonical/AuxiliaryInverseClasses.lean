/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryProductInterface
public import Mathlib.Tactic.Linarith
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # The elementary inverse representative equation with its premises proved -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rankAuxiliaryInv_classOf_of_previous (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X}) (hB : B.val = A.val⁻¹) :
    rankAuxiliaryInv n s (rankAuxiliaryClassOf n s A) = rankAuxiliaryClassOf n s B := by
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s hs hprev
    ((n : ℚ) / 2 + 46) (auxiliary_half_add_le (Nat.le_add_right 46 31))
  have hclosed (C : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X}) :
      C.val⁻¹ ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) C.val⁻¹ := by
    refine ⟨canonicalWords_inv (hprev (s - 1) le_rfl) _ C.property.1, ?_⟩
    intro hlarge
    have hback := hlarge.inv_of_core n s (by omega) hs hprev
    exact C.property.2 (by simpa only [inv_inv] using hback)
  have hrespect (C D : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
      (hCD : IsSemicanonicalTurnEquivalent n s C.val D.val) :
      IsSemicanonicalTurnEquivalent n s C.val⁻¹ D.val⁻¹ :=
    hCD.inv m n hm hn hbound s hs hprev
  rw [rankAuxiliaryInv_classOf n s heq hclosed hrespect A]
  apply congrArg (rankAuxiliaryClassOf n s)
  exact Subtype.ext hB.symm

end BurnsideX.Proof
