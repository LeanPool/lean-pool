/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryInterface

/-! # Representative semantics of the auxiliary operations

Multiplication selects from the independently proved simultaneous realization.
Inversion uses the actual quotient representative and its independently proved
closure and respect laws. Neither definition obtains a law from a Group instance.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The selected operation has its already proved simultaneous realization.
All substantive descent/existence remains in `hex`.
The precedent is quotient lifting with explicit well-definedness premises. -/
theorem rankAuxiliaryMul_spec {m : ℕ} (n s : ℕ)
    (hex : ∃ mul : RankAuxiliaryClass m n s → RankAuxiliaryClass m n s →
      RankAuxiliaryClass m n s, RankAuxiliaryMulRealizationHypotheses m n s mul) :
    RankAuxiliaryMulRealizationHypotheses m n s (rankAuxiliaryMul n s) := by
  classical
  unfold rankAuxiliaryMul
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Basic: the inverse operation is the quotient map of literal word
inversion. Its closure and respect for bounded equivalence are explicit
proved premises, not consequences borrowed from an auxiliary Group instance. -/
theorem rankAuxiliaryInv_classOf {m : ℕ} (n s : ℕ)
    (heq : Equivalence (fun A B : {X : FreeGroup (Fin m) //
      X ∈ canonicalWords n (s - 1) ∧ ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X} =>
        IsSemicanonicalTurnEquivalent n s A.val B.val))
    (hclosed : ∀ A : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
      A.val⁻¹ ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val⁻¹)
    (hrespect : ∀ A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
      IsSemicanonicalTurnEquivalent n s A.val B.val →
        IsSemicanonicalTurnEquivalent n s A.val⁻¹ B.val⁻¹)
    (A : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X}) :
    rankAuxiliaryInv n s (rankAuxiliaryClassOf n s A) =
      rankAuxiliaryClassOf n s ⟨A.val⁻¹, hclosed A⟩ := by
  classical
  unfold rankAuxiliaryInv
  rw [dite_eq_left (hclosed _)]
  apply (rankAuxiliaryClassOf_eq_iff n s heq _ _).mpr
  exact hrespect _ _ ((rankAuxiliaryClassOf_eq_iff n s heq _ _).mp (Quot.out_eq _))

end BurnsideX.Proof
