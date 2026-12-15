/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryEndpointInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparation
public import LeanPool.BurnsideX.Proof.Semicanonical.Refinement
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Actual small endpoints for equivalence-domain representatives -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Extend the existing endpoint construction to its actual input range.
Wide intermediate representatives are NOT asserted to belong to the narrow
auxiliary carrier. Their actual refined endpoint does belong to that carrier. -/
theorem exists_rank_auxiliary_wide_prepared_endpoint (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) A)
    (hsmallB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) B) :
    ∃ D : FreeGroup (Fin m), RankAuxiliaryPreparedEndpointHypotheses m n s A B D := by
  rcases hselected : triangles (s - 1) A B with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
  obtain ⟨C, L, Q, R, U, V, hprepared⟩ :=
    exists_semicanonical_product_preparation_of_bounds m n hm hn hbound s hs hprev
      ((n : ℚ) / 2 + 77) (auxiliary_half_add_le (Nat.le_add_right 15 62))
      (auxiliary_half_add_le (Nat.le_add_right 77 12))
      A B p₀ q₀ X e₁ e₂ e₃ hA hB hsmallA hsmallB hselected
  have hRefinementMax : (n : ℚ) / 2 + 77 + 46 ≤ (n : ℚ) - 108 := by
    simpa only [Nat.cast_ofNat] using
      auxiliary_preparation_refinement_le (wide := 77) ((Nat.le_add_right 462 29).trans hbound)
  obtain ⟨D, hD, hsmallD, hpath⟩ := exists_semicanonical_refinement_chain
    m n hm hn hbound s ((Nat.succ_pos 1).trans_le hs) hprev
    ((n : ℚ) / 2 + 15) ((n : ℚ) / 2 + 77 + 46)
    (auxiliary_half_add_le le_rfl)
    (by rw [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 from
          auxiliary_half_add_add n 15 31, show (n : ℚ) / 2 + 77 + 46 = (n : ℚ) / 2 + 123 from
          auxiliary_half_add_add n 77 46]
        exact auxiliary_half_add_le (Nat.le_add_right 46 77)) hRefinementMax
    C hprepared.canonical hprepared.bounded
  have hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) D := by
    simpa only [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 from
          auxiliary_half_add_add n 15 31] using hsmallD
  refine ⟨D, {
    left := hA
    right := hB
    left_bounded := hsmallA
    right_bounded := hsmallB
    canonical := hD
    bounded := hsmall
    history := ⟨p₀, q₀, X, C, L, Q, R, U, V, hprepared, ?_⟩ }⟩
  exact Relation.ReflTransGen.mono
    (r := fun E F => ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77 + 46 + 31) E ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77 + 46 + 31) F ∧
        IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15) E F)
    (fun _ _ hstep => hstep.2.2) C D hpath

end BurnsideX.Proof
