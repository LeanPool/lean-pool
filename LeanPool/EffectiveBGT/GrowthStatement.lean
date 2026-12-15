/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Growth statement in the approximate-group development -/

@[expose] public section
namespace BGT
open scoped Pointwise

/-- Corollary 1.4. One ball of sufficiently small relative growth
forces a finite-index nilpotent subgroup. -/
def Corollary14 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G]
    (S : Finset G), (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤
      (R : ℝ) ^ (((10 : ℝ) ^ (-8 : ℤ)) * Real.log (Real.log (R : ℝ))) * (S.card : ℝ) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- The strengthened quantitative structure conclusion from a one-scale polynomial growth bound. -/
def Corollary14Sharp : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G]
    (S : Finset G), (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤
      (R : ℝ) ^ (((1 : ℝ) / 866) * Real.log (Real.log (R : ℝ))) * (S.card : ℝ) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

end BGT
