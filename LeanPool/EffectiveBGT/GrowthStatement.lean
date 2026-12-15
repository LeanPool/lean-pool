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

/-- One ball of sufficiently small relative growth forces a finite-index nilpotent subgroup.
This is Corollary 1.4 of [arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1). -/
def Corollary14 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G]
    (S : Finset G), (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤
      (R : ℝ) ^ (((10 : ℝ) ^ (-8 : ℤ)) * Real.log (Real.log (R : ℝ))) * (S.card : ℝ) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- A stronger growth threshold for Corollary 1.4 of
[arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1), with the same group conclusion. -/
def Corollary14Sharp : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G]
    (S : Finset G), (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤
      (R : ℝ) ^ (((1 : ℝ) / 866) * Real.log (Real.log (R : ℝ))) * (S.card : ℝ) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

end BGT
