/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Nilpotent
public import LeanPool.EffectiveBGT.Statement

/-! # Ultra statement in the approximate-group development -/

@[expose] public section
namespace BGT
open Local
open scoped Pointwise

open Classical in
/-- Local structure with singly exponential size loss and polynomial rank and step. -/
def Theorem11Ultra : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ (k ^ explicitLossExponent) * P.card ∧
        r ≤ k ^ 154 ∧ s ≤ k ^ 154 ∧
        C ≤ (2 : ℝ) ^ (k ^ 154) ∧
        CosetNormal L P r s C

open Classical in
/-- Global structure with explicit bounds on index, nilpotency class, and generators. -/
def Corollary12Ultra : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, (1 : G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧
        X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
        (∃ T : Finset G, (T : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
          Subgroup.closure (T : Set G) = G₀) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ k ^ 154) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ k ^ 154 ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (k ^ explicitLossExponent)

open Classical in
/-- The polynomial growth consequence with the corresponding explicit radius threshold. -/
def Corollary14Ultra : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G]
    (S : Finset G), (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤
      (R : ℝ) ^ (((1 : ℝ) / 252) * Real.log (Real.log (R : ℝ))) * (S.card : ℝ) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

open Classical in
/-- Keep the ceiling cost additive at large radii. -/
def Corollary14Adaptive : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G]
    (S : Finset G), (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S ^ R).card : ℝ) ≤
      (R : ℝ) ^ (max ((1 / 252) * Real.log (Real.log (R : ℝ)))
        ((Real.log (Real.log (R : ℝ)) - 196) / 56)) * (S.card : ℝ) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

end BGT
