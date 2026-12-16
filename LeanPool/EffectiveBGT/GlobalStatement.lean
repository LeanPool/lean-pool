/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Global statement in the approximate-group development -/

@[expose] public section
namespace BGT
open scoped Pointwise

open Classical in
/-- Corollary 1.2 of [arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1)
with the rounded formalized bounds. A global approximate group meets boundedly many
left cosets of a virtually nilpotent subgroup whose quotient by a finite normal
subgroup has bounded nilpotency class and number of generators. -/
def Corollary12 : Prop :=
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
          Group.nilpotencyClass (G₀ ⧸ I) ≤ k ^ 1300000) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ k ^ 1300000 ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (k ^ 10000000)

open Classical in
/-- The global approximate-group structure conclusion with the strengthened quantitative bounds. -/
def Corollary12Sharp : Prop :=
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
          Group.nilpotencyClass (G₀ ⧸ I) ≤ k ^ explicitRankExponent) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ k ^ explicitRankExponent ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (k ^ explicitCoverExponent)

open Classical in
/-- The same conclusion for a cover by arbitrary centres in the cube. -/
def CoveredStructure : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
        (∃ T : Finset G, (T : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
          Subgroup.closure (T : Set G) = G₀) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ k ^ explicitRankExponent) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ k ^ explicitRankExponent ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (k ^ explicitCoverExponent)

end BGT
