/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log

/-! A Mathlib-only formulation of quasipolynomial subgroup structure.
The generating set is large, the finite normal kernel lies in that
set and the quotient has logarithmic class and number of generators. -/

@[expose] public section
namespace BGT
open scoped Pointwise

open Classical in
/-- The global quasipolynomial structure theorem with the logarithmic bound on nilpotency class. -/
def Corollary12LogStep : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2 ^ 32) (Nat.clog 2 k)
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal) (P : Finset G),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (P : Set G) ∧ P ⊆ A ^ 4 ∧
        Subgroup.closure (P : Set G) = G₀ ∧
        A.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) * P.card ∧
        (∃ X ⊆ A, X.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) ∧ A ⊆ X * P) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          2 ^ Group.nilpotencyClass (G₀ ⧸ I) ≤ 4 * k ^ 7) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ u ^ quasipolyStructureExponent ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent)

end BGT
