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

/-! Quasipolynomial subgroup structure with arbitrary covering centers in the cube.
This is the variant of Corollary 1.2(1) of Gupta's quasipolynomial manuscript.
The finite normal kernel lies in the generating set. The nilpotent quotient has
polylogarithmic bounds on its class and number of generators. -/

@[expose] public section
namespace BGT
open scoped Pointwise

open Classical in
/-- The global structure theorem with quasipolynomial bounds in the doubling parameter. -/
def Corollary12Quasipoly : Prop :=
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
        A.card ≤ 2 ^ (u ^ quasipolyLossExponent) * P.card ∧
        (∃ X ⊆ A, X.card ≤ 2 ^ (u ^ quasipolyLossExponent) ∧ A ⊆ X * P) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ u ^ quasipolyStructureExponent) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ u ^ quasipolyStructureExponent ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ (u ^ quasipolyLossExponent)

end BGT
