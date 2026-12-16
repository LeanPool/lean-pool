/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-! A sharp factorial obstruction to polynomial covering by
finite-by-nilpotent subgroups, with unrestricted kernel, rank and
class. The example even has a symmetric cover inside A. -/

@[expose] public section
namespace BGT
open scoped Pointwise

open Classical in
/-- Lattice motion examples forcing a factorial cover bound in the progression conclusion. -/
def FactorialObstruction : Prop :=
  ∀ n : ℕ, ∃ (G : Type) (_ : Group G) (_ : DecidableEq G) (A X : Finset G),
    (1 : G) ∈ A ∧ (∀ x ∈ A, x⁻¹ ∈ A) ∧ X ⊆ A ∧ X.card ≤ 2 ^ n ∧
    (∀ x ∈ X, x⁻¹ ∈ X) ∧ A ^ 2 ⊆ X * A ∧
    (∀ (H : Subgroup G) (I : Subgroup H) (_ : I.Normal), Finite I →
      Group.IsNilpotent (H ⧸ I) →
      n.factorial ≤ (A.image (QuotientGroup.mk (s := H))).card) ∧
    (∃ U : Subgroup G, (∀ x y : U, x * y = y * x) ∧
      (A.image (QuotientGroup.mk (s := U))).card ≤ n.factorial)

open Classical in
/-- The impossibility of a uniform polynomial cover bound in the stated progression conclusion. -/
def NoPolynomialCover : Prop :=
  ∀ c M : ℕ, ∃ k : ℕ, M ≤ k ∧ 2 ≤ k ∧
    ∃ (G : Type) (_ : Group G) (_ : DecidableEq G) (A X : Finset G),
    (1 : G) ∈ A ∧ (∀ x ∈ A, x⁻¹ ∈ A) ∧ X ⊆ A ∧ X.card ≤ k ∧
    (1 : G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧ A ^ 2 ⊆ X * A ∧
    (∀ (H : Subgroup G) (I : Subgroup H) (_ : I.Normal), Finite I →
      Group.IsNilpotent (H ⧸ I) →
      k ^ c < (A.image (QuotientGroup.mk (s := H))).card)

end BGT
