/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log

/-! Global quasipolynomial long roots. The statement uses Mathlib groups and finsets. -/

@[expose] public section
namespace BGT
open scoped Pointwise

/-- A cover of the square by arbitrary centers in the cube suffices.
The long root is the entire difference set of a dense subset. -/
def GlobalLongRoot : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ N : ℕ, 1 ≤ N →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2 ^ 32) (max (Nat.clog 2 k) (Nat.clog 2 N))
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ Z : Finset G, Z ⊆ A ^ 3 ∧ (Z.card : ℝ) ≤ K ∧ A ^ 2 ⊆ Z * A) →
      ∃ X ⊆ A, X.Nonempty ∧ A.card ≤ 2 ^ (u ^ longRootLossExponent) * X.card ∧
        X.card ≤ (X⁻¹ * X).card ∧ ∀ n ≤ N, (X⁻¹ * X) ^ n ⊆ A ^ 4

end BGT
