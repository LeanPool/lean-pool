/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.Definitions
public import Mathlib.Data.Nat.Log

/-! Quasipolynomial long roots in the 200-local sense. -/

@[expose] public section
namespace BGT

/-- All binary differences exist. Every word of length at most N in
the difference set has a product in the sense of Definition B.4,
including every split of every contiguous interval. -/
def LongRoot : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ N : ℕ, 1 ≤ N →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2 ^ 32) (max (Nat.clog 2 k) (Nat.clog 2 N))
    ∀ (G : Type) (L : Local G) (A : Finset G), L.Approximate K A →
      ∃ (X B : Finset G), X ⊆ A ∧ X.Nonempty ∧ A.card ≤ 2 ^ (u ^ longRootLossExponent) * X.card ∧
        X.card ≤ B.card ∧ L.Symmetric B ∧
        (∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ B, L.mul (L.inv x) y z) ∧
        (∀ z, z ∈ B ↔ ∃ x ∈ X, ∃ y ∈ X, L.mul (L.inv x) y z) ∧
        ∀ n ≤ N, L.Domain B n ∧ L.power B n ⊆ L.power A 4

end BGT
