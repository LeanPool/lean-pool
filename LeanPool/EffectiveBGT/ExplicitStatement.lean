/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.Statement

/-! # Explicit statement in the approximate-group development -/

@[expose] public section
namespace BGT
open Local

/-- The local theorem with the rounded bounds recorded in the formalization table for
Theorem 1.1 of [arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1). -/
def Theorem11 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ (k ^ 10000000) * P.card ∧
        r ≤ k ^ 1300000 ∧ s ≤ k ^ 1300000 ∧
        C ≤ (2 : ℝ) ^ (k ^ 10000000) ∧
        CosetNormal L P r s C

/-- The local structure theorem with the strengthened bounds stated in the formalization. -/
def Theorem11Sharp : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        (A.card : ℝ) ≤ (2 : ℝ) ^ (k ^ explicitCoverExponent) * P.card ∧
        r ≤ k ^ explicitRankExponent ∧ s ≤ k ^ explicitRankExponent ∧
        C ≤ (2 : ℝ) ^ (k ^ 262) ∧
        CosetNormal L P r s C

end BGT
