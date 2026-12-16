/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitCorollariesStatement
public import LeanPool.EffectiveBGT.TotalGroup

/-! # Log rank statement in the approximate-group development -/

@[expose] public section
namespace BGT
open scoped Pointwise
open LogRank

/-- Global logarithmic progression theorem in the local normal form.
The power and loss are functions of k alone. The normality constant is 4^r ≤ K^4. -/
def LogRankProgression : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1 : G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) →
      ∃ (P : Finset G) (r : ℕ), P.Nonempty ∧ P ⊆ A ^ power k ∧
        A.card ≤ size k * P.card ∧ 2 ^ r ≤ ⌊K⌋₊^2 ∧
        CosetNormal (Global.total G) P r r ((4 : ℝ) ^ r)

end BGT
