/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Statement

/-! Lower bounds at arbitrary fixed powers for 200-local approximate
groups. There are no normality, rank or step restrictions. -/

@[expose] public section
namespace BGT

/-- The factorial loss obstruction for local boxes in lattice motion groups. -/
def FactorialProgressionObstruction : Prop :=
  ∀ n R : ℕ, n.factorial ≤ R →
    ∃ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate (↑(2 ^ n + 1 : ℕ)) A ∧ A.card = n.factorial * (2 * R + 1) ^ n ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (P : Finset G) (r s : ℕ) (C : ℝ),
        (P : Set G) ⊆ L.power A d → CosetNormal L P r s C →
        P.card ≤ (2 * (d * R) + 1) ^ n ∧ n.factorial * P.card ≤ d ^ n * A.card

/-- The impossibility of a uniform polynomial progression bound with the specified root depth. -/
def NoPolynomialProgression : Prop :=
  ∀ c d M : ℕ, 1 ≤ d → ∃ k : ℕ, M ≤ k ∧ 2 ≤ k ∧
    ∃ (G : Type) (L : Local G) (A : Finset G),
      L.Approximate (k : ℝ) A ∧
      ∀ (P : Finset G) (r s : ℕ) (C : ℝ),
        (P : Set G) ⊆ L.power A d → CosetNormal L P r s C →
        k ^ c * P.card < A.card

end BGT
