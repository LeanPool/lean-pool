/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import LeanPool.EffectiveBGT.Statement
public import Mathlib.Data.Nat.Log

/-! Quasipolynomial size bounds with polylogarithmic rank and logarithmic step for
the 200-local form of Theorem 1.1(2) of Gupta's quasipolynomial manuscript. -/

@[expose] public section
namespace BGT

/-- The local quasipolynomial structure theorem with the logarithmic bound on nilpotency class. -/
def Theorem11LogStep : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2 ^ 32) (Nat.clog 2 k)
    ∀ (G : Type) (L : Local G) (A : Finset G), L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        A.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) * P.card ∧
        (∃ X ⊆ A, X.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) ∧ (A : Set G) ⊆ L.pair X P) ∧
        r ≤ u ^ quasipolyStructureExponent ∧ s ≤ r ∧ 2 ^ s ≤ 4 * k ^ 7 ∧
        CosetNormal L P r s ((4 : ℝ) ^ r)

end BGT
