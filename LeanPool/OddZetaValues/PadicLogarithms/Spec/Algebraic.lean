/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module
public import LeanPool.OddZetaValues.PadicLogarithms.Spec.Main
public import Mathlib.NumberTheory.Height.NumberField

/-! Specification: complement to the measure theorem. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

/-- `setup:algebraic`, uniformity in bounded-degree coefficients.

The hypothesis uses mathlib's multiplicative height in `K`. As usual, the
absolute multiplicative Weil height is the dth root of this height, where
d is the degree of K. -/
def AlgebraicMeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∀ D : ℕ,
      ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
        ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ_[p]),
          Module.finrank ℚ K ≤ D → ∀ A : MvPolynomial ι K, A ≠ 0 → A.totalDegree ≤ k →
          (∀ m, Height.mulHeight₁ (A.coeff m) ≤ H ^ Module.finrank ℚ K) →
            let v := eval₂ σ (log ∘ a) A
            v ≠ 0 ∧ -Real.logb 2 ‖v‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)

end OAI.NumberTheory.Transcendence.PadicLogarithms
