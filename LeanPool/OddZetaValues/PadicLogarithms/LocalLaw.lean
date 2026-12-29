/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.PadicLogarithms.Log.Def
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Interface between the engine and consequences. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

/-- Quantitative measure for logarithms of algebraic numbers close to one.
(The multiplicative independence hypothesis also holds if the logarithms
are rationally independent.) -/
def LocalLaw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ) (_ : 0 < s) (a : Fin s → ℂ_[p]),
    (∀ i, IsAlgebraic ℚ (a i)) →
    (∀ i, ‖a i - 1‖ < ((p : ℝ) ^ 4)⁻¹) →
    (∀ n : Fin s → ℤ, ∏ i, a i ^ n i = 1 → n = 0) →
    ∀ d : ℕ, 2 ≤ d →
    ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ, A ≠ 0 →
      A.totalDegree ≤ d → (∀ m, ‖A.coeff m‖ ≤ H) →
      H ^ (-C) ≤ ‖MvPolynomial.aeval (PadicComplex.log ∘ a) A‖

end OAI.NumberTheory.Transcendence.PadicLogarithms
