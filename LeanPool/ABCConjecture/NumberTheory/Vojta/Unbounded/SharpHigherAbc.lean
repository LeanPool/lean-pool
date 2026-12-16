/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.JacobianBound
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.RelativeJacobian

/-! # The sharp higher abc inequality over number fields -/

namespace OAI.NumberTheory.Vojta.Unbounded

/-- Theorem B. Sharp higher abc holds over varying number fields off a single
homogeneous equation. For triples this equation is 1. -/
public theorem sharp_higher_abc :
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F :=
  HigherAbc.of_relativeJacobian relativeJacobianBound

end OAI.NumberTheory.Vojta.Unbounded
