/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PermanentFormulaLowerBound
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_permanent_rational_formula_logarithmic_lower_bound :
    ∀ {n : ℕ},
      32 ≤ n →
        ∀ (f : PermanentFormulaLowerBound.RationalFormula (Fin n × Fin n) ℂ),
          f.Valid →
            Eq (α := FractionRing (MvPolynomial (Fin n × Fin n) ℂ)) f.eval
                ((Algebra.algebraMap (MvPolynomial (Fin n × Fin n) ℂ)
                      (FractionRing (MvPolynomial (Fin n × Fin n) ℂ)) :
                    MvPolynomial (Fin n × Fin n) ℂ →
                      FractionRing (MvPolynomial (Fin n × Fin n) ℂ))
                  (PermanentFormulaLowerBound.permanentPolynomial n)) →
              HPow.hPow (α := ℝ) (↑n : ℝ) 4 / (192 * Real.logb 2 (↑n : ℝ)) ≤
                (↑f.variableLeaves : ℝ) :=
  _root_.PermanentFormulaLowerBound.permanent_rational_formula_logarithmic_lower_bound
