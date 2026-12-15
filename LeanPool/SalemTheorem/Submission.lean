/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SalemTheorem.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_salem_theorem :
    ∀ (alpha : ℝ),
      1 < alpha →
        IsIntegral ℤ alpha →
          (∀ z ∈ Polynomial.aroots (minpoly ℚ alpha) ℂ, z ≠ (↑alpha : ℂ) → ‖z‖ < 1) →
            ∀ (eps : ℝ),
              0 < eps →
                (∃ (tau : ℝ),
                    (1 < tau ∧
                        IsIntegral ℤ tau ∧
                          (∀ (z : ℂ),
                              (Polynomial.aeval z : Polynomial ℚ → ℂ) (minpoly ℚ tau) = 0 →
                                z ≠ (↑tau : ℂ) → ‖z‖ ≤ 1) ∧
                            (∃ (z : ℂ),
                                (Polynomial.aeval z : Polynomial ℚ → ℂ) (minpoly ℚ tau) =
                                    0 ∧
                                  ‖z‖ = 1) ∧
                              (Polynomial.aeval (↑tau : ℂ)⁻¹ : Polynomial ℚ → ℂ)
                                  (minpoly ℚ tau) =
                                0) ∧
                      alpha - eps < tau ∧ tau < alpha) ∧
                  ∃ (tau : ℝ),
                    (1 < tau ∧
                        IsIntegral ℤ tau ∧
                          (∀ (z : ℂ),
                              (Polynomial.aeval z : Polynomial ℚ → ℂ) (minpoly ℚ tau) = 0 →
                                z ≠ (↑tau : ℂ) → ‖z‖ ≤ 1) ∧
                            (∃ (z : ℂ),
                                (Polynomial.aeval z : Polynomial ℚ → ℂ) (minpoly ℚ tau) =
                                    0 ∧
                                  ‖z‖ = 1) ∧
                              (Polynomial.aeval (↑tau : ℂ)⁻¹ : Polynomial ℚ → ℂ)
                                  (minpoly ℚ tau) =
                                0) ∧
                      alpha < tau ∧ tau < alpha + eps :=
  _root_.SalemTheorem.salem_theorem
