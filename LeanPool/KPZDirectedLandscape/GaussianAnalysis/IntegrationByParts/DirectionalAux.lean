/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.IntegrationByParts.Directional

/-! # Smooth Gaussian cutoffs for compact Stein tests -/

@[expose] public section
namespace GaussianAnalysis

open scoped ContDiff in
/-- The [BI-5.1] cutoffs, with their properties expanded for compact Stein tests. -/
theorem exists_gaussian_cutoffs_aux :
    ∃ C : ℝ, 0 < C ∧ ∃ χ : ℕ → ℝ → ℝ, ∀ n : ℕ, 1 ≤ n →
      ContDiff ℝ ∞ (χ n) ∧
      (∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ x, |x| ≤ (n : ℝ) → χ n x = 1) ∧
      (∀ x, 2 * (n : ℝ) ≤ |x| → χ n x = 0) ∧
      (∀ x, |deriv (χ n) x| ≤ C / (n : ℝ)) ∧
      (∀ x, |x| ≤ (n : ℝ) ∨ 2 * (n : ℝ) ≤ |x| → deriv (χ n) x = 0) := by
  exact exists_smooth_gaussian_cutoffs_provider

end GaussianAnalysis
end
