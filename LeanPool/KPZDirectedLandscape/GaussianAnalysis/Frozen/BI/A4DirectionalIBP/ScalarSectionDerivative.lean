/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Scalar section derivative -/

@[expose] public section

open Filter
open scoped Topology

namespace GaussianAnalysis

/-- The derivative of a test function in its scalar coordinate, set to zero if absent. -/
noncomputable def scalarSectionDerivative {R : Type*} (q : ℝ × R → ℝ) (z : ℝ × R) : ℝ := by
  classical
  exact
    if hc : ∃ l : ℝ,
        Tendsto
          (fun n : ℕ =>
            (q (z.1 + ((n : ℝ) + 1)⁻¹, z.2) - q z) / ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 l)
    then Classical.choose hc
    else 0

end GaussianAnalysis

end
