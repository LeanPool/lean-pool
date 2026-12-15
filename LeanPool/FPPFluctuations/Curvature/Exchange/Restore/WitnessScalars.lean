/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Read the individual bounds on witness heights and costs from their joint estimate. -/

public section

namespace FPPCurvature

/-- Each witness quantity is bounded by the joint absolute-value estimate. -/
theorem restore_witness_scalar_estimates {X Z Y Q K : ℝ} (hQ : 0 < Q)
    (h : |X| / Q + |Z| / Q + |Y| ≤ K) :
    |Y| ≤ K ∧ -(K * Q) ≤ X ∧ -(K * Q) ≤ Z := by
  have hx := div_nonneg (abs_nonneg X) hQ.le
  have hz := div_nonneg (abs_nonneg Z) hQ.le
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h, hx, hz]
  · have hb : |X| / Q ≤ K := by linarith only [h, hz, abs_nonneg Y]
    exact (abs_le.mp ((div_le_iff₀ hQ).mp hb)).1
  · have hb : |Z| / Q ≤ K := by linarith only [h, hx, abs_nonneg Y]
    exact (abs_le.mp ((div_le_iff₀ hQ).mp hb)).1

end FPPCurvature
