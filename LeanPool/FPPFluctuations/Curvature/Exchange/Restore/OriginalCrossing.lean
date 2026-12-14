/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import Mathlib.Tactic.Linarith

/-! Specialization of the joined crossing test to the cut span of the restored hole. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Apply the joined test when the hole has physical width `2 * h * r`. -/
theorem restore_original_hole_crossing
    {μ : PtNorm 1} {t r h Cr : ℝ} {L : ℕ} {a b y w : ℤ} {ω : Config 1}
    (hr : 0 < r) (hh : h < 1 / 16)
    (hlen : ((b : ℝ) - a) * L = 2 * h * r)
    (hcross : ((b : ℝ) - a) * L ≤ r →
      ∃ q : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w),
        IsLayeredWalk L a b q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤
          Cr * ((((b : ℝ) - a) * L) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) :
    ∃ q : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w),
      IsLayeredWalk L a b q ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤
        Cr * (2 * h) ^ (1 / 20 : ℝ) * scaleR μ r t := by
  have hspan : ((b : ℝ) - a) * L ≤ r := by
    rw [hlen]
    exact mul_le_of_le_one_left hr.le (by linarith only [hh])
  obtain ⟨q, hq, hc⟩ := hcross hspan
  exact ⟨q, hq, by simpa only [hlen, mul_div_cancel_right₀ _ hr.ne'] using hc⟩

end FPPCurvature
