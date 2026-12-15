/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! The cuts used by the frame are inside the range of the witness estimates. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Rounding a scaled cut between `-2` and `2` moves it by at most one layer. -/
theorem restore_cut_in_witness_window {L : ℕ} (hL : 1 ≤ L) (o : Site) {r u : ℝ}
    (hr : 0 < r) (hspacing : (L : ℝ) / r ≤ 1) (hu : |u| ≤ 2) :
    |((scaledCut L r o u - o.1 : ℤ) : ℝ) * L| ≤ 3 * r := by
  have hc := sep_scaledCut_bounds hL o hr u
  have hdiv : |(((scaledCut L r o u - o.1 : ℤ) : ℝ) * L) / r| ≤ 3 :=
    abs_le.mpr ⟨by linarith only [hc.1, (abs_le.mp hu).1, hspacing],
      by linarith only [hc.2, (abs_le.mp hu).2]⟩
  rwa [abs_div, abs_of_pos hr, div_le_iff₀ hr] at hdiv

end FPPCurvature
