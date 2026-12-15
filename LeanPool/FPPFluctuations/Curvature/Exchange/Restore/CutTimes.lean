/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Grid
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Ring

/-! Exact scaled times at the cuts used in the splice. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- An integral sixteenth of the radius gives the same scaled time at the associated cut. -/
theorem restore_time_grid_cut {L d : ℕ} (hL : (0 : ℝ) < L) (o : Site)
    {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : r = 16 * s * L) (j y : ℤ) :
    scaledU (siteVertex L d o) r (cutSite L (scaledCut L r o ((j : ℝ) / 16)) y) = (j : ℝ) / 16 := by
  apply restore_time_cut o hr
  rw [restore_grid_cut hL o hs j, add_sub_cancel_left, hs, Int.cast_mul, Int.cast_natCast]
  ring

/-- The two hole faces have scaled times equal to the negative and positive hole widths. -/
theorem restore_time_hole_faces {L d : ℕ} (o : Site)
    {r h : ℝ} (hr : 0 < r) {s : ℤ} (hs : h * r = (s : ℝ) * L) (y : ℤ) :
    scaledU (siteVertex L d o) r (cutSite L ((o.1 : ℤ) - s) y) = -h ∧
      scaledU (siteVertex L d o) r (cutSite L ((o.1 : ℤ) + s) y) = h := by
  constructor
  · apply restore_time_cut o hr
    rw [sub_sub_cancel_left, Int.cast_neg, neg_mul, neg_mul, hs]
  · apply restore_time_cut o hr
    rw [add_sub_cancel_left, hs]

/-- With a positive radius, comparisons of scaled times compare the corresponding columns. -/
theorem restore_scaledU_le_iff (o x y : Vertex 1) {r : ℝ} (hr : 0 < r) :
    scaledU o r x ≤ scaledU o r y ↔ x.1 ≤ y.1 := by
  simp only [scaledU, div_le_div_iff_of_pos_right hr, Int.cast_le, sub_le_sub_iff_right]

end FPPCurvature
