/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutTimes
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cut arithmetic for the six pieces of the restored connector. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The gap formula is independent of the two heights and of the choice of origin. -/
theorem restore_cut_gap (L : ℕ) (r : ℝ) (O : Vertex 1) (a b y w : ℤ) :
    scaledU O r (cutSite L b w) - scaledU O r (cutSite L a y) =
      ((b - a : ℤ) : ℝ) * L / r := by
  simp only [scaledU, cutSite, vtx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← sub_div]
  congr 1
  ring

/-- Ordering times at cuts is equivalent to ordering their layer indices. -/
theorem restore_cut_le_iff_time {L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr : 0 < r)
    (O : Vertex 1) (a b y w : ℤ) :
    scaledU O r (cutSite L a y) ≤ scaledU O r (cutSite L b w) ↔ a ≤ b := by
  rw [restore_scaledU_le_iff O _ _ hr]
  exact mul_le_mul_iff_left₀ (by omega : (0 : ℤ) < L)

/-- The cut denoting a relative time is carried to the corresponding cut at the other site. -/
theorem restore_scaledCut_shift (L : ℕ) (r u : ℝ) (o o' : Site) :
    scaledCut L r o u + ((o'.1 : ℤ) - o.1) = scaledCut L r o' u := by
  unfold scaledCut
  omega

end FPPCurvature
