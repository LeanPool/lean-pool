/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RightHit.RightWalk
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Summing the strict right overshoot by its nonnegative excess over the first overshoot site. -/

public section

namespace KPZDirectedLandscape.TASEP

/-- The rightward jump mass at the sites strictly above a barrier at or above the start. -/
theorem right_hit_hasSum_geometric_tail {z b : ℤ} (hz : z ≤ b) :
    HasSum (fun k : ℕ => qPower 1 (b + ((k : ℤ) + 1)) z) ((2 : ℝ) ^ (z - b)) := by
  refine (hasSum_geometric_two' ((2 : ℝ) ^ (z - b))).congr_fun ?_
  intro k
  rw [qPower_one, ite_eq_left (by omega),
    show z - (b + ((k : ℤ) + 1)) = (z - b) - ((k + 1 : ℕ) : ℤ) by omega,
    zpow_sub₀ (show (2 : ℝ) ≠ 0 by norm_num), zpow_natCast, pow_succ',
    div_mul_eq_div_div]

end KPZDirectedLandscape.TASEP
