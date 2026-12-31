/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.L1Norm
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate bounds for crossing endpoints and prescribed short connections. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem compact_l1Norm_sub (x y : Vertex 1) :
    (l1Norm (y - x) : ℝ) = |(y.1 : ℝ) - x.1| + |(y.2 0 : ℝ) - x.2 0| := by
  have h : (l1Norm (y - x) : ℤ) = |y.1 - x.1| + |y.2 0 - x.2 0| := by
    simp only [l1Norm, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Nat.cast_add,
      Int.natCast_natAbs, Fin.sum_univ_one]
  exact_mod_cast h

theorem compact_exists_short_path (x y : Vertex 1) :
    ∃ γ : (latticeGraph 1).Walk x y, γ.IsPath ∧ γ.length ≤ l1Norm (y - x) + 2 := by
  let a := min x.1 y.1
  let b := max x.1 y.1 + 2
  have ha : a + 2 ≤ b := add_le_add_left ((min_le_left x.1 y.1).trans (le_max_left x.1 y.1)) 2
  have hx : InStrip a b x := ⟨min_le_left .., (le_max_left x.1 y.1).trans (by dsimp [b]; omega)⟩
  have hy : InStrip a b y := ⟨min_le_right .., (le_max_right x.1 y.1).trans (by dsimp [b]; omega)⟩
  obtain ⟨p, _, hp, hlen⟩ := exists_isStripWalk_isPath_length_le ha hx hy
  exact ⟨p, hp, hlen⟩

theorem compact_tangentLine_apply (μ : PtNorm 1) (t p : ℝ) (x y : Vertex 1) :
    tangentLine μ t p (y - x) =
      slopeCost μ t * ((y.1 : ℝ) - x.1) +
        p * (((y.2 0 : ℝ) - x.2 0) - t * ((y.1 : ℝ) - x.1)) := by
  change _ * (↑(y.1 - x.1) : ℝ) + p * (↑(y.2 0 - x.2 0) - t * ↑(y.1 - x.1)) = _
  simp only [Int.cast_sub]

theorem compact_slopeCost_upper (μ : PtNorm 1) (t T : ℝ) (ht : |t| ≤ T) :
    |slopeCost μ t| ≤ slopeCost μ 0 + μ.val (pt2 0 1) * T := by
  rw [abs_of_nonneg (show 0 ≤ slopeCost μ t from apply_nonneg _ _)]
  have h := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans
    (abs_slopeCost_sub_le μ t 0)
  rw [sub_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_left ht (show 0 ≤ μ.val (pt2 0 1) from apply_nonneg _ _)]

theorem compact_tangentLine_sub_bound (μ : PtNorm 1) {t : ℝ} (ht : |t| ≤ 5 / 4) (x y : Vertex 1) :
    |tangentLine μ t (deriv (slopeCost μ) t) (y - x)| ≤
      (slopeCost μ 0 + 4 * μ.val (pt2 0 1)) * l1Norm (y - x) := by
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  have hg : 0 ≤ slopeCost μ 0 := apply_nonneg _ _
  let a := |(y.1 : ℝ) - x.1|
  let b := |(y.2 0 : ℝ) - x.2 0|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hta : |t| * a ≤ (5 / 4) * a := mul_le_mul_of_nonneg_right ht ha
  have hp : |deriv (slopeCost μ) t| ≤ L := powTree_abs_deriv_le μ t
  rw [compact_tangentLine_apply, compact_l1Norm_sub x y]
  change _ ≤ (slopeCost μ 0 + 4 * L) * (a + b)
  calc
    _ ≤ |slopeCost μ t| * a + |deriv (slopeCost μ) t| * (b + |t| * a) := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
      exact (abs_sub _ _).trans_eq (by rw [abs_mul])
    _ ≤ (slopeCost μ 0 + L * (5 / 4)) * a + L * (b + (5 / 4) * a) := by
      gcongr
      exact compact_slopeCost_upper μ t _ ht
    _ ≤ _ := by nlinarith only [mul_nonneg hg hb, mul_nonneg hL ha, mul_nonneg hL hb]

end FPPCurvature
