/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Geometry.Meeting
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.Rebase
import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.RayGlue

/-! # Common vertices on actual parametrized roads

No simple-path or unique-path
hypothesis is imposed on the road.
-/

public section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.Strict.R415.P1

theorem walkPoint_int (R : ParametrizedWalk) (i : ℤ) :
    walkPoint R i = toPlane (R.val.1 i) := by
  simp only [walkPoint, Int.floor_intCast, sub_self, sub_zero, one_smul, zero_smul, add_zero]

theorem road_clock_int_atBot (R : ParametrizedWalk) :
    Tendsto (fun i : ℤ => R.val.2 i) atBot atBot :=
  (clock_atBot R).comp (tendsto_intCast_atBot_iff.mpr tendsto_id)

theorem road_clock_int_atTop (R : ParametrizedWalk) :
    Tendsto (fun i : ℤ => R.val.2 i) atTop atTop :=
  (clock_atTop R).comp tendsto_intCast_atTop_atTop

/-- Actual roads tracking nonparallel directions have a common vertex occurrence. -/
theorem roads_meet_of_norm_tracking (R S : ParametrizedWalk) (a b : Plane) (C D : ℝ)
    (hdet : a 0 * b 1 - a 1 * b 0 ≠ 0)
    (hR : ∀ v : ℝ, ‖walkPoint R v - R.val.2 v • a‖ ≤ C)
    (hS : ∀ v : ℝ, ‖walkPoint S v - S.val.2 v • b‖ ≤ D) :
    ∃ i j : ℤ, R.val.1 i = S.val.1 j := by
  have hR' (i : ℤ) : |(R.val.1 i).1 - a 0 * R.val.2 i| ≤ C ∧
      |(R.val.1 i).2 - a 1 * R.val.2 i| ≤ C := by
    constructor
    · have h := (PiLp.norm_apply_le (walkPoint R i - R.val.2 i • a) 0).trans (hR i)
      simpa only [walkPoint_int, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        toPlane, Matrix.cons_val_zero, Real.norm_eq_abs, mul_comm] using h
    · have h := (PiLp.norm_apply_le (walkPoint R i - R.val.2 i • a) 1).trans (hR i)
      simpa only [walkPoint_int, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        toPlane, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, mul_comm] using h
  have hS' (i : ℤ) : |(S.val.1 i).1 - b 0 * S.val.2 i| ≤ D ∧
      |(S.val.1 i).2 - b 1 * S.val.2 i| ≤ D := by
    constructor
    · have h := (PiLp.norm_apply_le (walkPoint S i - S.val.2 i • b) 0).trans (hS i)
      simpa only [walkPoint_int, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        toPlane, Matrix.cons_val_zero, Real.norm_eq_abs, mul_comm] using h
    · have h := (PiLp.norm_apply_le (walkPoint S i - S.val.2 i • b) 1).trans (hS i)
      simpa only [walkPoint_int, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        toPlane, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, mul_comm] using h
  apply twoSided_meet_of_tracking R.val.1 S.val.1 _ _ (fun i => R.val.2 i) (fun i => S.val.2 i)
    (road_clock_int_atBot R) (road_clock_int_atTop R)
    (road_clock_int_atBot S) (road_clock_int_atTop S) (a 0, a 1) (b 0, b 1) C D hdet hR' hS'
  · intro i
    rw [← Glue.grid_eq_squareLattice]
    exact R.property.1 i
  · intro i
    rw [← Glue.grid_eq_squareLattice]
    exact S.property.1 i

end AhlbergHoffman.Strict.R415.P1
