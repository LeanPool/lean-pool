/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.IntegerGridLabels

/-!
# The C19 comparison spectrum is a three-dimensional integer ball

The factor in the quadratic threshold is the C19 second moment already
proved from the native action. This file relates the same integer triples
to points in the Euclidean unit ball at integer radius.
-/

@[expose] public section

namespace WeylC19

open Filter Pointwise
open scoped Topology
noncomputable section

/-- Scaling an integer triple into the unit ball is equivalent to the
ordinary sum-of-three-squares radius test. -/
theorem integer_grid_point_ball_iff (N : ℕ) [NeZero N]
    (label : Fin 3 → ℤ) :
    integerGridPoint N label ∈ unitIntegerBall ↔
      (((label 0 : ℤ) : ℝ) ^ 2 +
        ((label 1 : ℤ) : ℝ) ^ 2 +
        ((label 2 : ℤ) : ℝ) ^ 2) ≤ (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  rw [mem_unit_integer_ball_iff]
  change (((label 0 : ℤ) : ℝ) / (N : ℝ)) ^ 2 +
      (((label 1 : ℤ) : ℝ) / (N : ℝ)) ^ 2 +
      (((label 2 : ℤ) : ℝ) / (N : ℝ)) ^ 2 ≤ 1 ↔ _
  have hrearrange :
      (((label 0 : ℤ) : ℝ) / (N : ℝ)) ^ 2 +
        (((label 1 : ℤ) : ℝ) / (N : ℝ)) ^ 2 +
        (((label 2 : ℤ) : ℝ) / (N : ℝ)) ^ 2 =
      ((((label 0 : ℤ) : ℝ) ^ 2 +
        ((label 1 : ℤ) : ℝ) ^ 2 +
        ((label 2 : ℤ) : ℝ) ^ 2) / (N : ℝ) ^ 2) := by
    ring
  rw [hrearrange, div_le_iff₀ (sq_pos_of_pos hNpos), one_mul]

/-- The native-derived quadratic box coefficient converts the C19
continuum comparison predicate into that same integer-ball test. -/
theorem box_stiffness_ball_iff (boxLength : ℝ) (hbox : 0 < boxLength)
    (N : ℕ) [NeZero N] (label : Fin 3 → ℤ) :
    integerBoxStiffness boxLength label ≤
      (12 * (2 * Real.pi / boxLength) ^ 2) * (N : ℝ) ^ 2 ↔
        integerGridPoint N label ∈ unitIntegerBall := by
  rw [integer_grid_point_ball_iff]
  have hq : 0 < 12 * (2 * Real.pi / boxLength) ^ 2 := by positivity
  change (12 * (2 * Real.pi / boxLength) ^ 2) *
      (((label 0 : ℤ) : ℝ) ^ 2 +
        ((label 1 : ℤ) : ℝ) ^ 2 +
        ((label 2 : ℤ) : ℝ) ^ 2) ≤
      (12 * (2 * Real.pi / boxLength) ^ 2) * (N : ℝ) ^ 2 ↔ _
  exact (mul_le_mul_iff_of_pos_left hq)

/-- At integer radius, the full comparison spectral count is precisely the
count of points in the scaled unit grid, with the C19 coefficient inherited
from the action. -/
theorem continuum_count_at_integer_radius (boxLength : ℝ)
    (hbox : 0 < boxLength) (N : ℕ) (hN : N ≠ 0) :
    continuumSpectralCount boxLength
      ((12 * (2 * Real.pi / boxLength) ^ 2) * (N : ℝ) ^ 2) =
      Nat.card (↑(unitIntegerBall ∩
        (N : ℝ)⁻¹ • (↑(Submodule.span ℤ
          (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ))) : Type) := by
  rw [scaled_grid_count_eq_integer_labels N hN]
  unfold continuumSpectralCount
  congr 1
  ext label
  exact @box_stiffness_ball_iff boxLength hbox N ⟨hN⟩ label

/-- The full continuum C19 comparison count has the three-dimensional
unit-ball coefficient along the increasing integer-radius thresholds. -/
theorem continuum_integer_radius_asymptotic (boxLength : ℝ)
    (hbox : 0 < boxLength) :
    Tendsto (fun N : ℕ =>
      (continuumSpectralCount boxLength
        ((12 * (2 * Real.pi / boxLength) ^ 2) * (N : ℝ) ^ 2) : ℝ) /
          (N : ℝ) ^ 3)
      atTop (𝓝 (Real.pi * 4 / 3)) := by
  apply Tendsto.congr' ?_ unit_integer_ball_grid_count_limit
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [continuum_count_at_integer_radius boxLength hbox N (Nat.ne_of_gt hN)]

end
end WeylC19
