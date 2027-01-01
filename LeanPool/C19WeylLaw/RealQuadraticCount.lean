/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.RealGridLabels

/-!
# Full real-radius comparison spectrum

The C19 quadratic coefficient converts every real-radius ball into a
spectral threshold. This identifies the full integer-label comparison
count with Mathlib's real-scale lattice count at every positive radius.
-/

@[expose] public section

namespace WeylC19

open Filter Pointwise
open scoped Topology
noncomputable section

/-- The action-derived quadratic threshold and the real-radius ball
select the same integer triples. -/
theorem real_grid_point_ball_iff (r : ℝ) (hr : 0 < r)
    (label : Fin 3 → ℤ) :
    realGridPoint r label ∈ unitIntegerBall ↔
      (((label 0 : ℤ) : ℝ) ^ 2 +
        ((label 1 : ℤ) : ℝ) ^ 2 +
        ((label 2 : ℤ) : ℝ) ^ 2) ≤ r ^ 2 := by
  rw [mem_unit_integer_ball_iff]
  change (((label 0 : ℤ) : ℝ) / r) ^ 2 +
      (((label 1 : ℤ) : ℝ) / r) ^ 2 +
      (((label 2 : ℤ) : ℝ) / r) ^ 2 ≤ 1 ↔ _
  have hrearrange :
      (((label 0 : ℤ) : ℝ) / r) ^ 2 +
        (((label 1 : ℤ) : ℝ) / r) ^ 2 +
        (((label 2 : ℤ) : ℝ) / r) ^ 2 =
      ((((label 0 : ℤ) : ℝ) ^ 2 +
        ((label 1 : ℤ) : ℝ) ^ 2 +
        ((label 2 : ℤ) : ℝ) ^ 2) / r ^ 2) := by ring
  rw [hrearrange, div_le_iff₀ (sq_pos_of_pos hr), one_mul]

theorem real_box_stiffness_ball_iff (boxLength : ℝ)
    (hbox : 0 < boxLength) (r : ℝ) (hr : 0 < r)
    (label : Fin 3 → ℤ) :
    integerBoxStiffness boxLength label ≤
      (12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2 ↔
        realGridPoint r label ∈ unitIntegerBall := by
  rw [real_grid_point_ball_iff r hr]
  have hq : 0 < 12 * (2 * Real.pi / boxLength) ^ 2 := by positivity
  change (12 * (2 * Real.pi / boxLength) ^ 2) *
      (((label 0 : ℤ) : ℝ) ^ 2 +
        ((label 1 : ℤ) : ℝ) ^ 2 +
        ((label 2 : ℤ) : ℝ) ^ 2) ≤
      (12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2 ↔ _
  exact (mul_le_mul_iff_of_pos_left hq)

/-- No cutoff or degeneracy factor is inserted: the full comparison
spectrum is exactly the ball count at every positive real radius. -/
theorem continuum_count_at_real_radius (boxLength : ℝ)
    (hbox : 0 < boxLength) (r : ℝ) (hr : 0 < r) :
    continuumSpectralCount boxLength
      ((12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2) =
      Nat.card (↑(unitIntegerBall ∩
        r⁻¹ • (↑(Submodule.span ℤ
          (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ))) : Type) := by
  rw [real_scaled_grid_count_eq_integer_labels r hr.ne']
  unfold continuumSpectralCount
  congr 1
  ext label
  exact real_box_stiffness_ball_iff boxLength hbox r hr label

/-- The complete continuum comparison count has the three-dimensional
C19 coefficient for arbitrary large real radii. -/
theorem continuum_real_radius_asymptotic (boxLength : ℝ)
    (hbox : 0 < boxLength) :
    Tendsto (fun r : ℝ =>
      (continuumSpectralCount boxLength
        ((12 * (2 * Real.pi / boxLength) ^ 2) * r ^ 2) : ℝ) /
          r ^ 3)
      atTop (𝓝 (Real.pi * 4 / 3)) := by
  apply Tendsto.congr' ?_ unit_integer_ball_real_grid_count_limit
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [continuum_count_at_real_radius boxLength hbox r hr]

end
end WeylC19
