/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Recurrence
import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Recurrence2
import Mathlib.Probability.ConditionalProbability

/-! A columnwise backward difference certifies a simultaneous change of virtual rows. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- On each level, subtracting the propagated preceding column leaves its value at the
right boundary. Multiplication by the birth matrix copies that value to the whole level. -/
theorem virtual_columns_mul_sub {N : ℕ} {L U : ℤ}
    (F : Fin N → Fin N → ℤ → ℝ)
    (hzero : ∀ i n, n.val = 0 → ∀ x, F i n x = F i n U)
    (hsucc : ∀ i m n, m.val + 1 = n.val → ∀ z, F i n (z - 1) - F i n z = F i m z) :
    let Q : Matrix (Fin N) (RectanglePoint N L U) ℝ := Matrix.of fun i p => F i p.1 p.2.val
    let T : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i n => F i n U
    Q * (1 - rectangleW) = T * rectangleB := by
  dsimp only
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext i p
  rw [virtual_mul_birth_apply, Matrix.sub_apply]
  simp only [Matrix.of_apply]
  by_cases hp : p.1.val = 0
  · rw [virtual_mul_transfer_zero _ i p hp, sub_zero]
    exact hzero i p.1 hp p.2.val
  · let m : Fin N := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
    have hm : m.val + 1 = p.1.val := by dsimp [m]; omega
    rw [virtual_mul_transfer_succ _ i m p hm (F i m) (fun _ => rfl)]
    rw [virtual_sum_backward_difference _ _ (hsucc i m p.1 hm)
      (Finset.mem_Icc.mp p.2.property).2]
    exact sub_sub_cancel _ _

open Classical in
/-- The right-boundary values are the coefficients of the single row operation on
the raw inverse transfer, simultaneously at every level. -/
theorem virtual_rebase_eq_boundary_mul {N : ℕ} {L U : ℤ}
    (F : Fin N → Fin N → ℤ → ℝ)
    (hzero : ∀ i n, n.val = 0 → ∀ x, F i n x = F i n U)
    (hsucc : ∀ i m n, m.val + 1 = n.val → ∀ z, F i n (z - 1) - F i n z = F i m z) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    (Matrix.of (fun i n => F i n U) * (rectangleB * D⁻¹) :
        Matrix (Fin N) (RectanglePoint N L U) ℝ) =
      Matrix.of fun i p => F i p.1 p.2.val := by
  let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
  let Q : Matrix (Fin N) (RectanglePoint N L U) ℝ := Matrix.of fun i p => F i p.1 p.2.val
  let T : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i n => F i n U
  have hQT : Q * D = T * rectangleB := virtual_columns_mul_sub F hzero hsucc
  change T * (rectangleB * D⁻¹) = Q
  calc
    T * (rectangleB * D⁻¹) = (Q * D) * D⁻¹ := by rw [hQT, Matrix.mul_assoc]
    _ = Q := by rw [Matrix.mul_assoc, virtual_rectangle_right_inverse N L U, Matrix.mul_one]

end KPZDirectedLandscape.TASEP
