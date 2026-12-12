/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

/- Modified from the C145 v0.6 release for Lean Pool's pinned toolchain. -/

module

public import LeanPool.C145.C145N6HelmertFrame
import LeanPool.C145.C145N6LiteralSymmetry

/-!
# Realization of the six-vertex tensor data by physical frames.
-/

@[expose] public section
noncomputable section
namespace C145N6Frame
open scoped BigOperators

theorem physical_tensor_feature_sum (i j k : Fin 6) :
    C145PhysicalFrame.T frame overlap i j k = ∑ v, feature v i * feature v j * feature v k := by
  simp only [C145PhysicalFrame.T, C145PhysicalFrame.C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [← overlap_frame_feature, ← overlap_frame_feature, ← overlap_frame_feature]
  ring

-- The modal scale does not depend on the vertex. Evaluate the integer Helmert
-- products before multiplying by the common scale of the tensor entry.
private theorem feature_tensor_factor (i j k : Fin 6) :
    (∑ v, feature v i * feature v j * feature v k) =
      (∑ v, helmert v i * helmert v j * helmert v k) *
        (numerator i / (101 * gramWeight i) * (numerator j / (101 * gramWeight j)) *
          (numerator k / (101 * gramWeight k))) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  simp only [feature, div_eq_mul_inv]
  ring

private theorem physical_tensor_swap_last (i j k : Fin 6) :
    C145PhysicalFrame.T frame overlap i j k = C145PhysicalFrame.T frame overlap i k j := by
  simp only [physical_tensor_feature_sum]
  exact Finset.sum_congr rfl fun v _ => mul_right_comm (feature v i) (feature v j) (feature v k)

private theorem helmert_tensor_entry_ordered (i j k : Fin 6) (hij : i ≤ j) (hjk : j ≤ k) :
    C145PhysicalFrame.T frame overlap i j k = C145N6Literal.baseTensor i j k := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals fin_cases k <;> try contradiction
  all_goals
    rw [physical_tensor_feature_sum, feature_tensor_factor]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, helmert, numerator, gramWeight,
      C145N6Literal.baseTensor, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ']
    norm_num1

private theorem helmert_tensor_entry (i j k : Fin 6) :
    C145PhysicalFrame.T frame overlap i j k = C145N6Literal.baseTensor i j k :=
  C145N6Literal.of_ordered_triples
    (fun x y z h => by
      rw [C145.H2.physical_input_symmetry frame overlap x y z,
        C145N6Literal.baseTensor_swap_first x y z]
      exact h)
    (fun x y z h => by
      rw [physical_tensor_swap_last x y z, C145N6Literal.baseTensor_swap_last x y z]
      exact h)
    helmert_tensor_entry_ordered i j k

theorem actual_tensor_slice_0 (j k : Fin 6) :
    C145PhysicalFrame.T frame overlap 0 j k = C145N6Literal.baseTensor 0 j k :=
  helmert_tensor_entry 0 j k

theorem actual_tensor_slice_1 (j k : Fin 6) :
    C145PhysicalFrame.T frame overlap 1 j k = C145N6Literal.baseTensor 1 j k :=
  helmert_tensor_entry 1 j k

theorem actual_tensor_slice_2 (j k : Fin 6) :
    C145PhysicalFrame.T frame overlap 2 j k = C145N6Literal.baseTensor 2 j k :=
  helmert_tensor_entry 2 j k

theorem actual_tensor_slice_3 (j k : Fin 6) :
    C145PhysicalFrame.T frame overlap 3 j k = C145N6Literal.baseTensor 3 j k :=
  helmert_tensor_entry 3 j k

theorem actual_tensor_slice_4 (j k : Fin 6) :
    C145PhysicalFrame.T frame overlap 4 j k = C145N6Literal.baseTensor 4 j k :=
  helmert_tensor_entry 4 j k

theorem actual_tensor_slice_5 (j k : Fin 6) :
    C145PhysicalFrame.T frame overlap 5 j k = C145N6Literal.baseTensor 5 j k :=
  helmert_tensor_entry 5 j k

theorem actual_tensor_saved_base : C145PhysicalFrame.T frame overlap = C145N6Literal.baseTensor :=
  by
  funext i j k
  fin_cases i
  · exact actual_tensor_slice_0 j k
  · exact actual_tensor_slice_1 j k
  · exact actual_tensor_slice_2 j k
  · exact actual_tensor_slice_3 j k
  · exact actual_tensor_slice_4 j k
  · exact actual_tensor_slice_5 j k

/-- The saved literal witness has an actual calibrated orthonormal-frame realization.
This is not a graph or differential-equation realization theorem. -/
theorem saved_frame_response_unique (μ : ℝ) (Q : Fin 6 → Fin 6 → ℝ)
    (hQ : C145PhysicalFrame.ColumnOrthonormal Q)
    (hground : ∀ v, Q v 0 = 1 / Real.sqrt 6)
    (hresponse : C145.H2.SamePositive (C145.H2.fullRates μ C145N6.rates)
      (C145PhysicalFrame.T frame overlap) (C145PhysicalFrame.T Q overlap)) :
    C145PhysicalFrame.T Q overlap = C145N6Literal.baseTensor := by
  exact C145N6.physical_saved_base_unique μ frame Q overlap (1 / Real.sqrt 6)
    frame_orthonormal hQ overlap_nonzero frame_ground hground overlap_square
    actual_tensor_saved_base hresponse

end C145N6Frame

end
