/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Transfers
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Layer.Inverse2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ConditionalProbability

/-! The birth block and the one-layer transfer on a finite rectangle. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem virtual_rectangle_right_inverse (N : ℕ) (L U : ℤ) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    D * D⁻¹ = 1 := by
  dsimp only
  apply Matrix.mul_nonsing_inv
  refine isUnit_iff_ne_zero.mpr (forward_matrix_inverse Prod.fst rectangleW ?_).1
  intro p q hpq
  by_contra h
  have hn : ¬ (p.1.val + 1 = q.1.val ∧ q.2.val < p.2.val) := by
    intro he
    apply h
    change p.1.val < q.1.val
    omega
  exact hpq (ite_eq_right hn)

open Classical in
theorem virtual_mul_birth_apply {N : ℕ} {L U : ℤ} (T : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (p : RectanglePoint N L U) :
    ((T * rectangleB) : Matrix (Fin N) (RectanglePoint N L U) ℝ) i p = T i p.1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p.1]
  · simp only [rectangleB, eq_self, ite_true, mul_one]
  · intro j _ hj
    simp only [rectangleB, ite_eq_right hj, mul_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

open Classical in
private theorem virtual_sum_sites {L U : ℤ} (x : ↥(Finset.Icc L U)) (f : ℤ → ℝ) :
    (∑ z : ↥(Finset.Icc L U), if x.val < z.val then f z.val else 0) =
      ∑ z ∈ Finset.Ioc x.val U, f z := by
  classical
  rw [← Finset.sum_subtype (Finset.Icc L U) (fun _ => Iff.rfl)
    (fun z => if x.val < z then f z else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext z
  have hx := (Finset.mem_Icc.mp x.property).1
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega

open Classical in
theorem virtual_mul_transfer_succ {N : ℕ} {L U : ℤ}
    (A : Matrix (Fin N) (RectanglePoint N L U) ℝ) (i n : Fin N)
    (p : RectanglePoint N L U) (hn : n.val + 1 = p.1.val) (f : ℤ → ℝ)
    (hf : ∀ z : ↥(Finset.Icc L U), A i (n, z) = f z.val) :
    ((A * rectangleW) : Matrix (Fin N) (RectanglePoint N L U) ℝ) i p = ∑ z ∈ Finset.Ioc p.2.val U,
      f z := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single n]
  · simp only [rectangleW, hn, true_and, mul_ite, mul_one, mul_zero, hf]
    exact virtual_sum_sites p.2 f
  · intro j _ hj
    have hne : j.val + 1 ≠ p.1.val := by
      intro h
      exact hj (Fin.ext (by omega))
    simp only [rectangleW, hne, false_and, ite_false, mul_zero, Finset.sum_const_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

open Classical in
theorem virtual_mul_transfer_zero {N : ℕ} {L U : ℤ}
    (A : Matrix (Fin N) (RectanglePoint N L U) ℝ) (i : Fin N)
    (p : RectanglePoint N L U) (hp : p.1.val = 0) :
    ((A * rectangleW) : Matrix (Fin N) (RectanglePoint N L U) ℝ) i p = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro q _
  have hn : q.1.val + 1 ≠ p.1.val := by omega
  simp only [rectangleW, hn, false_and, ite_false, mul_zero]

end KPZDirectedLandscape.TASEP
