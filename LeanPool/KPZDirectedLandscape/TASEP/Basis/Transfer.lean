/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Transfers
public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Layer.Inverse2
import LeanPool.KPZDirectedLandscape.TASEP.QPower.Convolution
import Mathlib.Probability.ConditionalProbability

/-! Ordered paths in the rectangle give the geometric convolution powers after conjugation. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem bfps_rectangle_transfer_forward {N : ℕ} {L U : ℤ}
    (p q : RectanglePoint N L U)
    (h : (rectangleW : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ) p q ≠ 0) :
    p.1 < q.1 := by
  by_contra hn
  apply h
  refine ite_eq_right (fun he => hn ?_)
  change p.1.val < q.1.val
  omega

open Classical in
theorem bfps_rectangle_transfer_det_ne_zero (N : ℕ) (L U : ℤ) :
    (1 - rectangleW : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ).det ≠ 0 :=
  (forward_matrix_inverse Prod.fst rectangleW bfps_rectangle_transfer_forward).1

open Classical in
private theorem bfps_rectangle_qPower_step {L U : ℤ} (k : ℕ)
    (x y : ↥(Finset.Icc L U)) :
    (∑ z : ↥(Finset.Icc L U), if z.val < x.val then
      (2 : ℝ) ^ (z.val - y.val) * qPower k z.val y.val else 0) =
      (2 : ℝ) ^ (x.val - y.val) * qPower (k + 1) x.val y.val := by
  let f (z : ℤ) := qPower 1 x.val z * qPower k z y.val
  have hs : HasSum f (∑ z ∈ Finset.Icc L U, f z) := by
    refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
    have hx := (Finset.mem_Icc.mp x.property).2
    have hy := (Finset.mem_Icc.mp y.property).1
    rw [Finset.mem_Icc] at hz
    rcases not_and_or.mp hz with hlo | hhi
    · have hlt : z < y.val := by omega
      have hq : qPower k z y.val = 0 := by
        by_cases hk : k = 0
        · simp only [qPower, hk, ite_true, ite_eq_right hlt.ne]
        · rw [qPower, ite_eq_right hk, ite_eq_right (by omega)]
      rw [show f z = qPower 1 x.val z * qPower k z y.val from rfl, hq, mul_zero]
    · rw [show f z = qPower 1 x.val z * qPower k z y.val from rfl,
        qPower_one, ite_eq_right (by omega), zero_mul]
  have he := hs.unique (qPower_convolution 1 k x.val y.val)
  rw [Nat.add_comm 1 k] at he
  rw [← he, Finset.mul_sum, Finset.sum_subtype (Finset.Icc L U) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.val < x.val
  · rw [ite_eq_left hz]
    dsimp only [f]
    rw [qPower_one, ite_eq_left hz, ← mul_assoc, ← zpow_add₀ two_ne_zero,
      show x.val - y.val + (z.val - x.val) = z.val - y.val by omega]
  · simp only [f, qPower_one, ite_eq_right hz, zero_mul, mul_zero]

open Classical in
private theorem bfps_rectangle_transfer_pow {N : ℕ} {L U : ℤ} (k : ℕ)
    (p q : RectanglePoint N L U) :
    (rectangleW ^ k : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ) p q =
      if p.1.val + k = q.1.val then
        (2 : ℝ) ^ (p.2.val - q.2.val) * qPower k p.2.val q.2.val
      else 0 := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero, Nat.add_zero, Matrix.one_apply, qPower, ite_true]
    by_cases h : p = q
    · subst q
      simp only [ite_true, sub_self, zpow_zero, one_mul]
    · rw [ite_eq_right h]
      by_cases hl : p.1.val = q.1.val
      · have hz : p.2.val ≠ q.2.val := fun he => h (Prod.ext (Fin.ext hl) (Subtype.ext he))
        rw [ite_eq_left hl, ite_eq_right hz, mul_zero]
      · rw [ite_eq_right hl]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : p.1.val + (k + 1) = q.1.val
    · rw [ite_eq_left h]
      let m : Fin N := ⟨p.1.val + 1, by have := q.1.isLt; omega⟩
      have hm : p.1.val + 1 = m.val := rfl
      have hq : m.val + k = q.1.val := by dsimp [m]; omega
      rw [Finset.sum_eq_single m]
      · simp only [rectangleW, hm, true_and, ih, hq, ite_true, ite_mul, one_mul, zero_mul]
        exact bfps_rectangle_qPower_step k p.2 q.2
      · intro n _ hn
        have hne : p.1.val + 1 ≠ n.val := fun he => hn (Fin.ext he.symm)
        simp only [rectangleW, hne, false_and, ite_false, zero_mul, Finset.sum_const_zero]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases hn : p.1.val + 1 = n.val
      · have hq : n.val + k ≠ q.1.val := by omega
        simp only [ih, hq, ite_false, mul_zero]
      · simp only [rectangleW, hn, false_and, ite_false, zero_mul]

open Classical in
theorem bfps_rectangle_ordered_part {N : ℕ} {L U : ℤ} (p q : RectanglePoint N L U) :
    (1 - (1 - rectangleW)⁻¹ : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ) p q =
      -((2 : ℝ) ^ (p.2.val - q.2.val) *
        (if p.1 < q.1 then qPower (q.1.val - p.1.val) p.2.val q.2.val else 0)) := by
  have hp := p.1.isLt
  have hq := q.1.isLt
  have hinv := (forward_matrix_inverse Prod.fst (rectangleW (N := N) (L := L) (U := U))
    bfps_rectangle_transfer_forward).2
  rw [Matrix.sub_apply, hinv, Matrix.sum_apply]
  by_cases hn : p.1 < q.1
  · have hval : p.1.val < q.1.val := hn
    have hne : p ≠ q := fun he => hn.ne (congrArg Prod.fst he)
    rw [Matrix.one_apply, ite_eq_right hne, ite_eq_left hn, zero_sub,
      Finset.sum_eq_single (q.1.val - p.1.val)]
    · rw [bfps_rectangle_transfer_pow, ite_eq_left (by omega)]
    · intro k _ hk
      rw [bfps_rectangle_transfer_pow, ite_eq_right (by omega)]
    · intro hk
      exact (hk (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hn, mul_zero, neg_zero]
    have hn' : ¬ p.1.val < q.1.val := hn
    rw [Finset.sum_eq_single 0, pow_zero, sub_self]
    · intro k _ hk
      rw [bfps_rectangle_transfer_pow, ite_eq_right (by omega)]
    · intro hk
      exact (hk (Finset.mem_range.mpr (by omega))).elim

end KPZDirectedLandscape.TASEP
