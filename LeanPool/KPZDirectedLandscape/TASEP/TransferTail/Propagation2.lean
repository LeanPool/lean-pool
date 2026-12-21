/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Transfers
public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Layer.Inverse2
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Propagation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ConditionalProbability

/-! The finite geometric inverse propagates the terminal modes by the ordered forward paths. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem rectangle_transfer_is_forward {N : ℕ} {L U : ℤ}
    (p q : RectanglePoint N L U)
    (h : (rectangleW : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ) p q ≠ 0) :
    p.1 < q.1 := by
  change p.1.val < q.1.val
  by_contra hn
  exact h (ite_eq_right (fun he => hn (by omega)))

open Classical in
/-- The power of order `k` sums paths with exactly `k` steps. All contributing paths
end on the terminal level, with each successive site strictly below its predecessor. -/
private theorem rectangle_pow_mul_terminal {N : ℕ} (t : ℝ≥0) (y : Config N) {L U : ℤ}
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ))
    (k : ℕ) (p : RectanglePoint N L U) (j : Fin N) :
    ((rectangleW ^ k * rectangleC (bfpsTerminal t y)) :
        Matrix (RectanglePoint N L U) (Fin N) ℝ) p j =
      if p.1.val + k + 1 = N then
        (2 : ℝ) ^ (p.2.val - y.val j) * psiMode t ((p.1.val : ℤ) - j.val) (y.val j) p.2.val
      else 0 := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero, Matrix.one_mul, Nat.add_zero, rectangleC]
    by_cases h : p.1.val + 1 = N
    · rw [ite_eq_left h, ite_eq_left h, bfpsTerminal_eq_weighted_psiMode]
      congr 2
      omega
    · rw [ite_eq_right h, ite_eq_right h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : p.1.val + (k + 1) + 1 = N
    · rw [ite_eq_left h]
      let n : Fin N := ⟨p.1.val + 1, by omega⟩
      have hstep : p.1.val + 1 = n.val := rfl
      have hn : n.val + k + 1 = N := by dsimp [n]; omega
      have hm : (n.val : ℤ) - j.val = (p.1.val : ℤ) - j.val + 1 := by dsimp [n]; omega
      rw [Finset.sum_eq_single n]
      · simp only [rectangleW, hstep, true_and, ih, hn, ite_true, hm, ite_mul, one_mul, zero_mul]
        apply sum_rectangle_weighted_psiMode
        have hf := hL j
        have hp := p.1.isLt
        omega
      · intro m _ hmn
        have he : p.1.val + 1 ≠ m.val := fun e => hmn (Fin.ext e.symm)
        simp only [rectangleW, he, false_and, ite_false, zero_mul, Finset.sum_const_zero]
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases hn : p.1.val + 1 = n.val
      · have hb : n.val + k + 1 ≠ N := by omega
        simp only [ih, hb, ite_false, mul_zero]
      · simp only [rectangleW, hn, false_and, ite_false, zero_mul]

open Classical in
theorem rectangle_propagated_terminal {N : ℕ} (t : ℝ≥0) (y : Config N) {L U : ℤ}
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) (p : RectanglePoint N L U) (j : Fin N) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    ((D⁻¹ * rectangleC (bfpsTerminal t y)) : Matrix (RectanglePoint N L U) (Fin N) ℝ) p j =
      (2 : ℝ) ^ (p.2.val - y.val j) * psiMode t ((p.1.val : ℤ) - j.val) (y.val j) p.2.val := by
  dsimp only
  rw [(forward_matrix_inverse Prod.fst rectangleW rectangle_transfer_is_forward).2,
    Matrix.sum_mul, Matrix.sum_apply]
  have hp := p.1.isLt
  rw [Finset.sum_eq_single (N - 1 - p.1.val)]
  · rw [rectangle_pow_mul_terminal t y hL, ite_eq_left (by omega)]
  · intro k _ hk
    rw [rectangle_pow_mul_terminal t y hL, ite_eq_right (by omega)]
  · intro hk
    exact (hk (Finset.mem_range.mpr (by omega))).elim

end KPZDirectedLandscape.TASEP
