/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.ConditionalProbability

/-! The derivative of a finite determinant is the sum of determinants with
one row replaced by its derivative. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem tasep_det_expand_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    A.det = ∑ σ : Equiv.Perm ι, (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  simp only [Matrix.transpose_apply]

open Classical in
private theorem tasep_prod_updateRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (i : ι) :
    (∏ j, A.updateRow i (B i) j (σ j)) =
      (∏ j ∈ Finset.univ.erase i, A j (σ j)) * B i (σ i) := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), Matrix.updateRow_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]

open Classical in
theorem hasDerivAt_tasep_det_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) :
    HasDerivAt (fun s => (A s).det) (∑ i, ((A t).updateRow i (B i)).det) t := by
  simp_rw [tasep_det_expand_rows]
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  simp_rw [tasep_prod_updateRow, ← Finset.mul_sum]
  exact (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h i (σ i)).const_mul _

end KPZDirectedLandscape.TASEP
