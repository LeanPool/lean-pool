/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.RowOperations
public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Transfers
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Simultaneous2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ConditionalProbability

/-! The finite rebased moments are the terminal pairings of the fixed virtual polynomials. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Pair the virtual polynomials at the top level with the terminal entries in the window. -/
noncomputable def rebasedMoment {N : ℕ} (L U : ℤ) (g : ℤ → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => ∑ z ∈ Finset.Icc L U, virtualPolynomial i ⟨N - 1, by have := i.isLt; omega⟩ z * g z j

open Classical in
/-- The infinite pairing of the same top-level virtual polynomials with the BFPS modes. -/
noncomputable def bfpsMomentLimit {N : ℕ} (t : ℝ≥0) (y : Config N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => ∑' z : ℤ, virtualPolynomial i ⟨N - 1, by have := i.isLt; omega⟩ z * bfpsTerminal t y z
    j

open Classical in
/-- Multiplication by the terminal block retains only the top-level rebased rows. -/
theorem virtual_rebase_matrix_mul_moment_eq_rebasedMoment (N : ℕ) (L U : ℤ)
    (g : ℤ → Fin N → ℝ) :
    let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
    virtualRebaseMatrix N U * ((rectangleB * D⁻¹) * rectangleC g) = rebasedMoment L U g := by
  dsimp only
  rw [virtual_rebase_matrix_mul_moment]
  ext i j
  have hi := i.isLt
  let n : Fin N := ⟨N - 1, by omega⟩
  have hn : n.val + 1 = N := by dsimp [n]; omega
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single n]
  · simp only [Matrix.of_apply, rectangleC, hn, ite_true, rebasedMoment]
    exact (Finset.sum_subtype (Finset.Icc L U) (fun _ => Iff.rfl)
      (fun z => virtualPolynomial i n z * g z j)).symm
  · intro m _ hmn
    have hm : m.val + 1 ≠ N := fun h => hmn (Fin.ext (by dsimp [n]; omega))
    simp only [rectangleC, hm, ite_false, mul_zero, Finset.sum_const_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

end KPZDirectedLandscape.TASEP
