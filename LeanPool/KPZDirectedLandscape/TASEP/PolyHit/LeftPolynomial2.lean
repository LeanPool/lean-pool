/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import LeanPool.KPZDirectedLandscape.TASEP.PolyHit.LeftPolynomial

/-! The finite sum of normalized boundary modes gives a polynomial in the endpoint. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem polyHit_boundary_kernel_polynomial {N : ℕ} (y : Config N) (n : Fin N) (x : ℤ) :
    ∃ p : Polynomial ℝ, ∀ z : ℤ, boundaryKernel y n x z = (2 : ℝ) ^ z * p.eval (z : ℝ) := by
  choose p hp using fun j => polyHit_weighted_boundary_mode_polynomial y n j x
  refine ⟨∑ j ∈ Finset.Iic n, p j, fun z => ?_⟩
  rw [boundaryKernel, Polynomial.eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hp j z]
  ac_rfl

end KPZDirectedLandscape.TASEP
