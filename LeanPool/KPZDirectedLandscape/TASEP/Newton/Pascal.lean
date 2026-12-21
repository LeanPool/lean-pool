/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! Polynomial binomial coefficients and Pascal's identity on all integers. -/

public section

open Polynomial
open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- The falling factorial polynomial divided by the factorial of its degree. -/
noncomputable def polyChoosePolynomial (j : ℕ) : Polynomial ℝ :=
  C ((j.factorial : ℝ)⁻¹) * descPochhammer ℝ j

private theorem eval_descPochhammer_eq_prod (j : ℕ) (u : ℝ) :
    (descPochhammer ℝ j).eval u = ∏ i ∈ Finset.range j, (u - i) := by
  induction j with
  | zero => simp only [descPochhammer_zero, eval_one, Finset.range_zero, Finset.prod_empty]
  | succ j ih =>
    rw [descPochhammer_succ_eval, ih, Finset.prod_range_succ]

theorem eval_polyChoosePolynomial_intCast (d : ℤ) (j : ℕ) :
    (polyChoosePolynomial j).eval (d : ℝ) = polyChoose d j := by
  rw [polyChoosePolynomial, eval_mul, eval_C, eval_descPochhammer_eq_prod,
    polyChoose, div_eq_mul_inv, mul_comm]

theorem polyChoosePolynomial_natDegree_le (j : ℕ) :
    (polyChoosePolynomial j).natDegree ≤ j :=
  (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree ℝ j)

private theorem eval_polyChoosePolynomial_natCast (d j : ℕ) :
    (polyChoosePolynomial j).eval (d : ℝ) = (d.choose j : ℝ) := by
  rw [polyChoosePolynomial, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div,
    div_eq_mul_inv, mul_comm]

theorem polyChoose_natCast (d j : ℕ) : polyChoose (d : ℤ) j = (d.choose j : ℝ) := by
  rw [← eval_polyChoosePolynomial_intCast, Int.cast_natCast, eval_polyChoosePolynomial_natCast]

private theorem polyChoosePolynomial_pascal (j : ℕ) :
    (polyChoosePolynomial (j + 1)).comp (X + 1) =
      polyChoosePolynomial (j + 1) + polyChoosePolynomial j := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨n, rfl⟩
  change ((polyChoosePolynomial (j + 1)).comp (X + 1)).eval (n : ℝ) =
    (polyChoosePolynomial (j + 1) + polyChoosePolynomial j).eval (n : ℝ)
  have hn : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [eval_comp, eval_add, eval_X, eval_one, hn, eval_add]
  simp only [eval_polyChoosePolynomial_natCast]
  rw [Nat.choose_succ_succ', Nat.cast_add, add_comm]

theorem polyChoose_pascal (d : ℤ) (j : ℕ) :
    polyChoose (d + 1) (j + 1) = polyChoose d (j + 1) + polyChoose d j := by
  have h := congrArg (Polynomial.eval (d : ℝ)) (polyChoosePolynomial_pascal j)
  rw [← eval_polyChoosePolynomial_intCast, ← eval_polyChoosePolynomial_intCast d (j + 1),
    ← eval_polyChoosePolynomial_intCast d j, Int.cast_add, Int.cast_one]
  simpa only [eval_comp, eval_add, eval_X, eval_one] using h

end KPZDirectedLandscape.TASEP
