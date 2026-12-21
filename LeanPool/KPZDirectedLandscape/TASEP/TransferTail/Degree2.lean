/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Recurrence2
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Probability.ConditionalProbability

/-! Virtual rows have exact degree given by their level gap and polynomial growth on the tail. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem virtual_iterate_eq_polynomial (k : ℕ) :
    ∃ p : Polynomial ℝ, p ≠ 0 ∧ p.natDegree = k ∧
      ∀ z : ℤ, ((anchoredDifferenceInverse 0)^[k] (fun _ => 1)) z = p.eval (z : ℝ) := by
  induction k with
  | zero =>
    exact ⟨1, one_ne_zero, natDegree_one, fun _ => (eval_one).symm⟩
  | succ k ih =>
    obtain ⟨p, hp, hd, he⟩ := ih
    obtain ⟨q, hq, hqd, hqe⟩ := anchoredDifferenceInverse_polynomial_exact_degree 0 p hp
    refine ⟨q, hq, hqd.trans (congrArg (· + 1) hd), fun z => ?_⟩
    rw [Function.iterate_succ_apply', funext he, hqe]

open Classical in
/-- At or after its birth, a virtual row is a nonzero polynomial of the level-gap degree. -/
theorem virtualPolynomial_eq_eval_of_le {N : ℕ} (i n : Fin N) (hin : i ≤ n) :
    ∃ p : Polynomial ℝ, p ≠ 0 ∧ p.natDegree = n.val - i.val ∧
      ∀ z : ℤ, virtualPolynomial i n z = p.eval (z : ℝ) := by
  simpa only [virtualPolynomial, ite_eq_left hin] using
    virtual_iterate_eq_polynomial (n.val - i.val)

open Classical in
/-- A polynomial evaluated at a fixed translate of a natural site is bounded by
a constant times the corresponding power of `1 + m`. -/
theorem polynomial_eval_add_nat_bound (p : Polynomial ℝ) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, |p.eval (a + (m : ℝ))| ≤ C * (1 + (m : ℝ)) ^ p.natDegree := by
  let q := p.comp (X + Polynomial.C a)
  have hq : q.natDegree = p.natDegree := by
    rw [show q = p.comp (X + Polynomial.C a) from rfl, natDegree_comp, natDegree_X_add_C, mul_one]
  let s := Finset.range (p.natDegree + 1)
  refine ⟨∑ j ∈ s, |q.coeff j|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun m => ?_⟩
  have he : q.eval (m : ℝ) = p.eval (a + (m : ℝ)) := by
    simp only [q, eval_comp, eval_add, eval_X, eval_C, add_comm]
  rw [← he, eval_eq_sum_range, hq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hm : (m : ℝ) ≤ 1 + (m : ℝ) := le_add_of_nonneg_left zero_le_one
  refine (pow_le_pow_left₀ (Nat.cast_nonneg m) hm j).trans ?_
  apply pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) m))
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

end KPZDirectedLandscape.TASEP
