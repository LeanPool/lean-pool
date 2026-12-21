/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Recurrence2
public import Mathlib.RingTheory.Polynomial.Pochhammer
import LeanPool.KPZDirectedLandscape.TASEP.Virtual.RowOperations
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals2
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Uniqueness
import Mathlib.Probability.ConditionalProbability

/-! The virtual rows are signed rising factorial polynomials, with one row per degree. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The order-`k` anchored backward primitive of the constant row. -/
noncomputable def virtualRisingPolynomial (k : ℕ) : Polynomial ℝ :=
  C ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * ascPochhammer ℝ k

open Classical in
private theorem virtual_rising_scalar_ne_zero (k : ℕ) :
    (-1 : ℝ) ^ k / (k.factorial : ℝ) ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero _))

open Classical in
theorem virtual_rising_polynomial_natDegree (k : ℕ) :
    (virtualRisingPolynomial k).natDegree = k := by
  rw [virtualRisingPolynomial, natDegree_C_mul (virtual_rising_scalar_ne_zero k),
    ascPochhammer_natDegree]

open Classical in
theorem virtual_rising_polynomial_leadingCoeff (k : ℕ) :
    (virtualRisingPolynomial k).leadingCoeff = (-1 : ℝ) ^ k / (k.factorial : ℝ) :=
  (monic_ascPochhammer ℝ k).leadingCoeff_C_mul _

open Classical in
theorem virtual_rising_polynomial_ne_zero (k : ℕ) : virtualRisingPolynomial k ≠ 0 := by
  rw [← leadingCoeff_ne_zero, virtual_rising_polynomial_leadingCoeff]
  exact virtual_rising_scalar_ne_zero k

open Classical in
private theorem virtual_rising_backward (k : ℕ) (x : ℝ) :
    (virtualRisingPolynomial (k + 1)).eval (x - 1) -
      (virtualRisingPolynomial (k + 1)).eval x =
        (virtualRisingPolynomial k).eval x := by
  have hp := congrArg (Polynomial.eval (x - 1))
    (ascPochhammer_succ_comp_X_add_one ℝ k)
  simp only [eval_comp, eval_add, eval_X, eval_one, sub_add_cancel,
    nsmul_eq_mul, eval_mul, eval_natCast, Nat.cast_succ] at hp
  simp only [virtualRisingPolynomial, eval_mul, eval_C]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hp]
  field_simp
  ring

open Classical in
private theorem virtual_iterate_rising_eval (k : ℕ) :
    ((anchoredDifferenceInverse 0)^[k] (fun _ => 1)) =
      fun z : ℤ => (virtualRisingPolynomial k).eval (z : ℝ) := by
  induction k with
  | zero => simp [virtualRisingPolynomial]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    apply anchoredDifference_ext (a := 0)
    · simp [anchoredDifferenceInverse_apply_anchor, virtualRisingPolynomial]
    · intro z
      rw [anchoredDifferenceInverse_sub, Int.cast_sub, Int.cast_one, virtual_rising_backward]

open Classical in
/-- At each level, the row born `k` levels earlier evaluates the order-`k` polynomial. -/
theorem virtual_polynomial_eq_rising_eval {N : ℕ} (i n : Fin N) (hi : i ≤ n) (z : ℤ) :
    virtualPolynomial i n z = (virtualRisingPolynomial (n.val - i.val)).eval (z : ℝ) := by
  rw [virtualPolynomial, ite_eq_left hi, virtual_iterate_rising_eval]

open Classical in
/-- Backward differencing lowers the observation level, including rows not yet born. -/
theorem virtual_basis_backward_step {N : ℕ} (i m n : Fin N)
    (hmn : m.val + 1 = n.val) (z : ℤ) :
    virtualPolynomial i n (z - 1) - virtualPolynomial i n z = virtualPolynomial i m z := by
  rcases le_or_gt i m with hm | hm
  · have him : i.val ≤ m.val := hm
    have hn : i ≤ n := show i.val ≤ n.val by omega
    rw [virtual_polynomial_eq_rising_eval i n hn, virtual_polynomial_eq_rising_eval i n hn,
      virtual_polynomial_eq_rising_eval i m hm, show n.val - i.val = m.val - i.val + 1 by omega,
      Int.cast_sub, Int.cast_one, virtual_rising_backward]
  · have hmi : m.val < i.val := hm
    rw [virtual_polynomial_before_birth hm]
    rcases eq_or_ne i n with rfl | hin
    · simp only [virtual_polynomial_self, sub_self]
    · have hval : i.val ≠ n.val := fun h => hin (Fin.ext h)
      have hni : n < i := show n.val < i.val by omega
      simp only [virtual_polynomial_before_birth hni, sub_self]

end KPZDirectedLandscape.TASEP
