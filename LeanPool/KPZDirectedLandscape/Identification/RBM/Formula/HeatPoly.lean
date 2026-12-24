/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The heat operator `e^{(s/2)∂²}` on polynomials

NQR Remark 5.5: on a polynomial `p` the (backwards or forwards) heat operator is the finite
power series `e^{(s/2)∂²} p = ∑_j (s/2)^j / j! · ∂^{2j} p`; NQR's `e^{−t∂²/2}` is `s = −t`.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace KPZIdentification.RBM.Formula

/-- NQR Remark 5.5: `e^{(s/2)∂²} p`, as a finite power series. -/
noncomputable def rbmHeatPoly (s : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C ((s / 2) ^ j / (j.factorial : ℝ)) *
    derivative^[2 * j] p

/-- Any cutoff above the degree gives the same finite sum. -/
theorem rbmHeatPoly_eq_sum {s : ℝ} {p : ℝ[X]} {N : ℕ} (hN : p.natDegree + 1 ≤ N) :
    rbmHeatPoly s p = ∑ j ∈ Finset.range N, C ((s / 2) ^ j / (j.factorial : ℝ)) *
      derivative^[2 * j] p := by
  unfold rbmHeatPoly
  refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [iterate_derivative_eq_zero (by omega), mul_zero]

theorem rbmHeatPoly_add (s : ℝ) (p q : ℝ[X]) :
    rbmHeatPoly s (p + q) = rbmHeatPoly s p + rbmHeatPoly s q := by
  set N := (p + q).natDegree + p.natDegree + q.natDegree + 1
  rw [rbmHeatPoly_eq_sum (N := N) (by omega), rbmHeatPoly_eq_sum (p := p) (N := N) (by omega),
    rbmHeatPoly_eq_sum (p := q) (N := N) (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iterate_map_add, mul_add]

theorem rbmHeatPoly_C (s c : ℝ) : rbmHeatPoly s (C c) = C c := by
  simp [rbmHeatPoly]

theorem rbmHeatPoly_C_mul (s c : ℝ) (p : ℝ[X]) :
    rbmHeatPoly s (C c * p) = C c * rbmHeatPoly s p := by
  set N := (C c * p).natDegree + p.natDegree + 1
  rw [rbmHeatPoly_eq_sum (N := N) (by omega), rbmHeatPoly_eq_sum (p := p) (N := N) (by omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul]
  ring

/-- `∂ e^{(s/2)∂²} p = e^{(s/2)∂²} ∂p`. -/
theorem derivative_rbmHeatPoly (s : ℝ) (p : ℝ[X]) :
    derivative (rbmHeatPoly s p) = rbmHeatPoly s (derivative p) := by
  have hd : (derivative p).natDegree + 1 ≤ p.natDegree + 1 :=
    Nat.succ_le_succ (natDegree_derivative_le p |>.trans (Nat.sub_le _ _))
  rw [rbmHeatPoly_eq_sum (p := derivative p) hd, rbmHeatPoly, derivative_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_mul, derivative_C, zero_mul, zero_add, ← Function.iterate_succ_apply' derivative,
    Function.iterate_succ_apply]

/-- `∂^m ((X − a) q) = (X − a) ∂^m q + m ∂^{m−1} q`. -/
theorem iterate_derivative_X_sub_C_mul (a : ℝ) (q : ℝ[X]) :
    ∀ m : ℕ, derivative^[m + 1] ((X - C a) * q) =
      (X - C a) * derivative^[m + 1] q + C ((m : ℝ) + 1) * derivative^[m] q := by
  intro m
  induction m with
  | zero =>
    simp only [zero_add, Function.iterate_one, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, Function.iterate_zero, id_eq, CharP.cast_eq_zero, C_1]
    ring
  | succ m ih =>
    have e1 : derivative (derivative^[m + 1] q) = derivative^[m + 1 + 1] q :=
      (Function.iterate_succ_apply' derivative (m + 1) q).symm
    have e2 : derivative (derivative^[m] q) = derivative^[m + 1] q :=
      (Function.iterate_succ_apply' derivative m q).symm
    rw [Function.iterate_succ_apply' derivative (m + 1), ih, derivative_add, derivative_mul,
      derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_C, sub_zero, zero_mul,
      zero_add, one_mul, e1, e2]
    simp only [map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
    ring

/-- NQR's commutation `e^{(s/2)∂²}((X − a) q) = (X − a) e^{(s/2)∂²} q + s e^{(s/2)∂²} ∂q`. -/
theorem rbmHeatPoly_X_sub_C_mul (s a : ℝ) (q : ℝ[X]) :
    rbmHeatPoly s ((X - C a) * q) =
      (X - C a) * rbmHeatPoly s q + C s * rbmHeatPoly s (derivative q) := by
  set N := ((X - C a) * q).natDegree + q.natDegree + 1
  have hd : (derivative q).natDegree + 1 ≤ N := by
    have := natDegree_derivative_le q
    omega
  rw [rbmHeatPoly_eq_sum (N := N + 1) (by omega), rbmHeatPoly_eq_sum (p := q) (N := N + 1)
    (by omega), rbmHeatPoly_eq_sum (p := derivative q) hd]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, C_1, one_mul,
    Function.iterate_zero, id_eq]
  have hterm : ∀ j : ℕ, C ((s / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
      derivative^[2 * (j + 1)] ((X - C a) * q) =
      (X - C a) * (C ((s / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
        derivative^[2 * (j + 1)] q) +
      C s * (C ((s / 2) ^ j / (j.factorial : ℝ)) * derivative^[2 * j] (derivative q)) := by
    intro j
    have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    rw [h2, iterate_derivative_X_sub_C_mul, ← Function.iterate_succ_apply]
    have hc : C ((s / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)) * C (((2 * j + 1 : ℕ) : ℝ) + 1) =
        C s * C ((s / 2) ^ j / (j.factorial : ℝ)) := by
      rw [← C_mul, ← C_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    simp only [Nat.succ_eq_add_one]
    linear_combination (derivative^[2 * j + 1] q) * hc
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
  ring

end KPZIdentification.RBM.Formula

end
