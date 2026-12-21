/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.GKernel
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# `G_{0,n}` above all the initial data

If `x > X₀(j)` for every `1 ≤ j ≤ n`, all the indicators in `G_{0,n}(x, ·)` equal one and the
expansion `∑_k (x − X₀(n−k))^{n−1−k}/(n−1−k)! h^n_k(0, z)` is a Taylor-type identity:
it equals `(x − z)^{n−1}/(n−1)!`, whatever the initial data. Proof: both sides have the same
`z`-derivative (by induction) and agree at `z = X₀(n)`.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace KPZIdentification.RBM.Formula

private theorem eq_of_derivative_eq_of_eval_eq {P Q : ℝ[X]} {a : ℝ}
    (hd : derivative P = derivative Q) (he : P.eval a = Q.eval a) : P = Q := by
  have h0 : derivative (P - Q) = 0 := by rw [derivative_sub, hd, sub_self]
  have hc := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h0)
  have hcoeff : (P - Q).coeff 0 = 0 := by
    have := congrArg (eval a) hc
    rw [eval_sub, he, sub_self, eval_C] at this
    exact this.symm
  rw [hcoeff, C_0] at hc
  exact sub_eq_zero.mp hc

/-- The Taylor-type identity
`∑_{k ≤ m} (x − X₀(m+1−k))^{m−k}/(m−k)! h^{m+1}_k(0, ·) = (x − ·)^m / m!`. -/
theorem sum_rbmH_taylor (X0 : ℕ → ℝ) (x : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        C ((x - X0 (m + 1 - k)) ^ (m - k) / ((m - k).factorial : ℝ)) * rbmH X0 (m + 1) k 0 =
      C (1 / (m.factorial : ℝ)) * (C x - X) ^ m := by
  induction m with
  | zero => simp [rbmH_self]
  | succ m ih =>
    refine eq_of_derivative_eq_of_eval_eq (a := X0 (m + 1 + 1)) ?_ ?_
    · rw [derivative_sum, Finset.sum_range_succ']
      simp only [rbmH_self, derivative_mul, derivative_C, zero_mul, zero_add, derivative_one,
        mul_zero, add_zero]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          C ((x - X0 (m + 1 + 1 - (k + 1))) ^ (m + 1 - (k + 1)) /
            ((m + 1 - (k + 1)).factorial : ℝ)) * derivative (rbmH X0 (m + 1 + 1) (k + 1) 0) =
          -(C ((x - X0 (m + 1 - k)) ^ (m - k) / ((m - k).factorial : ℝ)) *
            rbmH X0 (m + 1) k 0) := by
        intro k _
        rw [derivative_rbmH (Nat.succ_pos k), rbmH_succ_succ X0 (m + 1) k _ 0 rfl]
        have e1 : m + 1 + 1 - (k + 1) = m + 1 - k := by omega
        have e2 : m + 1 - (k + 1) = m - k := by omega
        rw [e1, e2, mul_neg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ih]
      rw [derivative_pow, derivative_sub, derivative_C, derivative_X, zero_sub,
        Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_one]
      have hC : C (1 / ((m + 1).factorial : ℝ)) * C ((m : ℝ) + 1) = C (1 / (m.factorial : ℝ)) := by
        rw [← C_mul]
        congr 1
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      linear_combination ((C x - X) ^ m) * hC
    · rw [eval_finsetSum, Finset.sum_range_succ']
      have hzero : ∀ k ∈ Finset.range (m + 1),
          eval (X0 (m + 1 + 1)) (C ((x - X0 (m + 1 + 1 - (k + 1))) ^ (m + 1 - (k + 1)) /
            ((m + 1 - (k + 1)).factorial : ℝ)) * rbmH X0 (m + 1 + 1) (k + 1) 0) = 0 := by
        intro k _
        have hb := eval_rbmH_barrier (X0 := X0) (n := m + 1 + 1) (k := k + 1) (ℓ := 0)
          (Nat.succ_pos k)
        rw [Nat.sub_zero] at hb
        rw [eval_mul, hb, mul_zero]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_add]
      simp only [rbmH_self, eval_mul, eval_C, mul_one, eval_pow, eval_sub, eval_X,
        Nat.sub_zero]
      ring

/-- Above all the initial data, `G_{0,m+1}(x, z) = (x − z)^m / m!`. -/
theorem rbmG_of_forall_lt (X0 : ℕ → ℝ) (m : ℕ) {x : ℝ}
    (hx : ∀ j, 1 ≤ j → j ≤ m + 1 → X0 j < x) (z : ℝ) :
    rbmG X0 (m + 1) x z = (x - z) ^ m / (m.factorial : ℝ) := by
  have h := congrArg (eval z) (sum_rbmH_taylor X0 x m)
  rw [eval_finsetSum] at h
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X] at h
  rw [rbmG, show (x - z) ^ m / (m.factorial : ℝ) = 1 / (m.factorial : ℝ) * (x - z) ^ m by ring,
    ← h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < m + 1 := Finset.mem_range.mp hk
  rw [rbmInvDeriv, ite_eq_left (hx _ (by omega) (by omega))]
  have e : m + 1 - k - 1 = m - k := by omega
  rw [e]

end KPZIdentification.RBM.Formula

end
