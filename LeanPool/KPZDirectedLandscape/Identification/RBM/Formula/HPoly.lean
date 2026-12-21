/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The polynomials `h^n_k(ℓ, ·)` of Nica–Quastel–Remenik

NQR (5.6): `h^n_k(k, z) = 1` and, for `ℓ < k`,
`h^n_k(ℓ, z) = ∫_z^{X₀(n−ℓ)} h^n_k(ℓ + 1, y) dy`. Each is a real polynomial of degree `k − ℓ`.
We realize the integral through an explicit polynomial antiderivative; the integral form is
proved in `KPZIdentification.RBM.Formula.HPolyIntegral`.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace KPZIdentification.RBM.Formula

/-- The polynomial antiderivative vanishing at `0`. -/
noncomputable def rbmAntideriv (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i / ((i : ℝ) + 1)) * X ^ (i + 1)

theorem derivative_rbmAntideriv (p : ℝ[X]) : derivative (rbmAntideriv p) = p := by
  rw [rbmAntideriv, derivative_sum]
  conv_rhs => rw [as_sum_range_C_mul_X_pow p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow]
  congr 2
  · push_cast
    field_simp

theorem natDegree_rbmAntideriv_le (p : ℝ[X]) :
    (rbmAntideriv p).natDegree ≤ p.natDegree + 1 := by
  unfold rbmAntideriv
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- NQR (5.6): `h^n_k(ℓ, ·)`, built from the initial data `X₀` (indexed from `1`).
For `ℓ ≥ k` the value is the constant `1` (only `ℓ = k` is used by NQR). -/
noncomputable def rbmH (X0 : ℕ → ℝ) (n k ℓ : ℕ) : ℝ[X] :=
  if k ≤ ℓ then 1 else
    C ((rbmAntideriv (rbmH X0 n k (ℓ + 1))).eval (X0 (n - ℓ))) -
      rbmAntideriv (rbmH X0 n k (ℓ + 1))
termination_by k - ℓ

theorem rbmH_of_le {X0 : ℕ → ℝ} {n k ℓ : ℕ} (h : k ≤ ℓ) : rbmH X0 n k ℓ = 1 := by
  rw [rbmH, ite_eq_left h]

theorem rbmH_self (X0 : ℕ → ℝ) (n k : ℕ) : rbmH X0 n k k = 1 := rbmH_of_le le_rfl

theorem rbmH_of_lt {X0 : ℕ → ℝ} {n k ℓ : ℕ} (h : ℓ < k) :
    rbmH X0 n k ℓ = C ((rbmAntideriv (rbmH X0 n k (ℓ + 1))).eval (X0 (n - ℓ))) -
      rbmAntideriv (rbmH X0 n k (ℓ + 1)) := by
  rw [rbmH, ite_eq_right (by omega)]

/-- `∂_z h^n_k(ℓ, z) = −h^n_k(ℓ + 1, z)` for `ℓ < k`. -/
theorem derivative_rbmH {X0 : ℕ → ℝ} {n k ℓ : ℕ} (h : ℓ < k) :
    derivative (rbmH X0 n k ℓ) = -rbmH X0 n k (ℓ + 1) := by
  rw [rbmH_of_lt h, derivative_sub, derivative_C, derivative_rbmAntideriv, zero_sub]

/-- `h^n_k(ℓ, X₀(n − ℓ)) = 0` for `ℓ < k`. -/
theorem eval_rbmH_barrier {X0 : ℕ → ℝ} {n k ℓ : ℕ} (h : ℓ < k) :
    (rbmH X0 n k ℓ).eval (X0 (n - ℓ)) = 0 := by
  rw [rbmH_of_lt h, eval_sub, eval_C, sub_self]

theorem natDegree_rbmH_le (X0 : ℕ → ℝ) (n k : ℕ) :
    ∀ j ℓ, k - ℓ = j → (rbmH X0 n k ℓ).natDegree ≤ k - ℓ := by
  intro j
  induction j with
  | zero =>
    intro ℓ hj
    rw [rbmH_of_le (by omega)]
    simp
  | succ j ih =>
    intro ℓ hj
    rw [rbmH_of_lt (by omega)]
    have h1 := ih (ℓ + 1) (by omega)
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_rbmAntideriv_le _).trans (by omega)

theorem natDegree_rbmH (X0 : ℕ → ℝ) (n k ℓ : ℕ) : (rbmH X0 n k ℓ).natDegree ≤ k - ℓ :=
  natDegree_rbmH_le X0 n k _ ℓ rfl

/-- `∂^j h^n_k(0, ·) = (−1)^j h^n_k(j, ·)` for `j ≤ k`. -/
theorem iterate_derivative_rbmH {X0 : ℕ → ℝ} {n k : ℕ} :
    ∀ j, j ≤ k → derivative^[j] (rbmH X0 n k 0) = (-1 : ℝ[X]) ^ j * rbmH X0 n k j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), derivative_mul, derivative_rbmH (by omega)]
    simp [pow_succ]

/-- NQR's identity `∂^k h^n_ℓ(0, X₀(n − k)) = (−1)^k 1_{k = ℓ}`, for `k ≤ ℓ`. -/
theorem eval_iterate_derivative_rbmH_of_le {X0 : ℕ → ℝ} {n k ℓ : ℕ} (h : k ≤ ℓ) :
    (derivative^[k] (rbmH X0 n ℓ 0)).eval (X0 (n - k)) = if k = ℓ then (-1) ^ k else 0 := by
  rw [iterate_derivative_rbmH k h, eval_mul]
  rcases h.lt_or_eq with h | h
  · rw [eval_rbmH_barrier h, mul_zero, ite_eq_right h.ne]
  · subst h
    simp [rbmH_self]

/-- `∂^k h^n_ℓ(0, ·) = 0` for `ℓ < k` (degree). -/
theorem iterate_derivative_rbmH_of_lt {X0 : ℕ → ℝ} {n k ℓ : ℕ} (h : ℓ < k) :
    derivative^[k] (rbmH X0 n ℓ 0) = 0 :=
  iterate_derivative_eq_zero ((natDegree_rbmH X0 n ℓ 0).trans_lt (by omega))

/-- NQR proof of Prop. 5.6: `∂^k h^n_ℓ(0, X₀(n − k)) = (−1)^k 1_{k = ℓ}`. -/
theorem eval_iterate_derivative_rbmH (X0 : ℕ → ℝ) (n k ℓ : ℕ) :
    (derivative^[k] (rbmH X0 n ℓ 0)).eval (X0 (n - k)) = if k = ℓ then (-1) ^ k else 0 := by
  rcases le_or_gt k ℓ with h | h
  · exact eval_iterate_derivative_rbmH_of_le h
  · rw [iterate_derivative_rbmH_of_lt h, eval_zero, ite_eq_right h.ne']

/-- Level shift: `h^{n+1}_{k+1}(ℓ + 1, ·) = h^n_k(ℓ, ·)`. -/
theorem rbmH_succ_succ (X0 : ℕ → ℝ) (n k : ℕ) :
    ∀ j ℓ, k - ℓ = j → rbmH X0 (n + 1) (k + 1) (ℓ + 1) = rbmH X0 n k ℓ := by
  intro j
  induction j with
  | zero =>
    intro ℓ hj
    rw [rbmH_of_le (by omega), rbmH_of_le (by omega)]
  | succ j ih =>
    intro ℓ hj
    rw [rbmH_of_lt (ℓ := ℓ + 1) (by omega), rbmH_of_lt (ℓ := ℓ) (by omega),
      ih (ℓ + 1) (by omega)]
    congr 3
    congr 1
    omega

/-- Initial-data shift: `h^{n+1}_k[X₀](ℓ, ·) = h^n_k[X₀(· + 1)](ℓ, ·)` for `k ≤ n`. -/
theorem rbmH_shift (X0 : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n) :
    ∀ j ℓ, k - ℓ = j → rbmH X0 (n + 1) k ℓ = rbmH (fun i => X0 (i + 1)) n k ℓ := by
  intro j
  induction j with
  | zero =>
    intro ℓ hj
    rw [rbmH_of_le (by omega), rbmH_of_le (by omega)]
  | succ j ih =>
    intro ℓ hj
    rw [rbmH_of_lt (X0 := X0) (ℓ := ℓ) (by omega),
      rbmH_of_lt (X0 := fun i => X0 (i + 1)) (ℓ := ℓ) (by omega), ih (ℓ + 1) (by omega)]
    congr 3
    congr 1
    omega

end KPZIdentification.RBM.Formula

end
