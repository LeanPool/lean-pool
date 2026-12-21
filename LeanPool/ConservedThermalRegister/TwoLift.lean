/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Two-lift error with repeated reports

C200, “Approaching capacity and exactly locating the origin,” upper side of
Eq. (exact). The two hypotheses have equal priors; the reports are iid
*conditional on the origin*. No across-depth independence is asserted. -/

@[expose] public section

namespace C200.Physical
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

/-- Product likelihood for K conditionally independent projected reports. -/
def likelihood (p : X → ℝ) {K : ℕ} (x : Fin K → X) : ℝ := ∏ k, p (x k)

/-- Square-root overlap of two single-report distributions on a finite alphabet. -/
def overlap (p q : X → ℝ) : ℝ := ∑ x, Real.sqrt (p x * q x)

/-- Choose the higher joint likelihood, breaking ties in favor of the left lift. -/
def picksLeft (p q : X → ℝ) {K : ℕ} (x : Fin K → X) : Prop :=
  likelihood q x ≤ likelihood p x

/-- Error probability for the explicit test with equal lift priors. -/
def testError (K : ℕ) (p q : X → ℝ) : ℝ := by
  classical
  exact (∑ x : Fin K → X, if picksLeft p q x then likelihood q x else likelihood p x) / 2

/-- Square-root overlap tensorizes exactly, for arbitrary nonnegative finite masses. -/
theorem overlap_iid (K : ℕ) (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    overlap (X := Fin K → X) (likelihood p) (likelihood q) = (overlap p q) ^ K := by
  classical
  unfold overlap likelihood
  calc
    _ = ∑ x : Fin K → X, ∏ i, Real.sqrt (p (x i) * q (x i)) := by
      apply sum_congr rfl
      intro x _
      rw [← prod_mul_distrib, Real.sqrt_prod _ fun i _ => mul_nonneg (hp (x i)) (hq (x i))]
    _ = ∏ _ : Fin K, ∑ x, Real.sqrt (p x * q x) :=
      (Fintype.prod_sum (fun (_ : Fin K) (x : X) => Real.sqrt (p x * q x))).symm
    _ = _ := by simp

/-- The explicit maximum-likelihood lift test costs at most half the Kth power of the
single-report overlap. The distributions may be arbitrary real-valued laws. -/
theorem testError_le (K : ℕ) (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    testError K p q ≤ (overlap p q) ^ K / 2 := by
  classical
  rw [← overlap_iid K p q hp hq]
  unfold testError overlap
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro x _
  have hl : 0 ≤ likelihood p x := prod_nonneg fun i _ => hp (x i)
  have hr : 0 ≤ likelihood q x := prod_nonneg fun i _ => hq (x i)
  split
  next h =>
    apply Real.le_sqrt_of_sq_le
    exact (sq (likelihood q x)) ▸ mul_le_mul_of_nonneg_right h hr
  next h =>
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) hl
end
end C200.Physical
