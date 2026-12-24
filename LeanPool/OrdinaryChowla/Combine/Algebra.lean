/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A triangular expansion of prime-row disagreement

For every unordered pair, expose the smaller prime first. The discrepancy
between one and two marks is then a sum of centered marks with coefficients
using earlier primes alone. This form avoids any bound on the maximum
number of prime marks at one site.
-/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P : ℕ} {w y : ℝ} {a : ℕ → ℝ}

/-- The row mean at a fixed site of a hypothetical record. -/
def center (P : ℕ) (a : ℕ → ℝ) : ℝ := 𝔼 p ∈ primes P, a p

theorem center_bound (hs : (primes P).Nonempty)
    (ha : ∀ p ∈ primes P, |a p| ≤ 1) : |center P a| ≤ 1 :=
  (abs_expect_le _ _).trans (expect_le hs ha)

theorem otherMark_nonneg (P p z : ℕ) : 0 ≤ otherMark P p z := by
  refine expect_nonneg fun q _ => ?_
  split
  · exact le_rfl
  exact mark_nonneg q z

/-- The row-specific error, with its intersection term. -/
def oldError (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  𝔼 p ∈ primes P, mark p z * w * (1 + otherMark P p z) * (a p - y) ^ 2

/-- The same error after replacing all the rows by the common mean. -/
def newError (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  𝔼 p ∈ primes P, mark p z * w * (center P a - y) ^ 2

/-- The coefficient multiplying the centered prime mark. -/
def coefficient (P p z : ℕ) (w : ℝ) (a : ℕ → ℝ) : ℝ :=
  𝔼 q ∈ primes P,
    (if q < p then 1 - 2 * mark q z else -1) * (w * (a p - a q) ^ 2)

private theorem triangular (P z : ℕ) (w : ℝ) (a : ℕ → ℝ) :
    (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * w * (a p - a q) ^ 2) =
      (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * mark q z * w * (a p - a q) ^ 2) +
      𝔼 p ∈ primes P, (mark p z - 1) * coefficient P p z w a := by
  let D (p q : ℕ) := mark p z * w * (a p - a q) ^ 2 -
    mark p z * mark q z * w * (a p - a q) ^ 2 -
    (mark p z - 1) * ((if q < p then 1 - 2 * mark q z else -1) * (w * (a p - a q) ^ 2))
  have h (p q : ℕ) : D p q = -D q p := by
    unfold D
    rcases lt_trichotomy p q with h|h|h
    · rw [ite_eq_right h.not_gt, ite_eq_left h]
      ring
    · subst q
      simp
    · rw [ite_eq_left h, ite_eq_right h.not_gt]
      ring
  have hz : (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) =
      -(𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) := by
    conv_lhs => rw [expect_comm]
    rw [← expect_neg_distrib]
    refine expect_congr rfl fun q _ => ?_
    rw [← expect_neg_distrib]
    exact expect_congr rfl fun p _ => h p q
  have hz' := eq_zero_of_neg_eq hz.symm
  unfold coefficient
  simp only [mul_expect]
  simp only [D, expect_sub_distrib] at hz'
  linarith only [hz']

theorem sq_triangle (x z y : ℝ) : (x - z) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * (z - y) ^ 2 := by
  linarith only [sq_nonneg (x + z - 2 * y)]

private theorem joint_le (P z : ℕ) (hw : 0 ≤ w) (a : ℕ → ℝ) (y : ℝ) :
    (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, mark p z * mark q z * w * (a p - a q) ^ 2) ≤
      4 * 𝔼 p ∈ primes P, mark p z * w * otherMark P p z * (a p - y) ^ 2 := by
  let D (p q : ℕ) := mark p z * w * (if q = p then 0 else mark q z) * (a p - y) ^ 2
  have he : (𝔼 p ∈ primes P, 𝔼 q ∈ primes P, D p q) =
      𝔼 p ∈ primes P, mark p z * w * otherMark P p z * (a p - y) ^ 2 := by
    simp only [D, otherMark, mul_expect, expect_mul]
  have h (p q : ℕ) : mark p z * mark q z * w * (a p - a q) ^ 2 ≤
      2 * D p q + 2 * D q p := by
    by_cases hpq : q = p
    · subst q
      simp [D]
    unfold D
    rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq)]
    have hm := mul_le_mul_of_nonneg_left (sq_triangle (a p) (a q) y)
      (mul_nonneg (mul_nonneg (mark_nonneg p z) (mark_nonneg q z)) hw)
    linarith only [hm]
  refine (expect_le_expect fun p _ => expect_le_expect fun q _ => h p q).trans ?_
  simp only [expect_add_distrib, ← mul_expect]
  linarith only [expect_comm (primes P) (primes P) D, he]

private theorem mean_dist_le (hs : (primes P).Nonempty) (a : ℕ → ℝ) (x : ℝ) :
    (x - center P a) ^ 2 ≤ 𝔼 q ∈ primes P, (x - a q) ^ 2 := by
  have h := expect_mul_sq_le_sq_mul_sq (primes P) (fun _ => (1 : ℝ)) (fun q => x - a q)
  simpa only [one_mul, one_pow, expect_sub_distrib, expect_const hs, center] using h

/-- The only uncontrolled term is the sum of centered conditional tests. -/
theorem point_le (hs : (primes P).Nonempty) (z : ℕ) (hw : 0 ≤ w)
    (a : ℕ → ℝ) (y : ℝ) :
    newError P z w a y ≤ 8 * oldError P z w a y +
      2 * 𝔼 p ∈ primes P, (mark p z - 1) * coefficient P p z w a := by
  have h (p : ℕ) : mark p z * w * (center P a - y) ^ 2 ≤
      2 * (𝔼 q ∈ primes P, mark p z * w * (a p - a q) ^ 2) +
        2 * (mark p z * w * (a p - y) ^ 2) := by
    rw [← mul_expect, mul_left_comm (2 : ℝ) (mark p z * w),
      mul_left_comm (2 : ℝ) (mark p z * w), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mark_nonneg _ _) hw)
    have hm := mean_dist_le hs a (a p)
    have hd := sq_triangle (center P a) y (a p)
    rw [sub_sq_comm (center P a), sub_sq_comm y] at hd
    linarith only [hm, hd]
  unfold newError
  refine (expect_le_expect fun p _ => h p).trans ?_
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, triangular]
  have hn : 0 ≤ 𝔼 p ∈ primes P, mark p z * w * (a p - y) ^ 2 :=
    expect_nonneg fun p _ => mul_nonneg (mul_nonneg (mark_nonneg _ _) hw) (sq_nonneg _)
  unfold oldError
  simp only [mul_add, mul_one, add_mul, expect_add_distrib]
  linarith only [hn, joint_le P z hw a y]

end Chowla.Combine
