/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.StarPolynomials

/-!
# The first three signed moment intervals

We average the scalar inequalities on the nonnegative spectrum of a peeled
diagram. The cubic lower bound uses a rational tangent point at 49/60.
-/

public section

namespace Lieb.Tableau

open Finset

variable {n : ℕ} {z a d e B : ℝ} {p : Nat.Partition (n + 1)}

theorem starMean_mono {f g : ℝ → ℝ}
    (h : ∀ q ∈ parents p, f (lastContent p z q) ≤ g (lastContent p z q)) :
    starMean p z f ≤ starMean p z g :=
  sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (h q hq) (parentWeight_pos p q).le

theorem starMean_quad (p : Nat.Partition (n + 1)) (z a b c : ℝ) :
    starMean p z (fun x => a + b * x + c * x ^ 2) =
      a + b * starMean p z id + c * starMean p z (fun x => x ^ 2) := by
  have h : ∀ q, parentWeight p q *
      (a + b * lastContent p z q + c * lastContent p z q ^ 2) =
      parentWeight p q * a + b * (parentWeight p q * lastContent p z q) +
      c * (parentWeight p q * lastContent p z q ^ 2) := by intro q; ring
  simp only [starMean, h, sum_add_distrib, ← mul_sum, ← sum_mul, sum_parentWeight, one_mul,
    id_eq]

theorem starMean_sq_lower (hd : d ≤ starMean p z id) (hd0 : 0 ≤ d) :
    d ^ 2 ≤ starMean p z (fun x => x ^ 2) := by
  have h : starMean p z (fun x => -d^2 + (2*d) * x + 0 * x ^ 2) ≤
      starMean p z (fun x => x ^ 2) :=
    starMean_mono fun q _ => by nlinarith only [sq_nonneg (lastContent p z q - d)]
  rw [starMean_quad] at h
  linarith only [h, mul_le_mul_of_nonneg_left hd hd0]

theorem starMean_sq_upper
    (ha : ∀ q ∈ parents p, lastContent p z q ∈ Set.Icc 0 a)
    (ha0 : 0 ≤ a) (he : starMean p z id ≤ e) :
    starMean p z (fun x => x ^ 2) ≤ min (a ^ 2) (a * e) := by
  apply le_min
  · have h : starMean p z (fun x => x ^ 2) ≤ starMean p z (fun x => a^2 + 0*x + 0*x^2) := by
      apply starMean_mono
      intro q hq
      simp only [zero_mul, add_zero]
      exact pow_le_pow_left₀ (ha q hq).1 (ha q hq).2 _
    rw [starMean_quad] at h
    simpa only [zero_mul, add_zero] using h
  · have h : starMean p z (fun x => x ^ 2) ≤ starMean p z (fun x => 0 + a*x + 0*x^2) := by
      apply starMean_mono
      intro q hq
      simp only [zero_mul, add_zero, zero_add, sq]
      exact mul_le_mul_of_nonneg_right (ha q hq).2 (ha q hq).1
    rw [starMean_quad, zero_mul, add_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left he ha0)

theorem starMean_sq_content_bound (p : Nat.Partition (n + 1))
    (hz : (n + 1 : ℝ) * z ^ 2 = 1) {lo : ℕ} (hlo : 0 < lo) (hn : lo ≤ n + 1) {U : ℝ}
    (hU : contentSq p ≤ U * (n + 1 : ℝ) ^ 2) :
    starMean p z (fun x => x ^ 2) ≤ 3 * U - 1 / 2 + 1 / (2 * lo) := by
  have hn' : (0 : ℝ) < n + 1 := by positivity
  have h1 : (1 : ℝ) / (2 * (n + 1)) ≤ 1 / (2 * lo) := by
    have hl : (lo : ℝ) ≤ n + 1 := by exact_mod_cast hn
    gcongr
  refine le_trans ?_ (add_le_add le_rfl h1)
  apply le_of_mul_le_mul_left _ hn'
  rw [starMean_sq, starSqValue, Nat.cast_add, Nat.cast_one,
    show z ^ 2 = 1 / (n + 1 : ℝ) by rw [eq_div_iff hn'.ne', mul_comm, hz]]
  field_simp
  linarith only [hU]

theorem starMean_degree_two (hd : d ≤ starMean p z id) (hd0 : 0 ≤ d)
    (hB : starMean p z (fun x => x ^ 2) ≤ B) :
    starMean p z (fun x => starValue x 2) ∈ Set.Icc (d ^ 2 - 1) (B - 1) := by
  have h := starMean_quad p z (-1) 0 1
  have he : (fun x => starValue x 2) = (fun x => -1 + 0 * x + 1 * x ^ 2) := by
    funext x
    simp only [starValue]
    ring
  rw [he, h]
  constructor <;> linarith only [starMean_sq_lower hd hd0, hB]

theorem starValue_three (x : ℝ) : starValue x 3 = x ^ 3 - 2*x := by
  simp only [starValue]
  ring

theorem starMean_degree_three_lower
    (ha : ∀ q ∈ parents p, 0 ≤ lastContent p z q) (he : starMean p z id ≤ e) :
    max (-1.09) (-2 * e) ≤ starMean p z (fun x => starValue x 3) := by
  apply max_le
  · have h : starMean p z (fun x => -1.09 + 0*x + 0*x^2) ≤
        starMean p z (fun x => starValue x 3) := by
      apply starMean_mono
      intro q hq
      rw [starValue_three]
      have h0 := ha q hq
      set x := lastContent p z q
      have h1 : 0 ≤ (x - 49/60)^2 * (x + 2 * (49/60)) := by positivity
      linarith only [h0, h1]
    rw [starMean_quad] at h
    simpa only [zero_mul, add_zero] using h
  · have h : starMean p z (fun x => 0 + (-2)*x + 0*x^2) ≤
        starMean p z (fun x => starValue x 3) := by
      apply starMean_mono
      intro q hq
      rw [starValue_three]
      linarith only [pow_nonneg (ha q hq) 3]
    rw [starMean_quad] at h
    linarith only [h, he]

theorem starMean_degree_three_upper
    (ha : ∀ q ∈ parents p, lastContent p z q ∈ Set.Icc 0 a) (ha0 : 0 ≤ a)
    (hd : d ≤ starMean p z id) (he : starMean p z id ≤ e)
    (hB : starMean p z (fun x => x ^ 2) ≤ B) :
    starMean p z (fun x => starValue x 3) ≤
      min (a * B - 2*d) (max ((a^2-2)*e) ((a^2-2)*d)) := by
  apply le_min
  · have h : starMean p z (fun x => starValue x 3) ≤
        starMean p z (fun x => 0 + (-2)*x + a*x^2) := by
      apply starMean_mono
      intro q hq
      rw [starValue_three]
      linarith only [mul_le_mul_of_nonneg_right (ha q hq).2 (sq_nonneg (lastContent p z q))]
    rw [starMean_quad] at h
    linarith only [h, hd, mul_le_mul_of_nonneg_left hB ha0]
  · have h : starMean p z (fun x => starValue x 3) ≤
        starMean p z (fun x => 0 + (a^2-2)*x + 0*x^2) := by
      apply starMean_mono
      intro q hq
      rw [starValue_three]
      linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (ha q hq).1 (ha q hq).2 2) (ha q hq).1]
    rw [starMean_quad, zero_mul, add_zero, zero_add] at h
    rcases le_total 0 (a^2-2) with hpos | hneg
    · exact h.trans ((mul_le_mul_of_nonneg_left he hpos).trans (le_max_left _ _))
    · exact h.trans ((mul_le_mul_of_nonpos_left hd hneg).trans (le_max_right _ _))

end Lieb.Tableau
