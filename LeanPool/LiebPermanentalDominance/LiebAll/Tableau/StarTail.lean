/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.StarBounds

/-!
# Higher signed moment intervals

Two chord estimates bound the higher star moments. For a content cap below
two the refined chord only uses the cap. For arbitrary caps the coefficient
must also control the polynomial at the upper endpoint.
-/

public section

namespace Lieb.Tableau

open Finset

variable {n j : ℕ} {z a b c B : ℝ} {p : Nat.Partition (n + 1)}

theorem starMean_abs_le_chord
    (hc : 0 ≤ c) (hB : starMean p z (fun x => x ^ 2) ≤ B)
    (h : ∀ q ∈ parents p, |starValue (lastContent p z q) j| ≤ 1 + c * lastContent p z q ^ 2) :
    |starMean p z (fun x => starValue x j)| ≤ 1 + c * B := by
  have h1 : |starMean p z (fun x => starValue x j)| ≤
      starMean p z (fun x => 1 + 0*x + c*x^2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    simp only [abs_mul, abs_of_pos (parentWeight_pos p q), zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (h q hq) (parentWeight_pos p q).le
  rw [starMean_quad, zero_mul, add_zero] at h1
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hc))

theorem starMean_abs_le_small
    (ha : ∀ q ∈ parents p, lastContent p z q ∈ Set.Icc 0 a)
    (ha0 : 0 ≤ a) (ha2 : a < 2) (hb : 0 ≤ b) (hcap : 4 ≤ (4 - a ^ 2) * b ^ 2)
    (hc : 0 ≤ c) (hs : b ^ 2 ≤ 4 * c * (b + 1))
    (hB : starMean p z (fun x => x ^ 2) ≤ B) (j : ℕ) :
    |starMean p z (fun x => starValue x j)| ≤ 1 + c * B := by
  refine starMean_abs_le_chord hc hB fun q hq => ?_
  refine abs_starValue_le_chord ?_ hc hs
  have hsq := starValue_sq_le (lastContent p z q) j
  have hxa := pow_le_pow_left₀ (ha q hq).1 (ha q hq).2 2
  have hpos : 0 < 4 - a ^ 2 := by nlinarith only [ha0, ha2]
  apply le_of_sq_le_sq _ hb
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hcap, hsq, mul_le_mul_of_nonneg_right hxa
    (sq_nonneg (starValue (lastContent p z q) j))]

theorem starMean_abs_le_general (hj : 2 ≤ j)
    (ha : ∀ q ∈ parents p, lastContent p z q ∈ Set.Icc 0 a) (hab : a ≤ b)
    (hc : 0 ≤ c) (hs : (j + 1 : ℝ) ^ 2 ≤ 4 * c * (j + 1 + 1))
    (hcap : starValue b j ≤ 1 + c * b ^ 2)
    (hB : starMean p z (fun x => x ^ 2) ≤ B) :
    |starMean p z (fun x => starValue x j)| ≤ 1 + c * B := by
  refine starMean_abs_le_chord hc hB fun q hq => ?_
  rcases le_total (lastContent p z q) 2 with hx | hx
  · exact abs_starValue_le_chord (abs_starValue_le (ha q hq).1 hx j) hc hs
  · exact abs_starValue_large hx ((ha q hq).2.trans hab) hj hcap

theorem starMean_lower (ha : ∀ q ∈ parents p, 0 ≤ lastContent p z q) (j : ℕ) :
    -((j : ℝ) + 1) ≤ starMean p z (fun x => starValue x j) := by
  have h : starMean p z (fun x => -((j : ℝ) + 1) + 0*x + 0*x^2) ≤
      starMean p z (fun x => starValue x j) := by
    apply starMean_mono
    intro q hq
    rw [zero_mul, zero_mul, add_zero, add_zero]
    rcases le_total (lastContent p z q) 2 with hx | hx
    · exact (abs_le.1 (abs_starValue_le (ha q hq) hx j)).1
    · exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) j]) (starValue_increasing hx j).1
  rw [starMean_quad] at h
  simpa only [zero_mul, add_zero] using h

end Lieb.Tableau
