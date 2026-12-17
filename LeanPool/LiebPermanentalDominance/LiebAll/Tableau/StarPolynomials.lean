/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.StarLaw

/-!
# Pointwise bounds for the marked polynomials

The conserved quadratic form in two successive Chebyshev values gives both
bounds on the interval from zero to two. Above two, comparison of successive
differences shows that the value divided by the argument squared increases
from degree two onwards.
-/

public section

namespace Lieb.Tableau

open Polynomial

/-- Real values of the marked polynomials. -/
@[expose] noncomputable def starValue (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | j + 2 => x * starValue x (j + 1) - starValue x j

theorem eval_starPoly (x : ℝ) (j : ℕ) :
    (starPoly j).eval (x : ℂ) = (starValue x j : ℂ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [starPoly, starValue]
  | one => simp [starPoly, starValue]
  | more j ih ih' =>
    rw [starPoly, eval_sub, eval_mul, ih, ih', eval_X, starValue]
    push_cast
    ring

theorem markedTrace_starPoly {n : ℕ} (p : Nat.Partition (n + 1)) (z : ℝ) (i : Fin (n + 1))
    (j : ℕ) :
    markedTrace p z i (starPoly j) 1 = (starMean p z (fun x => starValue x j) : ℂ) :=
  markedTrace_eq_starMean p z i _ _ (fun t => eval_starPoly t j)

theorem starValue_energy (x : ℝ) (j : ℕ) :
    starValue x j ^ 2 + starValue x (j + 1) ^ 2 -
      x * starValue x j * starValue x (j + 1) = 1 := by
  induction j with
  | zero => simp [starValue, sq]
  | succ j ih =>
    rw [show starValue x (j + 2) = _ by rw [starValue]]
    linear_combination ih

theorem starValue_sq_le (x : ℝ) (j : ℕ) : 4 * (starValue x j ^ 2 - 1) ≤
    x ^ 2 * starValue x j ^ 2 := by
  have h := starValue_energy x j
  nlinarith only [h, sq_nonneg (2 * starValue x (j + 1) - x * starValue x j)]

theorem abs_starValue_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (j : ℕ) :
    |starValue x j| ≤ j + (1 : ℝ) := by
  induction j with
  | zero => simp [starValue]
  | succ j ih =>
    have h := starValue_energy x j
    have hx2 : x ^ 2 ≤ 4 := by nlinarith
    have hsq : (starValue x (j + 1) - x / 2 * starValue x j) ^ 2 ≤ 1 := by
      nlinarith only [h, mul_le_mul_of_nonneg_right hx2 (sq_nonneg (starValue x j))]
    have hab : |starValue x (j + 1) - x / 2 * starValue x j| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith only [hsq]
    calc
      _ ≤ |starValue x (j + 1) - x / 2 * starValue x j| + |x / 2 * starValue x j| :=
        (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _))
      _ ≤ 1 + (1 * (j + (1 : ℝ))) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / 2)]
        exact add_le_add hab (mul_le_mul (by linarith only [hx']) ih (abs_nonneg _) zero_le_one)
      _ = _ := by push_cast; ring

/-- Any uniform cap gives a linear majorant in the squared argument.
Taking the cap `j+1` yields slope `(j+1)² / (4(j+2))`. -/
theorem abs_starValue_le_chord {x b c : ℝ} {j : ℕ} (hb : |starValue x j| ≤ b)
    (hc : 0 ≤ c) (hs : b ^ 2 ≤ 4 * c * (b + 1)) :
    |starValue x j| ≤ 1 + c * x ^ 2 := by
  set y := |starValue x j|
  have hy : 0 ≤ y := abs_nonneg _
  have hyb : 0 ≤ b := hy.trans hb
  by_cases h : y ≤ 1
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hy' : 1 < y := lt_of_not_ge h
  have hscale : y ^ 2 ≤ 4 * c * (y + 1) := by
    apply le_of_mul_le_mul_left _ (show 0 < b + 1 by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ y + 1 by positivity)
    have h₂ := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b*y+b+y by positivity)
    linarith only [h₁, h₂]
  have hsq : 4 * (y ^ 2 - 1) ≤ x ^ 2 * y ^ 2 := by
    unfold y
    rw [sq_abs]
    exact starValue_sq_le x j
  apply le_of_mul_le_mul_right _ (show 0 < y ^ 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hsq hc,
    mul_le_mul_of_nonneg_right hscale (sub_nonneg.2 hy'.le)]

theorem starValue_increasing {x : ℝ} (hx : 2 ≤ x) (j : ℕ) :
    1 ≤ starValue x j ∧ starValue x j ≤ starValue x (j + 1) := by
  induction j with
  | zero => simp only [starValue]; exact ⟨le_rfl, by linarith⟩
  | succ j ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [show starValue x (j + 2) = _ by rw [starValue]]
    nlinarith only [hx, ih.1, ih.2]

private theorem starValue_scaled_step {x b : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b) (j : ℕ) :
    let D := fun i => x ^ 2 * starValue b i - b ^ 2 * starValue x i
    0 ≤ D (j + 2) ∧ D (j + 2) ≤ D (j + 3) := by
  dsimp only
  induction j with
  | zero =>
    norm_num [starValue]
    constructor
    · nlinarith only [hx, hxb]
    · have h := mul_nonneg (sub_nonneg.2 hxb)
        (show 0 ≤ x^2*b^2 + 2*x*b - x - b by
          nlinarith [sq_nonneg (x*b)])
      linarith only [h]
  | succ j ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [show starValue b (j + 4) = _ by rw [starValue],
      show starValue x (j + 4) = _ by rw [starValue]]
    have h := mul_nonneg (sub_nonneg.mpr hxb) (mul_nonneg (sq_nonneg b)
      ((show (0 : ℝ) ≤ 1 by norm_num).trans (starValue_increasing hx (j + 3)).1))
    have h' := mul_nonneg (sub_nonneg.mpr (hx.trans hxb)) (ih.1.trans ih.2)
    linarith only [ih.2, h, h']

theorem abs_starValue_large {x b c : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b) {j : ℕ} (hj : 2 ≤ j)
    (hs : starValue b j ≤ 1 + c * b ^ 2) : |starValue x j| ≤ 1 + c * x ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := (starValue_scaled_step hx hxb j).1
  have hpos : 0 < b := by linarith
  rw [abs_of_nonneg (zero_le_one.trans (starValue_increasing hx _).1)]
  apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
  have hsq : x ^ 2 ≤ b ^ 2 := by nlinarith only [hx, hxb]
  linarith only [h, hsq, mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

end Lieb.Tableau
