/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Energy

/-!
# Comparing endpoint roots using Viète's formulas
-/

@[expose] public section

noncomputable section
namespace Niven

theorem clear_single {x b : ℝ} (hx : 0 < x ∧ x < 1) (h : 1 / x + b / (x - 1) = 0) :
    (1 + b) * x = 1 := by
  have hn := hx.1.ne'
  have hn' := sub_ne_zero.mpr hx.2.ne
  field_simp at h
  linarith

theorem clear_double {x y b : ℝ} (hx : 0 < x ∧ x < 1) (hne : x ≠ y)
    (h : 3 / x + b / (x - 1) + 4 / (x - y) = 0) :
    ((3 + b) * x - 3) * (x - y) + 4 * x * (x - 1) = 0 := by
  have hn := hx.1.ne'
  have hn' := sub_ne_zero.mpr hx.2.ne
  have hn'' := sub_ne_zero.mpr hne
  field_simp at h
  linarith

theorem viete {x y b : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hxy : x < y)
    (h : 3 / x + b / (x - 1) + 4 / (x - y) = 0) (h' : 3 / y + b / (y - 1) + 4 / (y - x) = 0) :
    (b + 7) * (x + y) = 10 ∧ (b + 5) * (b + 7) * x * y = 15 := by
  have e := clear_double hx hxy.ne h
  have f := clear_double hy hxy.ne' h'
  have eq : ((b + 7) * (x + y) - 10) * (x - y) = 0 := by linear_combination e - f
  have s := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hxy.ne))
  refine ⟨s, ?_⟩
  have p : 2 * (b + 5) * x * y = 3 * (x + y) := by
    linear_combination ((x + y) * s - e - f) / 2
  linear_combination ((b + 7) * p + 3 * s) / 2

theorem compare_low {x y : ℝ} (h : x < y) (hs : ((1 : ℝ) + 7) * (x + y) = 10)
    (hp : ((1 : ℝ) + 5) * (1 + 7) * x * y = 15) : x < 1 / 2 := by
  by_contra! h'
  nlinarith only [hp, hs, mul_nonneg (show 0 ≤ x - 1 / 2 by linarith)
    (show 0 ≤ y - 1 / 2 by linarith)]

theorem compare_high {x y b z : ℝ} (hb : 0 < b) (hx : 0 < x) (hz : (b + 7) * z = 1)
    (hs : (b + 7) * (x + y) = 10) (hp : (b + 5) * (b + 7) * x * y = 15) : z < x := by
  have hy : (b + 5) * y < 15 := by
    have y₀ : 0 < y := by
      by_contra! h
      exact (by norm_num : ¬ (15 : ℝ) ≤ 0)
        (hp ▸ (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (b + 5) * (b + 7) * x) h))
    nlinarith [mul_pos (show 0 < b + 7 by linarith) hx]
  by_contra! hn
  have h1 : (b + 7) * x ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ b + 7 by linarith)]
  have h2 := mul_lt_mul_of_pos_left hy (show 0 < (b + 7) * x by positivity)
  nlinarith only [h1, h2, hp]
end Niven
end
