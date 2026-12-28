/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Geometry
public import LeanPool.FourTranslations.Scale

/-! # The ordered vertices of a regular polygon -/
@[expose] public section

namespace FourTranslations
open Conjugates
open scoped ComplexConjugate Real
noncomputable section
variable {n i j : ℕ} {r : ℂ}

theorem scaled_of_cross_zero {a b : ℂ} (ha : a ≠ 0) (h : cross a b = 0) :
    ∃ t : ℝ, b = (t : ℂ) * a := by
  have e : (b / a).im = 0 := by
    rw [Complex.div_im, ← sub_div]
    rw [cross_def] at h
    rw [show b.im * a.re - b.re * a.im = 0 by linarith, zero_div]
  have l : ((b / a).re : ℂ) = b / a := by apply Complex.ext <;> simp [e]
  exact ⟨_, by rw [l, div_mul_cancel₀ _ ha]⟩

theorem cross_zero_unit {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (e : cross a b = 0) : b = a ∨ b = -a := by
  obtain ⟨t, rfl⟩ := scaled_of_cross_zero (norm_ne_zero_iff.mp (ha ▸ one_ne_zero)) e
  rw [norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hb with rfl | rfl <;> simp

theorem radial_zero (n : ℕ) (u : ℂ) : radial n u 0 = u := by simp [radial]

theorem radial_end (hn : 3 ≤ n) (u : ℂ) : radial n u n = u := by
  rw [radial, (step_primitive (by omega : 0 < n)).pow_eq_one, mul_one]

theorem radial_succ (n : ℕ) (u : ℂ) (i : ℕ) :
    radial n u (i + 1) = radial n u i * step n := by rw [radial, radial, pow_succ, mul_assoc]

theorem radial_norm (n : ℕ) (u : ℂ) (i : ℕ) : ‖radial n u i‖ = ‖u‖ := by
  rw [radial, norm_mul, unit_power, mul_one]

theorem cross_radial (n : ℕ) (u : ℂ) (i : ℕ) :
    cross (radial n u i) (radial n u (i + 1)) = ‖u‖^2 * (step n).im := by
  rw [radial_succ]
  conv_lhs => lhs; rw [← mul_one (radial n u i)]
  rw [cross_mul, radial_norm]
  simp [cross]

theorem radial_pos (hn : 3 ≤ n) (hr : r ≠ 0) (i : ℕ) :
    0 < cross (radial n r i) (radial n r (i + 1)) := by
  rw [cross_radial]
  exact mul_pos (pow_pos (norm_pos_iff.mpr hr) _) (step_pos hn)

theorem side_ne (hn : 3 ≤ n) (hr : r ≠ 0) (i : ℕ) : side n r i ≠ 0 := by
  intro e
  have h := radial_pos hn hr i
  rw [sub_eq_zero.mp e, cross_self] at h
  exact lt_irrefl _ h

theorem side_eq (n : ℕ) (u : ℂ) (i : ℕ) :
    side n u i = u * (step n - 1) * step n ^ i := by
  rw [side, radial, radial, pow_succ]; ring

theorem side_norm (n : ℕ) (u : ℂ) (i : ℕ) : ‖side n u i‖ = ‖side n u 0‖ := by
  rw [side_eq, side_eq n u 0, norm_mul, unit_power, mul_one, pow_zero, mul_one]

theorem area_eq (n : ℕ) (u : ℂ) : area n u = n * (‖u‖^2 * (step n).im) / 2 := by
  have h := cross_radial n u 0
  rw [radial_zero] at h
  rw [area, h]

theorem side_area (hn : 3 ≤ n) (u : ℂ) :
    n * slope (step n) * ‖side n u 0‖^2 = 4 * area n u := by
  have norm : ‖step n - 1‖^2 = 2 - 2 * (step n).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      show ‖step n‖ = 1 from rot_norm _]
    simp; ring
  have s : slope (step n) * (2 - 2 * (step n).re) = 2 * (step n).im := by
    rw [slope, div_mul_eq_mul_div, div_eq_iff (step_pos hn).ne']
    nlinarith only [unit_sum (show ‖step n‖ = 1 from rot_norm _)]
  rw [side_eq, pow_zero, mul_one, norm_mul, mul_pow, norm, area_eq]
  linear_combination (n : ℝ) * ‖u‖^2 * s

theorem step_half {h : ℕ} (hh : 0 < h) : step (h + h) ^ h = -1 := by
  have e : (h : ℝ) ≠ 0 := by positivity
  rw [step_pow, Nat.cast_add,← two_mul, div_self (by positivity : (2 : ℝ) * h ≠ 0), one_mul, rot_pi]

theorem radial_half {h : ℕ} (hh : 0 < h) (u : ℂ) (i : ℕ) :
    radial (h + h) u (h + i) = -radial (h + h) u i := by
  simp [radial, pow_add, step_half hh]

theorem side_half {h : ℕ} (hh : 0 < h) (u : ℂ) (i : ℕ) :
    side (h + h) u (h + i) = -side (h + h) u i := by
  simp [side_eq, pow_add, step_half hh]

private theorem doubled_mod (hi : i < n) :
    2 * i % n = if 2 * i<n then 2 * i else 2 * i - n := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ 2 * i), Nat.mod_eq_of_lt (by omega : 2 * i - n<n)]

theorem parallel_index (hn : 3 ≤ n) (hr : r ≠ 0) (hi : i < n) (hj : j < n)
    (e : cross (side n r i) (side n r j) = 0) :
    i = j ∨ 2 * i = 2 * j + n ∨ 2 * j = 2 * i + n := by
  have nz := side_ne hn hr 0
  rw [side_eq, pow_zero, mul_one] at nz
  rw [side_eq, side_eq n r j, cross_mul] at e
  have h := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))
  have eq : step n ^ (2 * i) = step n ^ (2 * j) := by
    rw [Nat.mul_comm, Nat.mul_comm 2 j, pow_mul, pow_mul]
    rcases cross_zero_unit (unit_power _ _) (unit_power _ _) h with b | b
    · rw [b]
    rw [b]; ring
  have p : 0 < n := by omega
  rw [step_mod p, step_mod p (2 * j)] at eq
  have a := (step_primitive p).pow_inj (Nat.mod_lt _ p) (Nat.mod_lt _ p) eq
  rw [doubled_mod hi, doubled_mod hj] at a
  split_ifs at a <;> omega

end
end FourTranslations
