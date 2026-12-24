/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Basic

/-!
Two consecutive positive hub counts cannot have equal scores. A tie would
force the square roots of two integer radicands to be rational, so both
radicands would be squares. Halving them then gives incompatible parities.
-/

@[expose] public section


namespace SixthSombor

private theorem square_of_rational {m : ℕ} {x : ℝ} (h : x ^ 2 = m)
    (r : ℚ) (hr : (r : ℝ) = x) : IsSquare m := by
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨r, Rat.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [hr, ← pow_two, h]

/-- A rational ratio of the two squared denominators forces both roots
to be rational when they are distinct and larger than one. -/
private theorem squares_of_ratio {m n : ℕ} {x y : ℝ}
    (hm : x ^ 2 = m) (hn : y ^ 2 = n) (hx : 1 < x) (hxy : x < y)
    (q : ℚ) (hq : (1 + y) ^ 2 = (q : ℝ) * (1 + x) ^ 2) :
    IsSquare m ∧ IsSquare n := by
  let c : ℚ := (q * (1 + m) - (1 + n)) / 2
  have hc : (c : ℝ) = y - (q : ℝ) * x := by
    unfold c
    push_cast
    rw [← hm, ← hn]
    linarith only [hq]
  have hqne : (q : ℝ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hq
    nlinarith [sq_nonneg y]
  have hcne : (c : ℝ) ≠ 0 := by
    intro he
    have hzero : y = (q : ℝ) * x := sub_eq_zero.mp (hc.symm.trans he)
    have hprod := mul_pos (sub_pos.mpr hxy)
      (show 0 < x * y - 1 by nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hx.trans hxy))])
    nlinarith only [congrArg (x * ·) hq, congrArg (· * (1 + x) ^ 2) hzero, hprod]
  let r : ℚ := (n - q ^ 2 * m - c ^ 2) / (2 * q * c)
  have hr : (r : ℝ) = x := by
    unfold r
    push_cast
    rw [← hm, ← hn, div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hqne) hcne), hc]
    ring
  refine ⟨square_of_rational hm r hr, square_of_rational hn (q * r + c) ?_⟩
  push_cast
  rw [hr, hc]
  ring

private theorem even_of_double_square {m : ℕ} (h : IsSquare (2 * m)) : Even m := by
  obtain ⟨a, ha⟩ := h
  have he : Even (a * a) := by rw [← ha]; simp
  obtain ⟨b, hb⟩ := (Nat.even_mul.mp he).elim id id
  refine ⟨b * b, ?_⟩
  rw [hb] at ha
  nlinarith

private def rad (n i : ℕ) := 2 * (i ^ 2 + (n - 1) ^ 2)

private def num (n i : ℕ) := (n - i) * i * ((n - 1) ^ 2 - i ^ 2) ^ 2

private theorem denom_rewrite (r : ℝ) :
    (Real.sqrt 2 + 2 * r) ^ 2 = 2 * (1 + Real.sqrt 2 * r) ^ 2 := by
  linear_combination (1 - 2 * r ^ 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem candidate_form {n i : ℕ} (hi : 1 ≤ i) (hin : i < n - 1) :
    candidate n i = (num n i : ℝ) / (2 * (1 + Real.sqrt (rad n i)) ^ 2) := by
  have hs : i ^ 2 ≤ (n - 1) ^ 2 := by gcongr
  have h₁ : i ≤ n := by omega
  have h₂ : 1 ≤ n := by omega
  unfold candidate g Q F num rad
  push_cast [Nat.cast_sub hs, Nat.cast_sub h₁, Nat.cast_sub h₂]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, denom_rewrite,
    ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  ring

/-- Adjacent interior hub counts have distinct sixth Sombor scores. -/
theorem no_tie {n i : ℕ} (hi : 1 ≤ i) (hin : i + 1 < n - 1) :
    candidate n i ≠ candidate n (i + 1) := by
  have hi' : i < n - 1 := by omega
  have hnum : 0 < num n i := by
    have h₁ : 0 < n - i := by omega
    have h₂ : 0 < (n - 1) ^ 2 - i ^ 2 := Nat.sub_pos_of_lt (by gcongr)
    unfold num
    positivity
  have hx : 1 < Real.sqrt (rad n i) := by
    have hrad : 1 < rad n i := by unfold rad; nlinarith
    have hr : (1 : ℝ) < rad n i := by exact_mod_cast hrad
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (rad n i)),
      Real.sqrt_nonneg (rad n i)]
  have hxy : Real.sqrt (rad n i) < Real.sqrt (rad n (i + 1)) := by
    have hrad : rad n i < rad n (i + 1) := by unfold rad; nlinarith
    exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hrad)
  intro h
  rw [candidate_form hi hi', candidate_form (by omega : 1 ≤ i+1) hin,
    div_eq_div_iff (by positivity) (by positivity)] at h
  let q : ℚ := num n (i+1) / (num n i : ℚ)
  have hq : (1 + Real.sqrt (rad n (i+1))) ^ 2 =
      (q : ℝ) * (1 + Real.sqrt (rad n i)) ^ 2 := by
    unfold q
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linarith only [h]
  obtain ⟨hs, ht⟩ := squares_of_ratio (Real.sq_sqrt (Nat.cast_nonneg _))
    (Real.sq_sqrt (Nat.cast_nonneg _)) hx hxy q hq
  have he := even_of_double_square hs
  have he' := even_of_double_square ht
  simp only [Nat.even_add, Nat.even_pow] at he he'
  simp only [Nat.even_iff] at he he'
  omega

end SixthSombor
