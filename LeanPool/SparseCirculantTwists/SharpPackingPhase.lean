/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpPackingExample
public import LeanPool.SparseCirculantTwists.ModePacking

/-! A quantitative phase bound for the extremal radix-four orbit. -/

@[expose] public section

noncomputable section
namespace Twist.RootGap.Orbit
open Lower Real
variable {n d : ℕ} [NeZero n]

/-- Twist index used for the sharp base-four packing construction. -/
def center (n : ℕ) : ℕ := (n + 1) / 4

omit [NeZero n] in
theorem param (hd : 3 ≤ d) (hn : 3 * n = 2 * 4 ^ d + 1) :
    43 ≤ n ∧ 4 * center n = n + 1 ∧ 0 < center n ∧ center n < n ∧ n ≤ 12 * 4 ^ (d - 2) := by
  have he : 4 ^ d = 4 ^ (d - 2) * (16 : ℕ) := by
    rw [show (16 : ℕ) = 4 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hm : (4 : ℕ) ^ 1 ≤ 4 ^ (d - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold center
  omega

omit [NeZero n] in
theorem center_mul (hd : 3 ≤ d) (hn : 3 * n = 2 * 4 ^ d + 1) :
    (center n : ZMod n) * 4 = 1 := by
  have h := congrArg (fun m : ℕ => (m: ZMod n)) (param hd hn).2.1
  simpa [mul_comm] using h

private theorem rho_forward {u : ZMod n} (h : 12 * u.val < n) : rho (u * 4) = 4 * rho u := by
  have he : u * 4 = (↑(u.val * 4 : ℕ): ZMod n) := by simp
  rw [he, rho, rho, ZMod.val_natCast_of_lt (by omega)]
  rw [min_eq_left (by omega), min_eq_left (by omega)]
  push_cast
  ring

private theorem grow {u : ZMod n} (h : rho u < 1 / 12) : rho (u * 4) = 4 * rho u := by
  have hm : 12 * min u.val (n - u.val) < n := by
    rw [rho, div_lt_div_iff₀ (by exact_mod_cast NeZero.pos n) (by norm_num)] at h
    exact_mod_cast (show (12 : ℝ) * (min u.val (n - u.val): ℕ) < n by linarith)
  by_cases hv : 12 * u.val < n
  · exact rho_forward hv
  have he : u ≠ 0 := by intro e; simp [e, NeZero.pos n] at hv
  have hh : 12 * (-u).val < n := by rw [ZMod.neg_val, ite_eq_right he]; omega
  simpa only [neg_mul, rho_neg] using rho_forward hh

theorem separated_tail (hd : 3 ≤ d) (hn : 3 * n = 2 * 4 ^ d + 1) (k : ZMod n) (hk : k ≠ 0) :
    ∃ i < d - 1, 1 / 12 ≤ rho (k * 4 ^ (i + 1)) := by
  have hk' : k * 4 ≠ 0 := by
    intro h
    apply hk
    calc
      k = k * ((center n : ZMod n) * 4) := by rw [center_mul hd hn, mul_one]
      _ = k * 4 * (center n: ZMod n) := by ring
      _ = 0 := by rw [h, zero_mul]
  have huv : 1 ≤ min (k * 4).val (n - (k * 4).val) := by
    have hx := ZMod.val_lt (k * 4)
    have hy : (k * 4).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  by_contra! hf
  have hlow (i : ℕ) (hi : i < d - 1) :
      (4 : ℝ) ^ i ≤ rho (k * 4 ^ (i + 1)) * n := by
    induction i with
    | zero =>
      rw [pow_zero, zero_add, pow_one, rho, div_mul_cancel₀ _ hnr.ne']
      exact_mod_cast huv
    | succ i ih =>
      have h := ih (by omega)
      have h' := grow (hf i (by omega))
      rw [pow_succ (4: ZMod n) (i + 1), ← mul_assoc, h', pow_succ]
      linarith
  have hhi : d - 2 < d - 1 := by omega
  have hlo := hlow (d - 2) hhi
  have hu := mul_lt_mul_of_pos_right (hf (d - 2) hhi) hnr
  have hc : (n : ℝ) ≤ 12 * 4 ^ (d - 2) := by exact_mod_cast (param hd hn).2.2.2.2
  linarith

omit [NeZero n] in
theorem center_loss (hd : 3 ≤ d) (hn : 3 * n = 2 * 4 ^ d + 1) :
    -(3 / 80: ℝ) ≤ cos (twist (↑(center n) : ZMod n) 1) := by
  have hh := param hd hn
  have hnr : (43 : ℝ) ≤ n := by exact_mod_cast hh.1
  have hp : (0 : ℝ) < n := by linarith
  have he : (4 : ℝ) * center n = n + 1 := by exact_mod_cast hh.2.1
  have ha : twist (↑(center n) : ZMod n) 1 = π / 2 + π / (2 * n) := by
    rw [twist, mul_one, angle, ZMod.val_natCast_of_lt hh.2.2.2.1]
    field_simp
    norm_num
    linarith only [he]
  rw [ha, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub]
  have hpi : π / (2 * n) ≤ 3 / 80 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  linarith [Real.sin_le (show 0 ≤ π / (2 * n) by positivity)]

theorem tail_cos (hd : 3 ≤ d) (hn : 3 * n = 2 * 4 ^ d + 1) (i : ℕ) (hi : i < d - 1) :
    5 / 8 ≤ cos (twist (↑(center n) : ZMod n) (4 ^ (i + 1))) := by
  have hu : 32 * (4 : ℕ) ^ i ≤ 3 * n := by
    have ha : (4 : ℕ) ^ (i + 2) ≤ 4 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at ha
    omega
  have huv : (4 : ℕ) ^ i < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hmul : (center n : ZMod n) * 4 ^ (i + 1) = (↑(4 ^ i: ℕ): ZMod n) := by
    rw [pow_succ', ←mul_assoc, center_mul hd hn, one_mul]
    norm_num
  rw [twist, hmul, angle, ZMod.val_natCast_of_lt huv, ← Real.sin_pi_div_two_sub]
  have hl : 2 * π*↑(4 ^ i: ℕ) / n ≤ 3 * π / 16 := by
    rw [div_le_iff₀ hnr]
    have hv : (32 : ℝ)*↑(4 ^ i: ℕ) ≤ 3 * n := by exact_mod_cast hu
    linarith only [mul_le_mul_of_nonneg_left hv pi_pos.le]
  have hh := Real.mul_le_sin (x := π / 2 - 2 * π*↑(4 ^ i: ℕ) / n)
    (by linarith [pi_pos]) (by linarith [show 0 ≤ 2 * π*↑(4 ^ i: ℕ) / n by positivity])
  apply le_trans _ hh
  rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
  linarith

theorem mode_drop (u : ZMod n) (hu : 1 / 12 ≤ rho u) :
    1 / 8 ≤ 1 - cos (angle u) := by
  rw [← cos_rho]
  have hp : π / 6 ≤ 2 * π * rho u := by nlinarith [pi_pos]
  have hq : 2 * π * rho u ≤ π := by nlinarith [pi_pos, rho_half u]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / 6 by positivity) hq hp
  rw [Real.cos_pi_div_six] at h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end Twist.RootGap.Orbit
