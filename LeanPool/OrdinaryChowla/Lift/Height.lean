/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Scale

/-! # Separation of rational and residual equations at the final height -/

@[expose] public section

namespace Chowla.Lift

noncomputable section
namespace Scale

variable {Y Q H : ℝ} {N k m : ℕ}

/-- A polynomial bound for every single prime power. -/
theorem prime_power (h : Scale Y Q N) (k : ℕ) : (2 * Q) ^ k ≤ Y ^ (exponent k) := by
  have hQ := h.qpos
  have hY := h.ypos
  have h1 : 2 * Q ≤ Y ^ 2 := h.prime_bound.trans (pow_le_pow_left₀ h.npos.le h.size 2)
  apply (pow_le_pow_left₀ (by positivity) h1 k).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith [h.y16]) (by unfold exponent; omega)

/-- Rounding up the number of lifts gives more than enough precision. -/
theorem multiplier (h : Scale Y Q N) (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (hm : Q ^ (rounds Y) ≤ (m : ℝ)) : Y ^ (4 * exponent k + 2) ≤ (m : ℝ) := by
  have hQ := h.qpos
  have hY := h.ypos
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  apply le_trans _ hm
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  have hin : Real.log Y ^ 2 ≤ (rounds Y : ℝ) :=
    (pow_le_pow_right₀ h.log_one (show 2 ≤ 10 by decide)).trans (Nat.le_ceil _)
  have he : 4 * (exponent k : ℝ) + 2 ≤ Real.log Y / 2 := by linarith [h.large]
  linarith only [hin, mul_le_mul_of_nonneg_right he hy,
    mul_le_mul_of_nonneg_left h.logQ (Nat.cast_nonneg (rounds Y))]

theorem small_error (h : Scale Y Q N) (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (hm : Q ^ (rounds Y) ≤ (m : ℝ)) (hH : 1 ≤ H) :
    let R := Y ^ (exponent k)
    let ε := 1 / (10 * ((m : ℝ) * H))
    R ^ 2 * (ε + 2 * (2 * Q) ^ k * (2 * length Y N * R * ε)) < 1 := by
  let R := Y ^ (exponent k)
  have hQ := h.qpos
  have hY := h.ypos
  have hm' := (pow_pos hQ (rounds Y)).trans_le hm
  have hH' := zero_lt_one.trans_le hH
  have hR : 1 ≤ R := one_le_pow₀ (by linarith [h.y16])
  have hR' := zero_lt_one.trans_le hR
  have hl : (length Y N : ℝ) ≤ 5 * Y :=
    h.len.trans (mul_le_mul_of_nonneg_left (h.log_q.trans h.upper) (by norm_num))
  have hmR : R ^ 4 * Y ^ 2 ≤ (m : ℝ) * H := by
    apply le_trans _ (le_mul_of_one_le_right hm'.le hH)
    unfold R
    rw [← pow_mul, ← pow_add, Nat.mul_comm (exponent k)]
    exact h.multiplier hk hm
  have hsmall : R ^ 2 + 4 * (2 * Q) ^ k * length Y N * R ^ 3 < 10 * ((m : ℝ) * H) := by
    calc
      _ ≤ R ^ 4 + 4 * R * (5 * Y) * R ^ 3 := by
        apply add_le_add (pow_le_pow_right₀ hR (by decide))
        have hp : (2 * Q) ^ k ≤ R := h.prime_power k
        gcongr
      _ = (1 + 20 * Y) * R ^ 4 := by ring
      _ < (10 * Y ^ 2) * R ^ 4 :=
        mul_lt_mul_of_pos_right (by nlinarith [h.y16]) (by positivity)
      _ = 10 * (R ^ 4 * Y ^ 2) := by ring
      _ ≤ _ := by gcongr
  change R ^ 2 * (1 / (10 * ((m : ℝ) * H)) + 2 * (2 * Q) ^ k *
    (2 * length Y N * R * (1 / (10 * ((m : ℝ) * H))))) < 1
  field_simp
  linarith only [hsmall]

end Scale
end
end Chowla.Lift
