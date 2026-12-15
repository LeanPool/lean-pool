/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapScale

/-! Interpolating the discrete absolute gap at arbitrary real logarithms. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Real

/-- Power used to fit the discrete descent ball into the original ball. -/
def interpolationPower : ℕ := 20000

private theorem nearby_ratio_pow : (10001 / 10000 : ℝ) ^ dominationExponent ≤ 2 := by
  have small : (10001 / 10000 : ℝ) ^ 100 ≤ 1011 / 1000 := by norm_num
  calc
    _ = ((10001 / 10000 : ℝ) ^ 100) ^ 10 := pow_mul _ _ _
    _ ≤ (1011 / 1000 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) small _
    _ ≤ 2 := by norm_num

private theorem shrink_ratio_pow :
    (interpolationPower : ℝ) * (49 / 50 : ℝ) ^ descentExponent ≤ 1 := by
  have small : (49 / 50 : ℝ) ^ 100 ≤ 2 / 15 := by norm_num
  have split : (49 / 50 : ℝ) ^ descentExponent = ((49 / 50 : ℝ) ^ 100) ^ 5 :=
    pow_mul (49 / 50 : ℝ) 100 5
  rw [split]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 5)
    (by positivity)).trans (by norm_num [interpolationPower])

private theorem expand_ratio_pow : (1021 / 1000 : ℝ) ^ descentExponent ≤ 40000 := by
  have small : (1021 / 1000 : ℝ) ^ 100 ≤ 8 := by norm_num
  calc
    _ = ((1021 / 1000 : ℝ) ^ 100) ^ 5 := pow_mul _ _ _
    _ ≤ (8 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) small _
    _ ≤ 40000 := by norm_num

private theorem power_dominance_base (base limit : ℕ)
    (basis : base = 2 ^ 20) (bound : 20 * dominationExponent ≤ limit) :
    base ^ dominationExponent ≤ 2 ^ limit := by
  rw [basis, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) bound

/-- 2^u dominates the powers needed for the rotation recurrence. -/
theorem dominates_of_large (u : ℕ) (big : 1048576 ≤ u) : u ^ dominationExponent ≤ 2 ^ u := by
  induction u, big using Nat.le_induction with
  | base => exact power_dominance_base _ _ (by decide) (by decide)
  | succ u hu ih =>
    have lo : 1048576 ≤ (u : ℝ) := by exact_mod_cast hu
    have g : ((u : ℝ) + 1) ^ dominationExponent ≤ 2 * (u : ℝ) ^ dominationExponent := by
      calc
        _ ≤ ((10001 / 10000 : ℝ) * u) ^ dominationExponent := by gcongr; linarith
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right nearby_ratio_pow (by positivity)
    rw [pow_succ' (2 : ℕ) u]
    have step : (u + 1) ^ dominationExponent ≤ 2 * u ^ dominationExponent := by
      exact_mod_cast g
    exact step.trans (Nat.mul_le_mul_left _ ih)

/-- The explicit slowly increasing exponent in the quantitative growth-gap statement. -/
def exponent (R : ℕ) : ℝ := (log (R : ℝ)) ^ ((1 : ℝ) / 500) / 4194304

theorem interpolate {R : ℕ} (big : 16 ≤ R) (high : 1 / 2 < exponent R) :
    ∃ u L : ℕ, Scale u L ∧ L ^ interpolationPower ≤ R ∧
      (R : ℝ) ^ (1 + 17 * exponent R) ≤ ((L ^ u : ℕ) : ℝ) := by
  have one : 1 < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have rp : 0 < (R : ℝ) := by linarith
  have rl := log_pos one
  let b := (log (R : ℝ)) ^ ((1 : ℝ) / 500)
  have e : b ^ descentExponent = log (R : ℝ) := by
    have cancel : (1 : ℝ) / 500 * (descentExponent : ℝ) = 1 := by
      norm_num [descentExponent]
    rw [← Real.rpow_mul_natCast rl.le, cancel, rpow_one]
  change 1 / 2 < b / 4194304 at high
  have bp : 0 < b := by linarith
  let u := ⌊(49 / 50 : ℝ) * b⌋₊
  let L := 2 ^ (u ^ descentExponent)
  have upper : (u : ℝ) ≤ 49 / 50 * b := Nat.floor_le (by positivity)
  have lower : (49 / 50 : ℝ) * b < u + 1 := Nat.lt_floor_add_one _
  have ul : 1048576 ≤ (u : ℝ) := by linarith only [high, lower]
  have hu : 1048576 ≤ u := by exact_mod_cast ul
  have h : Scale u L := ⟨hu, dominates_of_large _ hu, rfl⟩
  have lp : 0 < (L : ℝ) := Nat.cast_pos.mpr h.lp
  have ll : log (L : ℝ) = (u : ℝ) ^ descentExponent * log 2 := by
    rw [h.exp, Nat.cast_pow, log_pow, Nat.cast_pow, Nat.cast_ofNat]
  have l2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have l2' : 1 / 2 ≤ log 2 := by
    have t := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ)<2)
    norm_num at t
    linarith
  refine ⟨u, L, h,?_,?_⟩
  · have v : (L : ℝ) ^ interpolationPower ≤ R := by
      rw [← Real.log_le_log_iff (by positivity) rp, log_pow, ll]
      calc
        _ ≤ (interpolationPower : ℝ) * ((49 / 50 : ℝ) * b) ^ descentExponent := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (mul_le_of_le_one_right (by positivity) l2).trans
            (pow_le_pow_left₀ (by positivity) upper _)
        _ ≤ _ := by
          rw [mul_pow, ← mul_assoc, e]
          exact mul_le_of_le_one_left rl.le shrink_ratio_pow
    exact_mod_cast v
  have b1 : b ≤ 1021 / 1000 * u := by linarith only [ul, lower]
  have cap : log (R : ℝ) ≤ 40000 * (u : ℝ) ^ descentExponent := by
    rw [← e]
    apply (pow_le_pow_left₀ bp.le b1 descentExponent).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right expand_ratio_pow (by positivity)
  have price : 1 + 17 * exponent R ≤ (u : ℝ) / 100000 := by
    change 1 + 17 * (b / 4194304) ≤ _
    linarith only [b1, ul]
  rw [Nat.cast_pow, ← Real.log_le_log_iff (Real.rpow_pos_of_pos rp _) (by positivity),
    Real.log_rpow rp, log_pow, ll]
  calc
    _ ≤ (u : ℝ) / 100000 * (40000 * (u : ℝ) ^ descentExponent) :=
      mul_le_mul price cap rl.le (by positivity)
    _ ≤ (u : ℝ) * ((u : ℝ) ^ descentExponent * (1 / 2)) := by
      have nonnegative : 0 ≤ (u : ℝ) * (u : ℝ) ^ descentExponent := by positivity
      calc
        _ = (2 / 5 : ℝ) * ((u : ℝ) * (u : ℝ) ^ descentExponent) := by ring
        _ ≤ (1 / 2 : ℝ) * ((u : ℝ) * (u : ℝ) ^ descentExponent) :=
          mul_le_mul_of_nonneg_right (by norm_num) nonnegative
        _ = _ := by ring
    _ ≤ _ := by gcongr

end BGT.Gap
