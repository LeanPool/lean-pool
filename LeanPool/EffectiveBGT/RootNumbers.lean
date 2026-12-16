/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootLetters

/-! Explicit constants for the analytic iteration. These bounds depend
on the log of the speed ratio, including in the coloring cost. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset


/-- The reciprocal of the integral scale parameter. -/
def ρ (u : ℕ) := (u : ℝ)⁻¹
/-- The speed after doubling the base speed `i` times. -/
def speed (u i : ℕ) := u ^ 1700 * 2 ^ i
/-- The tolerance increased linearly with the scale index. -/
def level (u i : ℕ) := ρ u ^ 10 + (i : ℝ) * ρ u ^ 11

variable {u a i : ℕ}

/-- The lower bound on the scale parameter used in the numerical comparisons. -/
structure Size (u : ℕ) : Prop where
  lower : 10000 ≤ u

namespace Size
variable (h : Size u)
include h

theorem pos : 0 < u := lt_of_lt_of_le (by decide) h.lower
theorem real : 10000 ≤ (u : ℝ) := by exact_mod_cast h.lower
theorem up : 0 < (u : ℝ) := Nat.cast_pos.mpr h.pos
theorem one : 1 ≤ (u : ℝ) := by linarith only [h.real]
theorem rp : 0 < ρ u := inv_pos.mpr h.up
theorem small : 10000 * ρ u ≤ 1 := by rw [ρ, mul_inv_le_iff₀ h.up, one_mul]; exact h.real
theorem rn : ρ u ≤ 1 := by linarith only [h.small]

theorem mono {i j : ℕ} (le : i ≤ j) : ρ u ^ j ≤ ρ u ^ i := tiny_mono h.rp h.small le
theorem tiny {i j : ℕ} (lt : i < j) : 10000 * ρ u ^ j ≤ ρ u ^ i := tiny_pow h.rp h.small lt

theorem grow {i j : ℕ} (lt : i < j) : 10000 * (u : ℝ) ^ i ≤ (u : ℝ) ^ j := by
  apply (mul_le_mul_of_nonneg_right h.real (show 0 ≤ (u : ℝ) ^ i by positivity)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ h.one lt

theorem time (i : ℕ) : (u : ℝ) ^ i * ρ u ^ i = 1 := by
  rw [ρ, inv_pow, mul_inv_cancel₀ (pow_pos h.up _).ne']

theorem adjust (i j : ℕ) :
    (u : ℝ) ^ i * ρ u ^ (i + j) = ρ u ^ j := by rw [pow_add, ← mul_assoc, h.time, one_mul]

theorem reduce (i j : ℕ) :
    ρ u ^ i * (u : ℝ) ^ (i + j) = (u : ℝ) ^ j := by rw [pow_add, ← mul_assoc, mul_comm (ρ _ ^ _),
        h.time, one_mul]

theorem cap (hi : i ≤ u) : level u i ≤ 2 * ρ u ^ 10 := by
  have b := h.adjust 1 10
  rw [pow_one, show 1 + 10 = 11 by decide] at b
  unfold level
  linarith only [b, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ u)
    (pow_nonneg h.rp.le 11)]

omit h in
theorem level_next (i : ℕ) : level u (i + 1) = level u i + ρ u ^ 11 := by
  unfold level
  push_cast
  ring

theorem slow : 10 ≤ (u : ℝ) ^ 1700 := by
  have e := h.grow (by decide : 0 < 1700)
  rw [pow_zero] at e
  linarith

theorem slower : 2 * (u : ℝ) ^ 125 ≤ (u : ℝ) ^ 1700 := by
  linarith only [h.grow (by decide : 125 < 1700), show 0 ≤ (u : ℝ) ^ 125 by positivity]

theorem cheap : 8 * ρ u ^ 10 + 2 * ρ u ^ 315 ≤ 1 / 2 := by
  have p := h.tiny (by decide : 0 < 10)
  rw [pow_zero] at p
  linarith only [p, h.mono (by decide : 10 ≤ 315)]

theorem tiny_tilt : 16 * ((u : ℝ) ^ 125) ^ 2 * ρ u ^ 500 ≤ 1 := by
  rw [mul_assoc, ← pow_mul, show 125 * 2 = 250 by decide, h.adjust 250 250]
  have p := h.tiny (by decide : 0 < 250)
  rw [pow_zero] at p
  linarith only [p]

theorem net_cost : ((u : ℝ) ^ 125)⁻¹ * (u : ℝ) ^ 100 + 8 * (u : ℝ) ^ 125 * ρ u ^ 500 ≤ ρ u ^ 20 :=
    by
  rw [← inv_pow, ← ρ, mul_comm (ρ u ^ _), h.adjust 100 25, mul_assoc, h.adjust 125 375]
  linarith only [h.tiny (by decide : 20 < 25), h.mono (by decide : 25 ≤ 375),
    pow_nonneg h.rp.le 25]

theorem rate : 4 * (u : ℝ) ^ 125 * ρ u ^ 155 + 64 * ((u : ℝ) ^ 125) ^ 3 * ρ u ^ 500 ≤ ρ u ^ 20 := by
  rw [mul_assoc, h.adjust 125 30, mul_assoc, ← pow_mul, show 125 * 3=375 by decide, h.adjust 375
      125]
  linarith only [h.tiny (by decide : 20 < 30), h.mono (by decide : 30 ≤ 125),
    pow_nonneg h.rp.le 30]

theorem drop : 2 * ρ u ^ 315 + 4 * ((u ^ 325 : ℕ) : ℝ)⁻¹ / 4 + ρ u ^ 312 ≤ (ρ u ^ 155) ^ 2 / 8 := by
  rw [Nat.cast_pow, ← inv_pow, ← ρ, ← pow_mul, show 155 * 2 = 310 by decide]
  linarith only [h.tiny (by decide : 310 < 312), h.mono (by decide : 312 ≤ 315),
    h.mono (by decide : 312 ≤ 325), pow_nonneg h.rp.le 312]

theorem cut_budget :
    32 * (2 * ((u ^ 325 : ℕ) : ℝ) ^ 3) ^ 2 ≤ ρ u ^ 500 * ((u : ℝ) ^ 1230) ^ 2 := by
  rw [Nat.cast_pow, ← pow_mul, ← pow_mul, show 1230 * 2 = 2460 by decide, h.reduce 500 1960,
    mul_pow, ← pow_mul, show 325 * 3 * 2 = 1950 by decide]
  linarith only [h.grow (by decide : 1950 < 1960), show 0 ≤ (u : ℝ) ^ 1950 by positivity]

theorem proj_budget :
    3 * ρ u ^ 330 + 5 * ((u : ℝ) ^ 1230 / (u : ℝ) ^ 1700) ≤ ((u ^ 325 : ℕ) : ℝ)⁻¹ := by
  rw [div_eq_mul_inv, ← inv_pow, ← ρ, h.adjust 1230 470, Nat.cast_pow, ← inv_pow, ← ρ]
  linarith only [h.tiny (by decide : 325 < 330), h.mono (by decide : 330 ≤ 470),
    pow_nonneg h.rp.le 330]

end Size
end BGT.Root
