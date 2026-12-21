/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Raise

/-! # Explicit errors and budgets during one length change -/

@[expose] public section
noncomputable section

namespace Chowla.Ladder

/-- Inverse power of the error parameter in the exponential bounds. -/
def z (δ : ℝ) : ℝ := (1 / δ) ^ 100
/-- Width assigned to a single ladder increment. -/
def width (δ : ℝ) : ℝ := δ ^ 4
/-- Target error at the end of the ladder. -/
def goal (δ : ℝ) : ℝ := Real.exp (-z δ / 2)
/-- Exponential error allowance for a comparison step. -/
def loss (δ : ℝ) : ℝ := Real.exp (-z δ / 3)
/-- Upper bound on the number of ladder steps. -/
def steps (δ : ℝ) : ℕ := ⌈6000 / (δ ^ 2)⌉₊
/-- Accumulated factor after `i` sevenfold losses. -/
def cost (i : ℕ) : ℝ := 7 ^ i
/-- Radius after adding three widths at each step. -/
def radius (s δ : ℝ) (i : ℕ) : ℝ := s + i * (3 * width δ)
/-- Upper target for the cumulative increase of the starting radius. -/
def target (s δ : ℝ) : ℝ := s + 100000 * δ ^ 2

/-- The ladder parameter is positive and at most one thousandth. -/
structure Small (δ : ℝ) : Prop where
  pos : 0 < δ
  upper : δ ≤ 1 / 1000

theorem cost_succ (i : ℕ) : cost (i + 1) = 7 * cost i := pow_succ' _ _
theorem cost_one (i : ℕ) : 1 ≤ cost i := one_le_pow₀ (by norm_num)
theorem width_nonneg (δ : ℝ) : 0 ≤ width δ := by unfold width; positivity
theorem goal_pos (δ : ℝ) : 0 < goal δ := Real.exp_pos _
theorem loss_pos (δ : ℝ) : 0 < loss δ := Real.exp_pos _
theorem radius_succ (s δ : ℝ) (i : ℕ) : radius s δ (i + 1) = radius s δ i + 3 * width δ := by
  unfold radius
  push_cast
  ring
theorem radius_lower (s δ : ℝ) (i : ℕ) : s ≤ radius s δ i :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (by norm_num) (width_nonneg δ)))

namespace Small

variable {δ : ℝ} (h : Small δ)
include h

theorem le_one : δ ≤ 1 := by linarith [h.upper]
theorem inv_large : 1000 ≤ 1 / δ := (le_div_iff₀ h.pos).mpr (by linarith [h.upper])
theorem inv_one : 1 ≤ 1 / δ := by linarith [h.inv_large]
theorem sq_le : δ ^ 2 ≤ δ := by nlinarith [h.pos, h.le_one]
theorem square_small : δ ^ 2 ≤ 1 / 1000000 := by nlinarith [h.pos, h.upper]
theorem width_sq : width δ ≤ δ ^ 2 :=
  pow_le_pow_of_le_one h.pos.le h.le_one (by norm_num : 2 ≤ 4)
theorem width_one : width δ ≤ 1 := h.width_sq.trans (h.sq_le.trans h.le_one)

omit h in
theorem z_nonneg (δ : ℝ) : 0 ≤ z δ := by unfold z; positivity

omit h in
theorem sqrt_z (δ : ℝ) : Real.sqrt (z δ) = (1 / δ) ^ 50 := by
  have he : z δ = ((1 / δ) ^ 50) ^ 2 := by unfold z; ring
  rw [he, Real.sqrt_sq (by positivity)]

theorem sqrt_large : 1000 ≤ Real.sqrt (z δ) := by
  rw [sqrt_z δ]
  exact h.inv_large.trans (le_self_pow₀ h.inv_one (by decide))

omit h in
theorem goal_le_loss (δ : ℝ) : goal δ ≤ loss δ :=
  Real.exp_le_exp.mpr (by linarith [z_nonneg δ])

theorem inv_sq_large {m : ℕ} (hm : 2 ≤ m) : 1000000 ≤ (1 / δ) ^ m := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) h.inv_large 2
  exact (show (1000000 : ℝ) ≤ 1000 ^ 2 by norm_num).trans
    (h₁.trans (pow_le_pow_right₀ h.inv_one hm))

theorem loss_width : loss δ ≤ width δ / 100000 := by
  have hp := h.pos
  have h₁ : 100000 / δ ^ 4 ≤ z δ / 3 := by
    calc
      _ = 100000 * (1 / δ) ^ 4 := by field_simp
      _ ≤ (1 / δ) ^ 96 * (1 / δ) ^ 4 / 3 := by
        have hb : 300000 ≤ (1 / δ) ^ 96 := by linarith [h.inv_sq_large (by decide : 2 ≤ 96)]
        linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (1 / δ) ^ 4)]
      _ = _ := by unfold z; rw [← pow_add]
  have h₂ := h₁.trans (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp (z δ / 3)))
  rw [loss, neg_div, Real.exp_neg, width, inv_eq_one_div, div_le_div_iff₀
    (Real.exp_pos _) (by norm_num)]
  rw [one_mul, mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < δ ^ 4)).mp h₂

theorem goal_le_width : goal δ ≤ width δ :=
  (goal_le_loss δ).trans (h.loss_width.trans (by linarith [width_nonneg δ]))

theorem loss_small : loss δ ≤ δ / 6 := by
  linarith [h.loss_width, h.width_sq, h.sq_le, h.pos]

theorem goal_drop : 2 * goal δ ≤ δ ^ 2 / 9000 := by
  linarith [goal_le_loss δ, h.loss_width, h.width_sq, sq_nonneg δ]

theorem budget : 18 * Real.exp (Real.sqrt (z δ)) * goal δ ≤ loss δ := by
  have h₁ : 18 ≤ Real.exp 18 := by linarith [Real.add_one_le_exp 18]
  have h₂ : 18 + Real.sqrt (z δ) + -z δ / 2 ≤ -z δ / 3 := by
    nlinarith [h.sqrt_large, Real.sq_sqrt (z_nonneg δ)]
  calc
    _ ≤ Real.exp 18 * Real.exp (Real.sqrt (z δ)) * goal δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
        (goal_pos δ).le
    _ = Real.exp (18 + Real.sqrt (z δ) + -z δ / 2) := by
      rw [goal, Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr h₂

theorem budget_cost {K : ℝ} (hk : K ≤ Real.exp (Real.sqrt (z δ))) :
    18 * K * goal δ ≤ loss δ :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num))
    (goal_pos δ).le).trans h.budget

theorem steps_le : (steps δ : ℝ) ≤ 6001 / δ ^ 2 := by
  have hp := h.pos
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6000 / δ ^ 2)).le.trans ?_
  field_simp
  linarith [h.sq_le, h.le_one]

theorem steps_large : 6000 ≤ (steps δ : ℝ) * δ ^ 2 :=
  (div_le_iff₀ (pow_pos h.pos 2)).mp (Nat.le_ceil _)

theorem total_loss {i : ℕ} (hi : i ≤ steps δ) : (i : ℝ) * loss δ ≤ δ / 4 := by
  have hp := h.pos
  calc
    _ ≤ (6001 / δ ^ 2) * (width δ / 100000) :=
      mul_le_mul ((Nat.cast_le.mpr hi).trans h.steps_le) h.loss_width
        (loss_pos _).le (by positivity)
    _ = 6001 / 100000 * δ ^ 2 := by unfold width; field_simp
    _ ≤ _ := by linarith [h.sq_le]

theorem radius_le {i : ℕ} (hi : i ≤ steps δ) (s : ℝ) : radius s δ i ≤ target s δ := by
  have hp := h.pos
  unfold radius target
  refine add_le_add_right ?_ s
  calc
    _ ≤ (6001 / δ ^ 2) * (3 * width δ) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi).trans h.steps_le)
        (mul_nonneg (by norm_num) (width_nonneg δ))
    _ = 18003 * δ ^ 2 := by unfold width; field_simp; ring
    _ ≤ _ := by linarith [sq_nonneg δ]

theorem target_le {s : ℝ} (hs : s ≤ 2) : target s δ ≤ 5 / 2 := by
  unfold target
  linarith [h.square_small]

theorem cost_le {i : ℕ} (hi : i ≤ steps δ) : cost i ≤ Real.exp (Real.sqrt (z δ)) := by
  have hp := h.pos
  have h₁ : 42007 ≤ (1 / δ) ^ 48 := by linarith [h.inv_sq_large (by decide : 2 ≤ 48)]
  have hb : (i : ℝ) * 7 ≤ Real.sqrt (z δ) := by
    rw [sqrt_z δ]
    calc
      _ ≤ (6001 / δ ^ 2) * 7 := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hi).trans h.steps_le) (by norm_num)
      _ = 42007 * (1 / δ) ^ 2 := by field_simp; ring
      _ ≤ (1 / δ) ^ 48 * (1 / δ) ^ 2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by rw [← pow_add]
  calc
    _ ≤ Real.exp 7 ^ i := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 7]) i
    _ = Real.exp (i * 7) := (Real.exp_natCast_mul 7 i).symm
    _ ≤ _ := Real.exp_le_exp.mpr hb

end Small
end Chowla.Ladder
