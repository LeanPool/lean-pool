/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Growth

/-! # Positions of the sliding intervals at the terminal level -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder

/-- These conditions hold at every sufficiently large base point
once the level count has been fixed. -/
structure Space (X : ℝ) (J : ℕ) : Prop extends Base X (height X) where
  large : 2 ≤ R X
  log : ((J : ℝ) + 10) * R X ≤ Real.log X

/-- The dyadic start variable x has comparable double logarithm. -/
structure Nearby (X x : ℝ) : Prop where
  far : X / 8 ≤ x
  gt : 1 < x
  lo : R X / 2 ≤ R x
  hi : R x ≤ 2 * R X

variable {X x Z : ℝ} {J H P Q : ℕ}

theorem space_eventually (J : ℕ) : ∀ᶠ X : ℝ in atTop, Space X J := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [base_eventually, R_tendsto.eventually_ge_atTop 2,
    h.eventually_ge_atTop ((J : ℝ) + 10)] with X h₁ h₂ h₃
  change (J : ℝ) + 10 ≤ Real.exp (R X) / R X ^ 1 at h₃
  rw [pow_one, le_div_iff₀ h₁.pos, show Real.exp (R X) = Real.log X from
    Real.exp_log (Real.log_pos h₁.gt)] at h₃
  exact ⟨h₁, h₂, h₃⟩

theorem log_power_bound (hJ : 0 ≤ R X) (hP : Real.log P ≤ R X / 3) :
    Real.log ((P : ℝ) ^ (J - 1)) ≤ J * R X := by
  rw [Real.log_pow]
  exact (mul_le_mul_of_nonneg_left (show Real.log P ≤ R X by linarith)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le J 1)) hJ)

theorem log_twice (X x : ℝ) (hx : 1 < x) (hX : 1 < X)
    (h : Real.log x ≤ 2 * Real.log X) : R x ≤ R X + 1 := by
  have h₁ := Real.log_le_log (Real.log_pos hx) h
  rw [Real.log_mul (by norm_num) (Real.log_pos hX).ne'] at h₁
  unfold R
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]

namespace Space
variable (e : Space X J)
include e

theorem huge : 16 ≤ Real.log X := by
  linarith [e.log, e.large, mul_nonneg (Nat.cast_nonneg (α := ℝ) J) e.pos.le]

theorem height_pos : 0 < height X := Nat.ceil_pos.mpr (by have := e.pos; positivity)

theorem log_height : Real.log (height X) ≤ R X :=
  Real.log_le_log (by have := e.height_pos; positivity) e.log_size

theorem nearby (hp : 0 < P) (hp' : Real.log P ≤ R X / 3)
    (hz : 2 * X ≤ Z) (hz' : Z ≤ 2 * X * height X)
    (hx : Z * (P : ℝ) ^ (J - 1) / 16 ≤ x) (hx' : x ≤ 4 * (Z * (P : ℝ) ^ (J - 1))) :
    Nearby X x := by
  have hX := e.gt
  have hX' : 0 < X := by linarith
  have ht := e.height_pos
  have hf : X / 8 ≤ x := by
    have h₁ : (1 : ℝ) ≤ P := by exact_mod_cast hp
    have h₂ := le_mul_of_one_le_right (by linarith : 0 ≤ Z)
      (one_le_pow₀ h₁ (n := J - 1))
    linarith
  have hg : 1 < x := by linarith [e.huge, Real.log_le_self hX'.le]
  have hl : Real.log X ≤ 2 * Real.log x := by
    have h₁ := Real.log_le_log hX' (show X ≤ 8 * x by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h₁
    linarith [e.huge, Real.log_le_self (by norm_num : (0 : ℝ)≤8)]
  have hu : Real.log x ≤ 2 * Real.log X := by
    have h₁ : x ≤ (8 * X * (height X : ℝ)) * (P : ℝ) ^ (J - 1) := by
      have h₂ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (P : ℝ) ^ (J - 1))
      linarith
    have h₂ := Real.log_le_log (by linarith : 0 < x) h₁
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h₂
    linarith [log_power_bound (J := J) e.pos.le hp', Real.log_le_self
      (by norm_num : (0 : ℝ)≤8), e.log, e.large, e.log_height]
  exact ⟨hf, hg, by linarith [e.large, log_twice x X hX hg hl],
    by linarith [e.large, log_twice X x hg hX hu]⟩

theorem log_length (hp : 0 < P) (hp' : Real.log P ≤ R X / 3)
    (hh : 0 < H) (hh' : H ≤ height X) :
    Real.log ((3 * (H * P ^ (J - 1)) : ℕ) : ℝ) ≤ ((J : ℝ) + 4) * R X := by
  have h₁ : Real.log H ≤ Real.log (height X) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hh')
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_self (by norm_num : (0 : ℝ)≤3), e.large, e.log_height,
    log_power_bound (J := J) e.pos.le hp']

end Space

theorem long_enough {a B : ℝ} (hh : 0 < H) (hp : 0 < P) (hq : 0 < Q)
    (hr : 0 ≤ R X) (hl : a * R X ≤ Real.log P) (hu : Real.log Q ≤ B * R X)
    (hj : 20 * B ≤ ((J - 1 : ℕ) : ℝ) * a) :
    Q ^ 20 ≤ 3 * (H * P ^ (J - 1)) := by
  have hlog : Real.log ((Q : ℝ) ^ 20) ≤ Real.log ((P : ℝ) ^ (J - 1)) := by
    rw [Real.log_pow, Real.log_pow]
    norm_num
    linarith [mul_le_mul_of_nonneg_right hj hr,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (J - 1))]
  have hpq : Q ^ 20 ≤ P ^ (J - 1) := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact hpq.trans ((Nat.le_mul_of_pos_left _ hh).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem levels_eventually {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ J : ℕ in atTop, 2 ≤ J ∧ 20 * B ≤ ((J - 1 : ℕ) : ℝ) * a := by
  filter_upwards [eventually_ge_atTop (max 2 (⌈20 * B / a⌉₊+1))] with J hJ
  refine ⟨by omega, ?_⟩
  rw [← div_le_iff₀ ha]
  exact Nat.ceil_le.mp (by omega)

theorem mass_budget {D : ℝ} (h : Nearby X x) (hr : 1 ≤ R X) (hd : 32 * D ≤ R X) :
    D * (R X) ^ 2 ≤ (R x) ^ 5 := by
  have hr' : 0 < R X := by linarith
  have h₁ := hd.trans (le_self_pow₀ hr (by decide : 3 ≠ 0))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.lo 5)
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (R X))]

end Chowla.Ladder
