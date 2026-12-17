/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Chain
public import LeanPool.OrdinaryChowla.Ladder.Short
public import LeanPool.OrdinaryChowla.Gram.Four

/-! # The polynomial scale for simultaneous removal -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- Reference power of the interval length. -/
def scale (H : ℕ) := (H : ℝ) ^ (1 / 10 : ℝ)
/-- Lower power delimiting the index range. -/
def left (H : ℕ) := (H : ℝ) ^ (29 / 400 : ℝ)
/-- Upper power delimiting the index range. -/
def right (H : ℕ) := (H : ℝ) ^ (19 / 240 : ℝ)
/-- Integral indices between the two cutoff powers. -/
def indices (H : ℕ) := Finset.Ioc ⌊left H⌋₊ ⌊right H⌋₊

variable {a b c d : ℝ} {H k ℓ : ℕ}

theorem smaller_power (d : ℝ) (h : a < b) :
    ∀ᶠ H : ℕ in atTop, d * (H : ℝ) ^ a ≤ (H : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop d] with H hh hH
  change d ≤ (H : ℝ) ^ (b - a) at hH
  simpa only [← Real.rpow_add (show (0 : ℝ) < H by positivity), sub_add_cancel] using
    mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ (H : ℝ) ^ a)

theorem log_smaller (d : ℝ) (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ H : ℕ in atTop, d * Real.log H ≤ (H : ℝ) ^ a := by
  have ho := (isLittleO_log_rpow_atTop ha).def (inv_pos.mpr hd)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho] with H hH h
  have h₀ : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  rw [Real.norm_of_nonneg (Real.log_nonneg h₀), Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul, le_div_iff₀ hd] at h
  linarith

theorem mem_indices (hk : k ∈ indices H) : Index H k := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hk
  exact ⟨((Nat.floor_lt (by unfold left; positivity : 0 ≤ left H)).mp hl).le,
    (Nat.le_floor_iff (by unfold right; positivity : 0 ≤ right H)).mp hu⟩

theorem widths {H : ℕ} (h : 0 < H) : left H ≤ right H ∧ right H ≤ scale H ∧ scale H ≤ H := by
  have hh : 1 ≤ (H : ℝ) := by exact_mod_cast h
  unfold left right scale
  exact ⟨Real.rpow_le_rpow_of_exponent_le hh (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hh (by norm_num),
    by simpa using Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1 / 10 : ℝ) ≤ 1)⟩

/-- Bare scale inequalities used in the proof of the four selections. -/
structure Room (H : ℕ) : Prop where
  pos : 0 < H
  log : 300 ≤ Real.log H
  loglog : 1 ≤ R H
  third : 1 ≤ triple H
  gap : 16 * (3 + Real.log H + 3 * (H : ℝ) ^ (1 / 15 : ℝ)) ≤ left H
  exponent : 64 * right H * Real.log H ≤ scale H
  budget : 1000000000000 * (R H) ^ 3 ≤ Real.log H
  fit : 3 * (scale H) ^ 9 ≤ (H : ℝ)

theorem room_eventually : ∀ᶠ H : ℕ in atTop, Room H := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hR : Tendsto (fun H : ℕ => R H) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hfit := smaller_power 3 (by norm_num : (1 / 10 : ℝ) * (9 : ℕ) < 1)
  have hex := log_smaller 64 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10 - 19 / 240)
  have hgap := smaller_power 100 (by norm_num : (1 / 15 : ℝ) < 29 / 400)
  have hb := (Real.tendsto_exp_div_pow_atTop 3).comp hR
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_ge_atTop 300,
    hR.eventually_ge_atTop 1, triple_tendsto.eventually_ge_atTop 1,
    log_smaller 100 (by norm_num) (by norm_num : (0 : ℝ) < 29 / 400), hgap, hex,
    hb.eventually_ge_atTop 1000000000000, hfit] with H h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change 300 ≤ Real.log (H : ℝ) at h₁
  change 1 ≤ R H at h₂
  refine ⟨h₀, h₁, h₂, h₃, ?_, ?_, ?_, ?_⟩
  · unfold left
    linarith
  · have he := mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ (H : ℝ) ^ (19 / 240 : ℝ))
    rw [← Real.rpow_add (by positivity), sub_add_cancel] at he
    unfold right scale
    linarith
  · change 1000000000000 ≤ Real.exp (R H) / (R H) ^ 3 at h₇
    rw [le_div_iff₀ (by positivity)] at h₇
    have ht : Real.exp (R H) = Real.log H := Real.exp_log (by linarith)
    linarith
  · simpa only [Real.rpow_mul_natCast (Nat.cast_nonneg H), Real.rpow_one, scale] using h₈

theorem Room.log_le (r : Room H) : Real.log H ≤ scale H := by
  have hh := r.pos
  have hr : 1 ≤ right H :=
    Real.one_le_rpow (by exact_mod_cast hh) (by norm_num)
  nlinarith only [r.exponent, hr, r.log]

theorem Room.loglog_le (r : Room H) : R H ≤ Real.log H :=
  Real.log_le_self (by linarith [r.log])

theorem Room.loglog_cube (r : Room H) : (R H) ^ 2 ≤ (R H) ^ 3 :=
  pow_le_pow_right₀ r.loglog (by decide)

theorem Room.scale_one (r : Room H) : 1 ≤ scale H :=
  (show 1 ≤ Real.log H by linarith [r.log]).trans r.log_le

theorem Room.threshold_control (r : Room H) (hc : c ≤ 1) :
    1 / R H ≤ width (threshold c H) ∧ 1 / R H ≤ goal (threshold c H) := by
  have ht : 0 < triple H := by linarith [r.third]
  have hr : 0 < R H := by linarith [r.loglog]
  have he : Real.exp (triple H) = R H := Real.exp_log hr
  have ht' : triple H ≤ R H := Real.log_le_self hr.le
  constructor
  · rw [width, threshold, Real.rpow_neg ht.le, inv_pow, ← Real.rpow_mul_natCast ht.le,
      one_div]
    have hsmall : (triple H) ^ (c / 100 * (4 : ℕ)) ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le r.third
        (show c / 100 * (4 : ℕ) ≤ 1 by push_cast; linarith)
    exact inv_anti₀ (by positivity) (hsmall.trans ht')
  · rw [goal, threshold_z c ht, ← he, one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hh : (triple H) ^ c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le r.third hc
    linarith

theorem Room.index_room (r : Room H) (hi : Index H k) (g : Gap H ℓ) :
    16 * (3 + Real.log H + (ℓ : ℝ)) ≤ (k : ℝ) := by
  linarith [r.gap, g.bounds.2, show left H ≤ (k : ℝ) from hi.1]

theorem Room.growth (r : Room H) (hi : Index H k) (g : Gap H ℓ)
    {j : ℕ} (hj : k - ℓ ≤ j) :
    (2 ^ ℓ * H : ℕ) ≤ 2 ^ j ∧ 100 * Real.log H ≤ Real.log ((2 : ℝ) ^ j) ^ 2 := by
  have hi' := r.index_room hi g
  have h₁ : (k : ℝ) ≤ j + (ℓ : ℝ) := by exact_mod_cast (by omega : k ≤ j + ℓ)
  have hlog : 1 / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have target : 8 * (3 + Real.log H) + 7 * (ℓ : ℝ) ≤ Real.log ((2 : ℝ) ^ j) := by
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)]
  constructor
  · have hh := r.pos
    have h₂ := (Real.log_le_log_iff (by positivity : 0 < (2 : ℝ) ^ ℓ * H)
      (by positivity : 0 < (2 : ℝ) ^ j)).mp (by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have hb : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hb, r.log,
          Nat.cast_nonneg (α := ℝ) ℓ])
    exact_mod_cast h₂
  · have ht : 8 * Real.log H ≤ Real.log ((2 : ℝ) ^ j) := by
      linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    nlinarith [r.log]

end Chowla.Ladder
