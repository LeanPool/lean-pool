/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Terminal
public import LeanPool.OrdinaryChowla.Rows.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Numerical input to the common lower and upper row fits -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

/-- Fitting threshold set by the radius and the error parameter. -/
def level (Q : ℕ) (δ : ℝ) : ℝ := radius Q / δ
/-- Scale of the linear gain in the fitting estimate. -/
def slope (Q : ℕ) (B₀ δ : ℝ) : ℝ := δ ^ 2 / (160 * B Q B₀ (h Q) * radius Q)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem rate {B₀ δ : ℝ} (hb : 1 ≤ B₀) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Rows.Rate (B Q B₀ (h Q)) (radius Q) δ (level Q δ) (slope Q B₀ δ) := by
  have hr := radius_pos Q
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  unfold slope level
  refine ⟨hd, hd', (le_div_iff₀ hd).mpr ?_, ?_, by positivity, ?_⟩
  · rw [one_mul]
    exact hd'.trans (radius_one Q)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl

theorem room {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {H : ℕ}
    (hH : Q ^ (2 ^ (h Q)) ≤ H) :
    18 ≤ (H : ℝ) * rho Q (h Q) / B Q B₀ (h Q) := by
  have hh : 0 < h Q := by
    have hhr : 0 < (h Q : ℝ) := by linarith only [a.hw, hlo Q]
    exact Nat.cast_pos.mp hhr
  have hprev : h Q - 1 < m Q := (Nat.sub_lt hh Nat.one_pos).trans_le a.hm
  have hH' : Q ^ (2 ^ (h Q - 1)) ≤ H :=
    (Nat.pow_le_pow_right (by have := a.q2; omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))).trans hH
  have hc := a.public_cost hb hb' hprev hH'
  rw [Nat.sub_add_cancel hh] at hc
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  rw [le_div_iff₀ hp]
  linarith only [hc, mul_le_mul_of_nonneg_right a.n1 hp.le, hp]

theorem rate_cost {B₀ δ : ℝ} (hb : 1 ≤ B₀)
    (hs : 480 * rho Q (h Q) * radius Q ≤ δ ^ 3) (H : ℕ) :
    3 * ((H : ℝ) * rho Q (h Q) / B Q B₀ (h Q)) ≤ slope Q B₀ δ * H * δ := by
  have hr := radius_pos Q
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  unfold slope
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) H)]

theorem pair_cost {B₀ δ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    (hs : 480 * rho Q (h Q) * radius Q ≤ δ ^ 3) {H : ℕ}
    (hH : Q ^ (2 ^ (h Q)) ≤ H) {L : ℕ} (hl : 0 < L)
    (hc : log (2 * (L : ℝ)) ≤ (H : ℝ) * rho Q (h Q) / B Q B₀ (h Q)) :
    log ((L * L : ℕ) : ℝ) + 18 ≤ slope Q B₀ δ * H * δ := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hl' := (log_le_log hp (le_mul_of_one_le_left hp.le (by norm_num : (1 : ℝ) ≤ 2))).trans hc
  rw [Nat.cast_mul, log_mul hp.ne' hp.ne']
  linarith only [a.room hb hb' hH, hl', a.rate_cost hb hs H]

theorem upper_cost {B₀ : ℝ} (hb : 1 ≤ B₀) {P H K L : ℕ}
    (hH : H ≤ K) (hK : (K : ℝ) ≤ X Q (h Q * k Q)) (hl : 0 < L)
    (hc : log (2 * (L : ℝ)) ≤ ((P * H : ℕ) : ℝ) * rho Q (m Q) / B Q B₀ (m Q)) :
    (K : ℝ) ^ 6 * log L ≤ P := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hl' := (log_le_log hp (le_mul_of_one_le_left hp.le (by norm_num : (1 : ℝ) ≤ 2))).trans hc
  rw [Nat.cast_mul] at hl'
  have hr := rho_pos Q (m Q)
  have h₁ := hl'.trans (div_le_self (by positivity) (a.B_one hb _))
  have h₂ : log L ≤ P * (K : ℝ) * rho Q (m Q) := by
    apply h₁.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (by positivity)) hr.le
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (K : ℝ) ^ 6),
    mul_le_mul_of_nonneg_left (a.record_loss (Nat.cast_nonneg K) hK)
      (Nat.cast_nonneg (α := ℝ) P), Nat.cast_nonneg (α := ℝ) P]

theorem band_bound {P C : ℕ} (hp : 0 < P) (hx : (P : ℝ) ≤ X Q (n Q))
    (hcount : (P : ℝ) ≤ 8 * log P * C) :
    1 + (2 * P : ℝ) / C ≤ radius Q := by
  have hc : (0 : ℝ) < C := by
    apply Nat.cast_pos.mpr
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at hcount
    exact (Nat.cast_pos.mpr hp).not_ge hcount
  apply le_trans _ (a.radius_log (Nat.cast_pos.mpr hp) hx)
  apply add_le_add_right
  rw [div_le_iff₀ hc]
  linarith only [hcount]

end Large
end Chowla.Sample.Schedule
