/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Summation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The final two scale costs -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
/-- A common second-moment bound for the suffix and prime band. -/
def radius (Q : ℕ) : ℝ := exp (200 * (n Q : ℝ) ^ 8)

theorem radius_pos (Q : ℕ) : 0 < radius Q := exp_pos _
theorem radius_one (Q : ℕ) : 1 ≤ radius Q := Real.one_le_exp (by positivity)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

/-- The logarithmic width of any prefix record is at most exp(2u). -/
theorem peak {H : ℝ} (hH : 0 < H) (hx : H ≤ X Q (h Q * k Q)) :
    log H ≤ exp (2 * u Q) := by
  apply (log_le_log hH hx).trans
  rw [log_X]
  exact exp_le_exp.mpr (a.early_E le_rfl)

/-- A finite product of at most m suffix caps is well within the radius. -/
theorem suffix {ι : Type*} [Fintype ι] (t : ι → ℕ) (ht : Fintype.card ι ≤ m Q) :
    ∏ i, R Q (t i) ≤ radius Q := by
  have h₁ : (Fintype.card ι : ℝ) * k Q ≤ n Q := by
    rw [n, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n Q : ℝ) ^ 7 by positivity)
  have h₃ : ∀ i, log (R Q (t i)) ≤ k Q * (100 * (n Q : ℝ) ^ 7) := fun i => by
    rw [R, log_pow]
    exact mul_le_mul_of_nonneg_left (a.log_cmp _) (by positivity)
  rw [← log_le_log_iff (prod_pos (fun _ _ => R_pos ..)) (radius_pos _),
    log_prod (fun _ _ => (R_pos ..).ne'), radius, log_exp]
  apply (sum_le_card_nsmul _ _ _ (fun i _ => h₃ i)).trans
  rw [card_univ, nsmul_eq_mul]
  linarith only [h₂, show 0 ≤ (n Q : ℝ) ^ 8 by positivity]

theorem radius_log {P : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q)) :
    1 + 16 * log P ≤ radius Q := by
  have h₀ := log_le_log hp hx
  rw [log_X] at h₀
  have h₁ : exp (E Q (n Q)) ≤ exp (50 * (n Q : ℝ) ^ 7) := exp_le_exp.mpr (a.late_E le_rfl)
  have h₂ : 1 ≤ exp (50 * (n Q : ℝ) ^ 7) := Real.one_le_exp (by positivity)
  have h₃ : 17 ≤ exp (150 * (n Q : ℝ) ^ 8) := by
    linarith only [add_one_le_exp (150 * (n Q : ℝ) ^ 8), one_le_pow₀ a.n1 (n := 8)]
  apply le_trans (b := exp (150 * (n Q : ℝ) ^ 8) * exp (50 * (n Q : ℝ) ^ 7))
  · linarith only [h₀, h₁, h₂, mul_le_mul_of_nonneg_right h₃ (exp_pos (50 * (n Q : ℝ) ^ 7)).le]
  rw [← exp_add, radius, exp_le_exp]
  linarith only [pow_le_pow_right₀ a.n1 (show 7 ≤ 8 by decide)]

theorem prefix_saving : 480 * rho Q (h Q) * radius Q ≤ exp (-(u Q)) := by
  have h₁ : 1000 ≤ u Q ^ 4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
  have h₂ : 1000 * u Q ^ 16 ≤ u Q ^ 20 := by
    rw [show (20 : ℕ) = 4 + 16 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hh := rho_pos Q (h Q)
  rw [← log_le_log_iff (mul_pos (mul_pos (by norm_num) hh) (radius_pos _)) (exp_pos _),
    log_mul (by positivity) (radius_pos _).ne', log_mul (by norm_num) hh.ne',
    rho, radius, log_exp, log_exp, log_exp]
  linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 480 by norm_num),
    a.hu, a.g_h, a.n8, h₂, le_self_pow₀ a.u1 (show (16 : ℕ) ≠ 0 by decide)]

theorem end_saving : 8 * X Q (h Q * k Q) ^ 7 * radius Q * rho Q (m Q) ≤ exp (-(u Q)) := by
  have h₁ : 20 * exp (2 * u Q) ≤ exp (20 * u Q) := by
    have hw : 20 ≤ exp (18 * u Q) := by
      linarith only [a.hu, add_one_le_exp (18 * u Q)]
    apply (mul_le_mul_of_nonneg_right hw (exp_pos (2 * u Q)).le).trans
    rw [← exp_add, show 18 * u Q + 2 * u Q = 20 * u Q by ring]
  have h₂ : exp (u Q / 4) ≤ exp (2 * u Q) := exp_le_exp.mpr (by linarith only [a.hu])
  have h₃ := a.tiny_pow (show 16 ≤ 20 by decide)
  have hx := X_pos Q (h Q * k Q)
  have hr := radius_pos Q
  have hp := rho_pos Q (m Q)
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) hp.ne',
    log_mul (by positivity) hr.ne', log_mul (by norm_num) (by positivity),
    log_pow, Nat.cast_ofNat, rho, radius, log_exp, log_exp, log_exp]
  linarith only [h₁, h₂, h₃, a.g_m, a.n8, a.hu, a.peak hx le_rfl,
    add_one_le_exp (2 * u Q), log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)]

/-- Pointwise form of the first small quantity, without selecting a
particular suffix. -/
theorem prefix_loss {P C : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q))
    (hc : C ≤ radius Q) : rho Q (h Q) * (C + log (16 * P)) ≤ exp (-(u Q)) := by
  have hr := radius_one Q
  have hl := a.radius_log hp hx
  have hcost : C + log (16 * P) ≤ 480 * radius Q := by
    rw [log_mul (by norm_num) hp.ne']
    linarith only [hc, hl, hr, log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)]
  apply le_trans _ a.prefix_saving
  linarith only [mul_le_mul_of_nonneg_left hcost (rho_pos Q (h Q)).le]

theorem record_loss {K : ℝ} (hk : 0 ≤ K) (hx : K ≤ X Q (h Q * k Q)) :
    2 * K ^ 7 * rho Q (m Q) ≤ 1 := by
  have h₁ := pow_le_pow_left₀ hk hx 7
  have h₂ := mul_le_mul h₁ (radius_one Q) zero_le_one (pow_nonneg (X_pos ..).le _)
  have h₃ : exp (-(u Q)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr a.uq.le)
  linarith only [a.end_saving, h₃,
    mul_le_mul_of_nonneg_right h₂ (rho_pos Q (m Q)).le,
    mul_nonneg (pow_nonneg hk 7) (rho_pos Q (m Q)).le]

theorem end_loss {P K : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q))
    (hk : 1 ≤ K) (hy : K ≤ X Q (h Q * k Q)) :
    K ^ 6 * log (16 * P) * rho Q (m Q) ≤ exp (-(u Q)) := by
  have h : log (16 * P) ≤ 8 * radius Q := by
    rw [log_mul (by norm_num) hp.ne', show (16 : ℝ)=2 ^ 4 by norm_num, log_pow, Nat.cast_ofNat]
    linarith only [a.radius_log hp hx, radius_one Q,
      log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  have h₁ := mul_le_mul_of_nonneg_left h (pow_nonneg hk₀ 6)
  have h₂ := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hk (show 6 ≤ 7 by decide)).trans
    (pow_le_pow_left₀ hk₀ hy 7)) (radius_pos Q).le
  apply le_trans _ a.end_saving
  apply mul_le_mul_of_nonneg_right _ (rho_pos ..).le
  linarith only [h₁, h₂]

end Large

open scoped Topology

theorem saving_tendsto : Tendsto (fun Q => exp (-(u Q))) atTop (𝓝 0) := by
  simp only [exp_neg]
  exact (tendsto_exp_atTop.comp u_atTop).inv_tendsto_atTop

theorem prefix_eventually {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ Q in atTop,
    480 * rho Q (h Q) * radius Q ≤ δ ^ 3 := by
  filter_upwards [large, saving_tendsto.eventually_le_const (pow_pos hδ 3)] with Q a ht
  exact a.prefix_saving.trans ht

end Chowla.Sample.Schedule
