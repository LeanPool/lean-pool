/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Thresholds -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter
variable {D Q : ℕ} {γ δ x : ℝ}

lemma Ready.upper_cap (H : Ready D γ δ x) :
    ((order x + upper x γ : ℕ) : ℝ) ^ (upper x γ) * exp (2 * x) * 16 ≤ top x γ := by
  have hm := H.mpos
  have he : ((order x + upper x γ : ℕ) : ℝ) ≤ 2 * (order x : ℝ) := by exact_mod_cast
    (show order x + upper x γ ≤ 2 * order x by have := H.right.2.2; omega)
  have hg := log_le_log (by positivity) he
  rw [log_mul (by norm_num) (by positivity)] at hg
  have h₁ : log ((order x + upper x γ : ℕ) : ℝ) ≤ 1 + x / 10 := by
    linarith only [hg, H.log_m.2, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : (upper x γ : ℝ) ≤ x := H.right.2.1.trans
    (mul_le_of_le_one_left H.xpos.le
      (by have := H.gsmall; unfold rate slope at *; linarith only [this]))
  unfold top
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_exp]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ upper x γ by positivity)
  have h₃ := mul_le_mul_of_nonneg_right H.right.2.1 H.xpos.le
  have h₄ := mul_le_mul_of_nonneg_right H.gx H.xpos.le
  unfold rate
  linarith only [h₂, h₃, h₄, hl, H.xbig, log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)]

lemma Ready.rare_cap (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    bot x γ * (16 * D * log Q) * (x / (order x : ℝ)) ^ (lower x γ) ≤ δ := by
  have hD := H.Dpos
  have hm := H.mpos
  have hxp := H.xpos
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hn : γ * x - x / 10 ≤ 0 := by
    have hg := mul_le_mul_of_nonneg_right H.gsmall.le hxp.le
    unfold rate slope at hg
    linarith only [hg, hxp]
  have hr₁ : log x - log (order x) ≤ γ * x - x / 10 := by linarith only [H.log_m.1, H.lg]
  have hr₂ := mul_le_mul_of_nonneg_left hr₁ (show (0 : ℝ) ≤ lower x γ by positivity)
  have hr₃ := mul_le_mul_of_nonpos_right H.left.1 hn
  have hr₄ := mul_le_mul_of_nonneg_right H.gx H.xpos.le
  have hr₅ := log_le_sub_one_of_pos (show 0 < (16 : ℝ) * D by positivity)
  unfold bot
  rw [← log_le_log_iff (by positivity) H.dpos, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_div (by positivity) (by positivity), log_exp, ← hx]
  unfold rate slope
  unfold slope at hr₃
  linarith only [hr₂, hr₃, hr₄, hr₅, H.dx, H.rare, H.xbig, sq_nonneg (γ * x)]

lemma Ready.freq_cap (H : Ready D γ δ x) {s : ℝ} (hs : s ≤ x) :
    s / (γ * x) ^ 2 ≤ δ := by
  have := H.xpos
  have := H.gpos
  rw [div_le_iff₀ (by positivity)]
  linarith only [hs, mul_le_mul_of_nonneg_right H.freq H.xpos.le]

lemma Ready.extra_cap (H : Ready D γ δ x) {s : ℝ} (hs : s ≤ 1 + exp x) :
    (1 + s) / exp (2 * x) ≤ δ := by
  have he := add_one_le_exp x
  have hx := H.xpos
  have hd := H.dpos
  rw [div_le_iff₀ (exp_pos _), two_mul, exp_add, ← mul_assoc]
  have h₁ : 3 ≤ δ * exp x := H.dec.trans
    (mul_le_mul_of_nonneg_left (by linarith only [he]) hd.le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos x).le
  linarith only [hs, he, hx, h₂]

lemma Ready.allowance (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    log (16 * D * log Q * (order x : ℝ) ^ (order x)) ≤ (log Q) ^ (1 / 5 : ℝ) * x := by
  have hm := H.mpos
  have hD := H.Dpos
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hd := log_le_sub_one_of_pos (show 0 < (16 : ℝ) * D by positivity)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, rpow_def_of_pos hlog, ← hx]
  have h₂ := mul_le_mul_of_nonneg_left H.log_m.2
    (show 0 ≤ (order x : ℝ) by positivity)
  have h₃ : (order x : ℝ) ≤ exp (x * (1 / 5)) :=
    (order_bound x).trans (exp_le_exp.mpr (by linarith only [H.xpos]))
  have h₄ := add_one_le_exp (x * (1 / 5))
  have h₅ : (3 : ℝ) ≤ exp (x * (1 / 5)) := by linarith only [H.xbig, h₄]
  linarith only [h₂, hd, H.dx, H.xpos, mul_le_mul_of_nonneg_right h₃ H.xpos.le,
    mul_le_mul_of_nonneg_right h₅ H.xpos.le]

end Chowla.Divisors
