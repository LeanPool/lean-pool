/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Start
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scales for the initial word count -/

@[expose] public section
open Filter Real Finset Chowla.Divisors
noncomputable section
namespace Chowla.Sample

/-- Growth factor exponential in the square of the double logarithm. -/
def growth (t : ℝ) (Q : ℕ) : ℝ := exp (t * log (log Q) ^ 2)

/-- Logarithmic allowance for the sampling estimates. -/
def allowance (Q : ℕ) : ℝ := (log Q) ^ (1 / 5 : ℝ) * log (log Q)

theorem growth_pos (t : ℝ) (Q : ℕ) : 0 < growth t Q := exp_pos _

theorem growth_neg (t : ℝ) (Q : ℕ) : growth (-t) Q = (growth t Q)⁻¹ := by
  rw [growth, growth, neg_mul, exp_neg]

theorem growth_add (t s : ℝ) (Q : ℕ) : growth (t + s) Q = growth t Q * growth s Q := by
  rw [growth, growth, growth, add_mul, exp_add]

theorem growth_mul (t : ℝ) (Q k : ℕ) : growth ((k : ℝ) * t) Q = (growth t Q) ^ k := by
  rw [growth, growth, mul_assoc, exp_natCast_mul]

theorem log_atTop : Tendsto (fun Q : ℕ => log Q) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem iterLog_atTop : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

theorem growth_eventually {t : ℝ} (ht : 0 < t) (C : ℝ) :
    ∀ᶠ Q : ℕ in atTop, C ≤ growth t Q := by
  exact ((tendsto_exp_atTop.comp (((tendsto_pow_atTop
    (by decide : 2 ≠ 0)).comp iterLog_atTop).const_mul_atTop
    ht))).eventually_ge_atTop C

theorem mask_eventually {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, growth (-t) Q < 1 := by
  filter_upwards [iterLog_atTop.eventually_gt_atTop 0] with Q hQ
  rw [growth, exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by positivity)

theorem log_le_growth {t C : ℝ} (ht : 0 < t) (hc : 0 < C) :
    ∀ᶠ Q : ℕ in atTop, C * log Q ≤ growth t Q := by
  filter_upwards [iterLog_atTop.eventually_ge_atTop 1, log_atTop.eventually_gt_atTop 0,
    iterLog_atTop.eventually_ge_atTop (log C),
    (iterLog_atTop.const_mul_atTop ht).eventually_ge_atTop 2] with Q hu hL hC hm
  rw [growth, ← log_le_iff_le_exp (mul_pos hc hL), log_mul hc.ne' hL.ne']
  nlinarith only [hC, mul_le_mul_of_nonneg_right hm (zero_le_one.trans hu)]

private theorem allowance_small :
    ∀ᶠ Q : ℕ in atTop, allowance Q ≤ log Q / 4 := by
  have small := isLittleO_log_rpow_atTop (show (0 : ℝ) < 4 / 5 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (show (0 : ℝ) < 1 / 4 by norm_num))] with Q hL h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at h
  unfold allowance
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.rpow_pos_of_pos hL
    _).le).trans_eq
  rw [mul_left_comm, ← Real.rpow_add hL]
  norm_num
  ring

theorem growth_le_allowance {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, log (growth t Q) ≤ allowance Q := by
  have small := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0, iterLog_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (inv_pos.mpr ht))] with Q hL hu hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at hs
  rw [growth, log_exp, allowance, sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu.le
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) ht.le).trans_eq
  rw [mul_inv_cancel_left₀ ht.ne']

/-- The public label is negligible after multiplication by the cap. -/
theorem public_eventually {t C : ℝ} (ht : 0 < t) (hc : 0 < C) :
    ∀ᶠ Q : ℕ in atTop, ∀ B : ℝ, 0 < B → log B ≤ 2 * allowance Q →
      C * log Q * B * growth t Q ≤ Q := by
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually_ge_atTop (8 * log C), allowance_small,
    growth_le_allowance ht, eventually_gt_atTop (0 : ℕ),
    log_atTop.eventually (Real.isLittleO_log_id_atTop.bound
      (show (0 : ℝ) < 1 / 8 by norm_num))] with Q hL hC ha hg hQ₀ hl
  intro B hB hb
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast hQ₀
  have hpos := growth_pos t Q
  apply (Real.log_le_log_iff (by positivity) hQ).mp
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (by positivity) hB.ne',
    Real.log_mul hc.ne' hL.ne']
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hL] at hl
  linarith only [hC, ha, hg, hb, hl, le_abs_self (log (log Q))]

private theorem mass_le_two {A : Finset ℕ} {D J Q H} (h : Setup A D J Q H) :
    mass A ≤ 2 := by
  have sub : A ⊆ range (2 * Q) := fun d hd => mem_range.mpr (h.hA d hd).2
  have hc : (A.card : ℝ) ≤ 2 * Q := by exact_mod_cast (card_le_card sub).trans_eq (card_range _)
  have hp : (0 : ℝ) < Q := by exact_mod_cast h.hQ
  apply (sum_le_card_nsmul A (fun d : ℕ => (d : ℝ)⁻¹) ((Q : ℝ)⁻¹) (fun d hd =>
    by
      simpa only [one_div] using one_div_le_one_div_of_le hp (Nat.cast_le.mpr (h.hA d hd).1))).trans
  rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hp]
  exact hc

theorem cap_eventually {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, ∀ A D J H, Setup A D J Q H →
      log (1 / mass A) ≤ allowance Q →
      1 ≤ growth t Q / mass A ∧ log (growth t Q / mass A) ≤ 2 * allowance Q := by
  filter_upwards [growth_le_allowance ht, growth_eventually ht 2] with Q hL hG
  intro A D J H h hm
  refine ⟨(one_le_div h.hm).mpr ((mass_le_two h).trans hG), ?_⟩
  rw [log_div one_ne_zero h.hm.ne', log_one] at hm
  rw [log_div (growth_pos ..).ne' h.hm.ne']
  linarith only [hm, hL]

end Chowla.Sample
