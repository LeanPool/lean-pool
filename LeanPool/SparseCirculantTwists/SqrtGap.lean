/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtLoss
public import LeanPool.SparseCirculantTwists.SqrtMix
public import LeanPool.SparseCirculantTwists.SqrtSum
public import LeanPool.SparseCirculantTwists.SqrtEndpoint

/-! Combining the multiplier estimates, the counting argument and the failure probabilities. -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Finset
variable {n : ℕ} [NeZero n]

theorem mixing_proved (n : ℕ) [NeZero n] : Mixing n := by
  intro l
  exact mixer (n:=n) (l + 4) (by omega)

/-- Explicit positive constant used in the large-order square-root degree estimate. -/
def coeff : ℝ := (1 / 8192) / (16 * Real.pi * Real.exp 15001)

theorem coeff_pos : 0 < coeff := by unfold coeff; positivity

theorem coeff_small : coeff ≤ 1 / 4 := by
  unfold coeff
  rw [div_le_iff₀ (by positivity)]
  have he : 1 ≤ Real.exp 15001 := Real.one_le_exp (by norm_num)
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  linarith [mul_le_mul hp he (by norm_num) Real.pi_pos.le]

theorem weight_pos (s : Finset (ZMod n)) (k : ZMod n) (t : ℕ) (a : ZMod n)
    (ha : a ∈ support s (cutoff t) k) : 0 < modeWeight k a := by
  have h := (cutoff_pos t).trans_le (mem_filter.mp ha).2
  exact lt_of_lt_of_le (by positivity) (modeWeight_quad k a)

theorem combined_factor (s : Finset (ZMod n)) (hd : 0 < (s.card : ℝ)) {t : ℕ}
    (ht : 20 ≤ t) (hlo : (2 : ℝ) ^ t ≤ Real.log s.card)
    (hhi : Real.log s.card < 2 ^ (t + 1)) (k : ZMod n) :
    (∏ a ∈ support s (cutoff t) k,
      (16 * Real.pi * (coeff / Real.sqrt s.card) / modeWeight k a)) *
      (s.card : ℝ) ^ (best s t k) ≤ (1 / 8192 : ℝ) ^ (support s (cutoff t) k).card := by
  let J := support s (cutoff t) k
  let b := 16 * Real.pi * (coeff / Real.sqrt s.card)
  have hb : 0 < b := by unfold b; have := coeff_pos; positivity
  have hb' : Real.log b = Real.log (1 / 8192) - 15001 - Real.log s.card / 2 := by
    have he : b = (1 / 8192) / Real.exp 15001 / Real.sqrt s.card := by
      unfold b coeff
      field_simp [Real.pi_ne_zero]
    rw [he, Real.log_div (by positivity) (by positivity), Real.log_div (by norm_num)
      (by positivity), Real.log_exp, Real.log_sqrt hd.le]
  have hnn : ∀ a ∈ J, 0 < b / modeWeight k a :=
    fun a ha => div_pos hb (weight_pos s k t a ha)
  have hp := Finset.prod_pos hnn
  apply (Real.log_le_log_iff (mul_pos hp (pow_pos hd (best s t k))) (by positivity)).mp
  rw [Real.log_mul hp.ne' (by positivity), Real.log_prod (fun a ha => (hnn a ha).ne'),
    Real.log_pow, Real.log_pow]
  have he : (∑ a ∈ J, Real.log (b / modeWeight k a)) =
      (J.card : ℝ) * Real.log b + ∑ a ∈ J, -Real.log (modeWeight k a) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun a ha => by rw [Real.log_div hb.ne' (weight_pos s k t a ha).ne',
      sub_eq_add_neg]
  rw [he, hb']
  have hl := loss_total (mixing_proved n) s ht hlo hhi k
  dsimp only at hl
  unfold J
  linarith only [hl]

theorem mass_proved : MassEstimate coeff := by
  intro N hn T hc hns hlarge
  let s := reps T
  change (2 : ℝ) ^ 20 ≤ Real.log s.card at hlarge
  have hd : (1 : ℝ) < s.card := by
    by_contra! h
    have he : s.card = 0 ∨ s.card = 1 := by
      have h' : s.card ≤ 1 := by exact_mod_cast h
      omega
    rcases he with hz|hz <;> norm_num [hz] at hlarge
  have hd' : 0 < (s.card : ℝ) := by linarith
  obtain ⟨t, hlo, hhi⟩ := exists_nat_pow_near (show 1 ≤ Real.log s.card by linarith)
    (show (1 : ℝ) < 2 by norm_num)
  have ht : 20 ≤ t := by
    by_contra! he
    exact (not_lt_of_ge (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show t + 1 ≤ 20 by omega))) (lt_of_le_of_lt hlarge hhi)
  let ε := coeff / Real.sqrt s.card
  have hroot : 1 < Real.sqrt s.card := by
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by linarith)
  have he := div_pos coeff_pos (Real.sqrt_pos_of_pos hd')
  have hε : ε < coeff := div_lt_self coeff_pos hroot
  have he' : 16 * Real.pi * ε ≤ 2 := by
    have hh : 16 * Real.pi * coeff ≤ 1 := by
      unfold coeff
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hu : 1 ≤ Real.exp 15001 := Real.one_le_exp (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le, Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hε.le Real.pi_pos.le]
  refine mass_bound hns he (hε.trans_le coeff_small) he'
    (support s (cutoff t)) (fun _ _ => filter_subset _ _)
    (fun k _ => weight_pos s k t) ?_
  exact sum_compressed (reps_separated hc hns) (cutoff_pos t) (margin_pos t)
    (margin_small t) (cutoff_mul t).le (qmax_pos t)
    (best s t) (fun k => (best_spec s t k).2) (fun k => (best_spec s t k).1)
    _ (fun k _ => combined_factor s hd' ht hlo hhi k)

theorem sqrt_lower_explicit (hn : 2 ≤ n) :
    coeff * Real.sqrt (Real.logb 2 n) -
      max (Real.logb 2 3) (coeff * Real.sqrt 2 * Real.exp ((2 : ℝ) ^ 19)) ≤ degreeLogGap n :=
  sqrt_lower_of_mass coeff_pos coeff_small mass_proved hn

theorem sqrt_lower_large (hn : 2 ≤ n) (hx : 2 * Real.exp ((2 : ℝ) ^ 20) ≤ Real.logb 2 n) :
    coeff * Real.sqrt (Real.logb 2 n) - Real.logb 2 3 ≤ degreeLogGap n :=
  sqrt_large_of_mass coeff_pos coeff_small mass_proved hn hx

theorem sqrt_gap_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, coeff / 2 ≤ degreeLogGap n / Real.sqrt (Real.logb 2 n) :=
  sqrt_ratio_eventually_of_mass coeff_pos coeff_small mass_proved

end Twist.RootGap
