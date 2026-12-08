/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration of the overlap bounds

At a small vertical displacement `t`, split the second overlap integral at
`s = √A`. Its first part costs at most `s * β(t)` and its second part costs
`A * log (s / t)`. This form of the manuscript's estimate leads directly to
an integrable logarithm and an explicit absolute constant.
-/

public section
namespace Carbery.Lower

open Set MeasureTheory Real intervalIntegral
open scoped Interval

theorem min_int {A b v : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    IntervalIntegrable (fun h ↦ min b (A / h)) volume 0 v := by
  apply (intervalIntegrable_const (c := b)).mono_fun' (by fun_prop)
  rw [uIoc_of_le hv]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hb (div_nonneg hA hx.1.le))]
  exact min_le_left _ _

private theorem div_int {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x ↦ A / x) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div continuousOn_id (fun _ hx ↦ ne_of_mem_of_not_mem hx
    (notMem_uIcc_of_lt ha hb))

private theorem integral_div_pos {a b : ℝ} (A : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, A / x) = A * log (b / a) := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]
  rfl

/-- A pointwise estimate on the short interval of displacements. -/
theorem short_bound {s t b : ℝ} (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s) (hb : 0 ≤ b)
    (h : b ^ 2 ≤ 2 * ∫ x in 0..s ^ 2 / t, min b (s ^ 2 / x)) :
    b ≤ s * ((2 + log s) - log t) := by
  have hsv : s ≤ s ^ 2 / t :=
    (le_div_iff₀ ht).2 (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hts hs.le)
  have hv := hs.trans_le hsv
  have hfull := min_int (sq_nonneg s) hb hv.le
  have hfirst := min_int (sq_nonneg s) hb hs.le
  have hlast : IntervalIntegrable (fun x ↦ min b (s ^ 2 / x)) volume s (s ^ 2 / t) :=
    hfull.mono_set (by rw [uIcc_of_le hsv, uIcc_of_le hv.le]; exact Icc_subset_Icc hs.le le_rfl)
  rw [← integral_add_adjacent_intervals hfirst hlast] at h
  have h₁ := integral_mono_on hs.le hfirst (intervalIntegrable_const (c := b))
    (fun x _ ↦ min_le_left b (s ^ 2 / x))
  have h₂ := integral_mono_on hsv hlast (div_int hs hv (A := s ^ 2))
    (fun x _ ↦ min_le_right b (s ^ 2 / x))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h₁
  rw [integral_div_pos _ hs hv, show s ^ 2 / t / s = s / t by field_simp,
    log_div hs.ne' ht.ne'] at h₂
  have hz : 0 ≤ log s - log t := sub_nonneg.mpr (log_le_log ht hts)
  have hcap : b ^ 2 ≤ 2 * (s * b + s ^ 2 * (log s - log t)) := by linarith
  by_contra! bad
  have h1 : s * (2 + (log s - log t)) < b := by linarith
  have h2 : 0 < b + s * (log s - log t) := by nlinarith only [mul_nonneg hs.le hz, h1, hs]
  nlinarith [mul_pos (sub_pos.mpr h1) h2, sq_nonneg (s * (log s - log t))]

/-- Integrating the two overlap bounds gives the leading coefficient one in
front of `A log(1 / A)`. The additive constant is six. -/
theorem integral_bound (β : ℝ → ℝ) {α A : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hA1 : A ≤ 1)
    (hn : ∀ t, 0 < t → t ≤ 1 → 0 ≤ β t) (hi : IntervalIntegrable β volume 0 1)
    (hf : α ^ 2 ≤ 2 * ∫ t in 0..1, β t)
    (hp : ∀ t, 0 < t → t ≤ 1 → β t ≤ A / t)
    (h₂ : 0 < A → ∀ t, 0 < t → t ≤ 1 → (β t) ^ 2 ≤ 2 * ∫ h in 0..A / t, min (β t) (A / h)) :
    0 < A ∧ α ^ 2 ≤ A * (log (1 / A) + 6) := by
  have hpos : 0 < A := by
    rcases hA.eq_or_lt with ha | ha
    · have hzero := integral_mono_on_of_le_Ioo (show (0 : ℝ) ≤ 1 by norm_num) hi
        (intervalIntegrable_const (c := (0 : ℝ))) (fun t ht ↦ by
          simpa [← ha] using hp t ht.1 ht.2.le)
      simp at hzero
      nlinarith [sq_pos_of_pos hα]
    · exact ha
  refine ⟨hpos, ?_⟩
  let s := sqrt A
  have hs : 0 < s := sqrt_pos.2 hpos
  have hs1 : s ≤ 1 := (sqrt_le_one).2 hA1
  have hsq : s ^ 2 = A := sq_sqrt hA
  have his : IntervalIntegrable β volume 0 s := hi.mono_set (by
    rw [uIcc_of_le hs.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Icc_subset_Icc le_rfl hs1)
  have hil : IntervalIntegrable β volume s 1 := hi.mono_set (by
    rw [uIcc_of_le hs1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Icc_subset_Icc hs.le le_rfl)
  have hm : IntervalIntegrable (fun t ↦ s * ((2 + log s) - log t)) volume 0 s :=
    (intervalIntegrable_const.sub intervalIntegrable_log').const_mul _
  have hshort := integral_mono_on_of_le_Ioo hs.le his hm (fun t ht ↦
    short_bound hs ht.1 ht.2.le (hn t ht.1 (ht.2.le.trans hs1)) (by
      rw [hsq]; exact h₂ hpos t ht.1 (ht.2.le.trans hs1)))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log',
    intervalIntegral.integral_const, integral_log_from_zero, sub_zero, smul_eq_mul] at hshort
  have hlong := integral_mono_on_of_le_Ioo hs1 hil (div_int hs zero_lt_one (A := A))
    (fun t ht ↦ hp t (hs.trans ht.1) ht.2.le)
  rw [integral_div_pos _ hs zero_lt_one, one_div, log_inv] at hlong
  rw [← integral_add_adjacent_intervals his hil] at hf
  have hlog : log A = 2 * log s := by rw [← hsq, log_pow]; norm_num
  rw [one_div, log_inv, hlog]
  nlinarith [hsq]

/-- Explicit inversion for `L = log (1/α) ≥ 1`. -/
theorem invert {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (hL : 1 ≤ log (1 / α))
    (h : α ^ 2 ≤ A * (log (1 / A) + 6)) :
    α ^ 2 / (2 * log (1 / α) + log (log (1 / α)) + 10) ≤ A := by
  let L := log (1 / α)
  let w := α ^ 2 / A
  have hw : 0 < w := div_pos (sq_pos_of_pos hα) hA
  have hlogw : log w = -2 * L - log A := by
    dsimp [w, L]; rw [log_div (pow_pos hα _).ne' hA.ne', log_pow, one_div, log_inv]; push_cast; ring
  have hwcap : w ≤ 2 * L + log w + 6 := by
    have := (div_le_iff₀ hA).2 (by simpa only [mul_comm A] using h : α ^ 2 ≤ (log (1 / A) + 6) * A)
    change w ≤ _ at this
    rw [one_div, log_inv] at this
    linarith
  have hlogtwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hhalf := log_le_sub_one_of_pos (div_pos hw (by norm_num : (0 : ℝ) < 2))
  rw [log_div hw.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hhalf
  have hL' : 1 ≤ L := hL
  have hw16 : w ≤ 16 * L := by linarith
  have hlw := log_le_log hw hw16
  rw [log_mul (by norm_num) (by linarith : L ≠ 0),
    show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at hlw
  norm_num at hlw
  have hwfinal : w ≤ 2 * L + log L + 10 := by linarith
  have hd : 0 < 2 * L + log L + 10 := by linarith [log_nonneg hL']
  exact (div_le_iff₀ hd).2 ((div_le_iff₀ hA).1 hwfinal |>.trans_eq (mul_comm _ _))

end Carbery.Lower
