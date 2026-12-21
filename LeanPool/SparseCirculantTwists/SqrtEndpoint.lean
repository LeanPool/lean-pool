/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Additive

/-!
# Passing from the finite tent mass to a square-root gap

A threshold on the natural logarithm of the number of representatives is
kept explicit. Below it, the uniform estimate uses the binary degree bound.
-/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Real Filter

/-- A finite hypothesis for connected circulants excluding every strictly
stable nonzero twist. The size constraint uses the natural logarithm. -/
def MassEstimate (c : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {T : Finset (ZMod n)}, (circulant T).Connected →
    (∀ p, p ≠ 0 → ¬ Stable T p) →
    (2 : ℝ) ^ 20 ≤ Real.log (reps T).card →
    (n : ℝ) * (1 / 4 + c / Real.sqrt (reps T).card) ^ (reps T).card ≤ 3 / 2

private theorem tent_log_lower {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 4) :
    2 * ε - 2 * log 2 ≤ log (1 / 4 + ε) := by
  have hpos : 0 < 1 + 4 * ε := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hl
  have hb : (1 + 4 * ε)⁻¹ ≤ 1 - 2 * ε := by
    rw [← one_div, div_le_iff₀ hpos]
    nlinarith
  rw [show 1 / 4 + ε = (1 + 4 * ε) / 4 by ring, Real.log_div hpos.ne' (by norm_num),
    show log 4 = log 2 + log 2 by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
  linarith

private theorem algebra_lower {n d δ : ℕ} {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4)
    (hn : 0 < (n : ℝ)) (hd : 1 ≤ (d : ℝ)) (hu : 2 * (d : ℝ) ≤ δ + 1)
    (hl : logb 2 n ≤ 2 * (d : ℝ))
    (hm : (n : ℝ) * (1 / 4 + c / Real.sqrt d) ^ d ≤ 3 / 2) :
    c * Real.sqrt (logb 2 n) - logb 2 3 ≤ (δ : ℝ) - logb 2 n := by
  have hds : 1 ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by simpa using hd)
  have hdp : 0 < Real.sqrt d := by linarith
  have he : 0 < c / Real.sqrt d := div_pos hc hdp
  have he' : c / Real.sqrt d ≤ 1 / 4 := (div_le_iff₀ hdp).mpr (by linarith)
  have hn' := Real.log_le_log (mul_pos hn (pow_pos (show 0 < 1 / 4 + c / Real.sqrt d
      by positivity) d)) hm
  rw [Real.log_mul hn.ne' (by positivity), Real.log_pow, Real.log_div (by norm_num)
    (by norm_num)] at hn'
  have hlog := mul_le_mul_of_nonneg_left (tent_log_lower he he') (Nat.cast_nonneg d)
  have hde : (d : ℝ) * (c / Real.sqrt d) = c * Real.sqrt d := by
    rw [← mul_div_assoc, div_eq_iff hdp.ne', mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
  have hs : Real.sqrt (logb 2 n) ≤ 2 * Real.sqrt d := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h2' : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx : c * Real.sqrt (logb 2 n) * log 2 ≤ 2 * c * Real.sqrt d := calc
    _ ≤ c * Real.sqrt (logb 2 n) := mul_le_of_le_one_right (by positivity) h2'
    _ ≤ 2 * c * Real.sqrt d := by linarith only [mul_le_mul_of_nonneg_left hs hc.le]
  apply le_of_mul_le_mul_right _ h2
  rw [sub_mul, sub_mul, Real.logb, Real.logb, div_mul_cancel₀ _ h2.ne',
    div_mul_cancel₀ _ h2.ne']
  rw [Real.logb] at hx
  linarith only [hx, hde, hn', hlog, mul_le_mul_of_nonneg_right hu h2.le]

variable {c : ℝ}

/-- For a graph realizing the minimum, retain its representative count
and the sharper estimate whenever the mass hypothesis applies. -/
private theorem gap_cases (hc : 0 < c) (hc' : c ≤ 1 / 4) (hm : MassEstimate c)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    0 ≤ degreeLogGap n ∧ ∃ d : ℕ, 0 < (d : ℝ) ∧ logb 2 n ≤ 2 * (d : ℝ) ∧
      ((2 : ℝ) ^ 20 ≤ log d → c * Real.sqrt (logb 2 n) - logb 2 3 ≤ degreeLogGap n) := by
  obtain ⟨⟨T, hT, hdeg, hns⟩, hmin⟩ := minNoStableDegree_spec n
  have hlo : logb 2 n ≤ (minNoStableDegree n : ℝ) := Nat.ceil_le.mp hmin
  obtain ⟨hl, hu⟩ := reps_degree T
  rw [hdeg] at hl hu
  let d := (reps T).card
  have hd : logb 2 n ≤ 2 * (d : ℝ) := hlo.trans (by exact_mod_cast hl)
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hd0 : 0 < (d : ℝ) := by linarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn']
  have hdp : 0 < d := by exact_mod_cast hd0
  rw [degreeLogGap, dite_eq_right (NeZero.ne n)]
  refine ⟨sub_nonneg.mpr hlo, d, hd0, hd, fun h => ?_⟩
  exact algebra_lower hc hc' (by linarith) (by exact_mod_cast (show 1 ≤ d from hdp))
    (by exact_mod_cast hu) hd (hm hT hns h)

/-- Explicit order threshold above which only the constant log₂ 3 is lost. -/
theorem sqrt_large_of_mass (hc : 0 < c) (hc' : c ≤ 1 / 4) (hm : MassEstimate c)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hx : 2 * Real.exp ((2 : ℝ) ^ 20) ≤ Real.logb 2 n) :
    c * Real.sqrt (Real.logb 2 n) - Real.logb 2 3 ≤ degreeLogGap n := by
  obtain ⟨_, d, hd0, hd, hh⟩ := gap_cases hc hc' hm hn
  exact hh ((Real.le_log_iff_exp_le hd0).mpr (by linarith only [hd, hx]))

/-- A uniform square-root estimate. The second term in the maximum covers
the smaller orders using only nonnegativity of the degree gap. -/
theorem sqrt_lower_of_mass (hc : 0 < c) (hc' : c ≤ 1 / 4) (hm : MassEstimate c)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    c * Real.sqrt (Real.logb 2 n) -
      max (Real.logb 2 3) (c * Real.sqrt 2 * Real.exp ((2 : ℝ) ^ 19)) ≤ degreeLogGap n := by
  obtain ⟨h0, d, hd0, hd, hh⟩ := gap_cases hc hc' hm hn
  rcases le_total ((2 : ℝ) ^ 20) (log d) with h|h
  · exact (sub_le_sub_left (le_max_left _ _) _).trans (hh h)
  · have hs : Real.sqrt d ≤ exp ((2 : ℝ) ^ 19) := by
      rw [← Real.log_le_iff_le_exp (Real.sqrt_pos_of_pos hd0), Real.log_sqrt hd0.le]
      linarith only [h]
    have hsmall : c * Real.sqrt (logb 2 n) ≤ c * Real.sqrt 2 * exp ((2 : ℝ) ^ 19) := by
      have hsd := Real.sqrt_le_sqrt hd
      rw [Real.sqrt_mul (by norm_num)] at hsd
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hsd.trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))) hc.le
    exact (sub_nonpos.mpr (hsmall.trans (le_max_right _ _))).trans h0

/-- The explicit threshold can be absorbed at the cost of a factor two. -/
theorem sqrt_eventually_of_mass (hc : 0 < c) (hc' : c ≤ 1 / 4) (hm : MassEstimate c) :
    ∀ᶠ n : ℕ in Filter.atTop, c / 2 * Real.sqrt (Real.logb 2 n) ≤ degreeLogGap n := by
  have hbase : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hbase.eventually (eventually_ge_atTop (2 * exp ((2 : ℝ) ^ 20))),
    hbase.eventually (eventually_ge_atTop ((2 * logb 2 3 / c) ^ 2))] with n hn hx hy
  let : NeZero n := ⟨by omega⟩
  refine le_trans ?_ (sqrt_large_of_mass hc hc' hm hn hx)
  have hz := (div_le_iff₀ hc).mp (Real.le_sqrt_of_sq_le hy)
  linarith only [hz]

/-- The eventual lower bound expressed as a ratio. -/
theorem sqrt_ratio_eventually_of_mass (hc : 0 < c) (hc' : c ≤ 1 / 4) (hm : MassEstimate c) :
    ∀ᶠ n : ℕ in Filter.atTop, c / 2 ≤ degreeLogGap n / Real.sqrt (Real.logb 2 n) := by
  filter_upwards [eventually_ge_atTop 2, sqrt_eventually_of_mass hc hc' hm] with n hn hh
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  exact (le_div_iff₀ (Real.sqrt_pos_of_pos (Real.logb_pos (by norm_num) hn'))).mpr hh

end Twist.RootGap
