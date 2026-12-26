/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Stirling's formula and the quadratic part of the logarithmic binomial ratio. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem heatStirling_scaled_sqrt (d x : ℝ) (hd : 0 < d) :
    Real.sqrt (2 * (d ^ 2 * x)) = d * Real.sqrt (2 * x) := by
  rw [show 2 * (d ^ 2 * x) = d ^ 2 * (2 * x) by ring,
    Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]

private theorem heatStirling_factorial (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * n) *
        Real.exp ((n : ℝ) * (Real.log n - 1)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.exp_natCast_mul, Real.exp_sub, Real.exp_log hn', Stirling.stirlingSeq]
  have hs : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_div_cancel_right₀ _ hs]

/-- The probability (2^{-m}\binom{m-1}{a-1}), divided by the mesh width. -/
theorem heatStirling_binomial_eq (d : ℝ) (hd : 0 < d) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    let m := a + b
    let x := ((b : ℝ) - a) / m
    d⁻¹ * (2 : ℝ) ^ (-(m : ℤ)) * ((m - 1).choose (a - 1) : ℝ) =
      ((a : ℝ) / m) *
        (Stirling.stirlingSeq m / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
        (Real.sqrt (2 * (d ^ 2 * m)) /
          (Real.sqrt (2 * (d ^ 2 * a)) * Real.sqrt (2 * (d ^ 2 * b)))) *
        Real.exp (-(a : ℝ) * Real.log (1 - x) - (b : ℝ) * Real.log (1 + x)) := by
  dsimp only
  let m := a + b
  let x : ℝ := ((b : ℝ) - a) / m
  have hm : 0 < m := by omega
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsum : (m : ℝ) = (a : ℝ) + b := Nat.cast_add _ _
  have hChoose : ((m - 1).choose (a - 1) : ℝ) =
      (a : ℝ) / m * (m.factorial / ((a.factorial : ℝ) * b.factorial)) := by
    have hc := Nat.choose_mul (n := m) (k := a) (s := 1) (by omega)
    rw [Nat.choose_one_right, Nat.choose_one_right] at hc
    have hc' : (m.choose a : ℝ) * a =
        (m : ℝ) * ((m - 1).choose (a - 1) : ℝ) := by exact_mod_cast hc
    have hf := Nat.choose_mul_factorial_mul_factorial (n := m) (k := a) (by omega)
    rw [show m - a = b by dsimp [m]; omega] at hf
    have hf' : (m.choose a : ℝ) * a.factorial * b.factorial = m.factorial := by
      exact_mod_cast hf
    rw [← hf']
    have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
    have hfb : (b.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hfa hfb)]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hm'.ne').mpr
    rw [mul_comm _ (m : ℝ), ← hc']
    ring
  have hminus : 1 - x = 2 * (a : ℝ) / m := by
    dsimp [x]
    field_simp [hm'.ne']
    linarith only [hsum]
  have hplus : 1 + x = 2 * (b : ℝ) / m := by
    dsimp [x]
    field_simp [hm'.ne']
    linarith only [hsum]
  have hexp : -(a : ℝ) * Real.log (1 - x) - (b : ℝ) * Real.log (1 + x) =
      (m : ℝ) * (Real.log m - 1) - (a : ℝ) * (Real.log a - 1) -
        (b : ℝ) * (Real.log b - 1) - (m : ℝ) * Real.log 2 := by
    rw [hminus, hplus, Real.log_div (by positivity) hm'.ne',
      Real.log_div (by positivity) hm'.ne', Real.log_mul two_ne_zero ha'.ne',
      Real.log_mul two_ne_zero hb'.ne', hsum]
    ring
  change d⁻¹ * (2 : ℝ) ^ (-(m : ℤ)) * ((m - 1).choose (a - 1) : ℝ) =
    ((a : ℝ) / m) * (Stirling.stirlingSeq m / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
    (Real.sqrt (2 * (d ^ 2 * m)) /
      (Real.sqrt (2 * (d ^ 2 * a)) * Real.sqrt (2 * (d ^ 2 * b)))) *
    Real.exp (-(a : ℝ) * Real.log (1 - x) - (b : ℝ) * Real.log (1 + x))
  rw [hChoose, heatStirling_factorial m hm, heatStirling_factorial a ha,
    heatStirling_factorial b hb, hexp, Real.exp_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_natCast_mul (Real.log 2) m, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    zpow_neg, zpow_natCast,
    heatStirling_scaled_sqrt d m hd, heatStirling_scaled_sqrt d a hd,
    heatStirling_scaled_sqrt d b hd]
  have hs (j : ℕ) (hj : 0 < j) : Stirling.stirlingSeq j ≠ 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact (Stirling.stirlingSeq'_pos k).ne'
  field_simp [hd.ne', hm'.ne', hs a ha, hs b hb,
    show Real.sqrt (2 * (a : ℝ)) ≠ 0 by positivity,
    show Real.sqrt (2 * (b : ℝ)) ≠ 0 by positivity]

private theorem heatStirling_log_error (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 2
  norm_num [Finset.sum_range_succ] at h
  calc
    _ = |x + x ^ 2 / 2 + Real.log (1 - x)| := by congr 1; ring
    _ ≤ |x| ^ 3 / (1 - |x|) := h
    _ ≤ _ := (div_le_iff₀ (by linarith)).2 (by
      nlinarith only [mul_nonneg (pow_nonneg (abs_nonneg x) 3)
        (show 0 ≤ 1 - 2 * |x| by linarith)])

private theorem heatStirling_exponent_error (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ 1 / 2) (hbalance : (a + b) * x = b - a) :
    |-a * Real.log (1 - x) - b * Real.log (1 + x) + (a + b) * x ^ 2 / 2| ≤
      2 * (a + b) * |x| ^ 3 := by
  have h₁ := heatStirling_log_error x hx
  have h₂ := heatStirling_log_error (-x) (by rwa [abs_neg])
  rw [abs_neg, sub_neg_eq_add, neg_sq] at h₂
  have he : -a * Real.log (1 - x) - b * Real.log (1 + x) + (a + b) * x ^ 2 / 2 =
      -a * (Real.log (1 - x) + x + x ^ 2 / 2) +
      -b * (Real.log (1 + x) + -x + x ^ 2 / 2) := by
    linear_combination x * hbalance
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    _ ≤ a * (2 * |x| ^ 3) + b * (2 * |x| ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = _ := by ring

/-- Only the quadratic exponent survives when the imbalance is of diffusive size. -/
theorem heatStirling_exponent_tendsto {α : Type*} {F : Filter α} {d a b : α → ℝ}
    (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {t w : ℝ} (ht : 0 < t)
    (hmesh : Tendsto d F (𝓝 0))
    (hm : Tendsto (fun i => d i ^ 2 * (a i + b i)) F (𝓝 (2 * t)))
    (hw : Tendsto (fun i => d i * (b i - a i)) F (𝓝 w)) :
    let x := fun i => (b i - a i) / (a i + b i)
    Tendsto (fun i => -a i * Real.log (1 - x i) - b i * Real.log (1 + x i)) F
      (𝓝 (-(w ^ 2) / (4 * t))) := by
  let m : α → ℝ := fun i => a i + b i
  let x : α → ℝ := fun i => (b i - a i) / m i
  let y : α → ℝ := fun i => (d i * (b i - a i)) / (d i ^ 2 * m i)
  have hy : Tendsto y F (𝓝 (w / (2 * t))) := hw.div hm (by positivity)
  have hmpos : ∀ᶠ i in F, 0 < m i := by
    filter_upwards [hm.eventually_const_lt (show 0 < 2 * t by positivity)] with i hi
    by_contra! h
    exact hi.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
  have hxy : ∀ᶠ i in F, x i = d i * y i := by
    filter_upwards [hmpos] with i hi
    dsimp [x, y]
    field_simp [(hd i).ne', hi.ne']
  have hx : Tendsto x F (𝓝 0) := by
    simpa only [zero_mul] using (hmesh.mul hy).congr' (hxy.mono fun _ hi => hi.symm)
  have hquad : Tendsto (fun i => m i * x i ^ 2 / 2) F (𝓝 (w ^ 2 / (4 * t))) := by
    have h := (hm.mul (hy.pow 2)).div_const 2
    rw [show 2 * t * (w / (2 * t)) ^ 2 / 2 = w ^ 2 / (4 * t) by field_simp [ht.ne']; ring] at h
    apply h.congr'
    filter_upwards [hxy] with i hi
    change d i ^ 2 * m i * y i ^ 2 / 2 = m i * x i ^ 2 / 2
    rw [hi]
    ring
  have hrem : Tendsto (fun i => 2 * m i * |x i| ^ 3) F (𝓝 0) := by
    have h := ((((hm.mul (hy.abs.pow 2)).mul hx.abs).const_mul 2))
    simp only [abs_zero, mul_zero] at h
    apply h.congr'
    filter_upwards [hxy] with i hi
    change 2 * (d i ^ 2 * m i * |y i| ^ 2 * |x i|) = _
    have habs : |x i| ^ 2 = d i ^ 2 * |y i| ^ 2 := by
      rw [hi, abs_mul, abs_of_pos (hd i), mul_pow]
    rw [show |x i| ^ 3 = |x i| ^ 2 * |x i| from pow_succ _ _, habs]
    ring
  let e := fun i => -a i * Real.log (1 - x i) - b i * Real.log (1 + x i)
  have herr : Tendsto (fun i => e i + m i * x i ^ 2 / 2) F (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hrem
    filter_upwards [hmpos, hx.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1 / 2)]
      with i hi hxi
    apply heatStirling_exponent_error _ _ _ (ha i) (hb i) hxi
    exact mul_div_cancel₀ _ hi.ne'
  have h := herr.sub hquad
  rw [zero_sub, ← neg_div] at h
  apply h.congr'
  exact Eventually.of_forall fun i => add_sub_cancel_right (e i) _

end KPZDirectedLandscape.KPZFixedPoint
