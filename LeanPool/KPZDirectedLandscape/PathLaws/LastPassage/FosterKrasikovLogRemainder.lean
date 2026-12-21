/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Foster–Krasikov logarithmic remainder -/

@[expose] public section

namespace PathLaws.LastPassage

open MeasureTheory Set

/-- The logarithmic estimate used in Foster–Krasikov, Lemma 3. -/
theorem foster_krasikov_log_lower {e : ℝ} (he : 0 ≤ e) :
    e - e ^ 2 / 2 ≤ Real.log (1 + e) := by
  -- Compare the quadratic truncation with the standard rational lower bound.
  have hr := Real.le_log_one_add_of_nonneg he
  have hp : 0 < e + 2 := by linarith
  have hc : e - e ^ 2 / 2 ≤ 2 * e / (e + 2) := by
    apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg (sq_nonneg e) he]
  exact hc.trans hr

/-- The remainder integrand is integrable on the interval of Foster–Krasikov,
Lemma 3, under its strict oscillatory-region condition. -/
theorem foster_krasikov_remainder_integrable {k x : ℝ} (hx : 0 ≤ x)
    (h : x ^ 2 < 2 * k - 3 / 2) :
    IntervalIntegrable (fun t : ℝ => 30 * k * t /
      ((2 * k - t ^ 2) ^ 2 * (2 * (2 * k - t ^ 2) - 3) ^ 2)) volume 0 x := by
  -- Both denominator factors stay positive on the integration interval.
  apply ContinuousOn.intervalIntegrable_of_Icc hx
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    have ht2 : t ^ 2 ≤ x ^ 2 := by nlinarith [ht.1, ht.2]
    have hy : 0 < 2 * k - t ^ 2 := by linarith
    have hz : 0 < 2 * (2 * k - t ^ 2) - 3 := by linarith
    exact mul_ne_zero (pow_ne_zero _ hy.ne') (pow_ne_zero _ hz.ne')

/-- The final rational cancellation in Foster–Krasikov, Lemma 3. -/
theorem foster_krasikov_remainder_cancellation {k x : ℝ} (hk : 6 ≤ k)
    (h : x ^ 2 < 2 * k - 3 / 2) :
    15 * x ^ 2 * (4 * k ^ 2 - 2 * k * (2 * k - x ^ 2) +
      (2 * k - x ^ 2) ^ 2 - 3 * k) /
      (2 * k * (2 * k - x ^ 2) * (4 * k - 3) *
        (2 * (2 * k - x ^ 2) - 3) ^ 2) ≤
      15 * x ^ 2 / (2 * (2 * k - x ^ 2) *
        (2 * (2 * k - x ^ 2) - 3) ^ 2) := by
  -- The numerator is bounded by k times the factor 4k - 3.
  have hy : 0 < 2 * k - x ^ 2 := by linarith
  have hz : 0 < 2 * (2 * k - x ^ 2) - 3 := by linarith
  have hk0 : 0 < k := by linarith
  have hk4 : 0 < 4 * k - 3 := by linarith
  have hn : 4 * k ^ 2 - 2 * k * (2 * k - x ^ 2) +
      (2 * k - x ^ 2) ^ 2 - 3 * k ≤ k * (4 * k - 3) := by
    nlinarith [mul_nonneg hy.le (sq_nonneg x)]
  have hd : 0 < 2 * (2 * k - x ^ 2) *
      (2 * (2 * k - x ^ 2) - 3) ^ 2 := by positivity
  have hden : 0 < k * (4 * k - 3) := mul_pos hk0 hk4
  have hm := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) (sq_nonneg x))
  have hh : 15 * x ^ 2 * (4 * k ^ 2 - 2 * k * (2 * k - x ^ 2) +
      (2 * k - x ^ 2) ^ 2 - 3 * k) /
      ((k * (4 * k - 3)) * (2 * (2 * k - x ^ 2) *
        (2 * (2 * k - x ^ 2) - 3) ^ 2)) ≤
      15 * x ^ 2 / (2 * (2 * k - x ^ 2) *
        (2 * (2 * k - x ^ 2) - 3) ^ 2) := by
    apply (div_le_div_iff₀ (mul_pos hden hd) hd).2
    nlinarith [mul_le_mul_of_nonneg_right hm hd.le]
  convert hh using 1; ring

private theorem remainder_primitive_deriv (y : ℝ) (hy : 3 / 2 < y) :
    HasDerivAt (fun y : ℝ => (4 / 27 : ℝ) * Real.log y - 1 / (9*y) -
      (4 / 27 : ℝ) * Real.log (2*y-3) - 2 / (9*(2*y-3)))
      (1 / (y^2 * (2*y-3)^2)) y := by
  -- Differentiate each logarithmic and reciprocal term on the positive domain.
  have hy0 : y ≠ 0 := by linarith
  have hz0 : 2*y-3 ≠ 0 := by linarith
  have hd := (((((hasDerivAt_const y (4/27 : ℝ)).mul (Real.hasDerivAt_log hy0)).sub
    ((hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_const y (9 : ℝ)).mul (hasDerivAt_id y)) (by simpa
      using mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hy0))).sub
    ((hasDerivAt_const y (4/27 : ℝ)).mul (Real.hasDerivAt_log hz0 |>.comp y
      (((hasDerivAt_const y (2 : ℝ)).mul (hasDerivAt_id y)).sub (hasDerivAt_const y 3))))).sub
    ((hasDerivAt_const y (2 : ℝ)).div ((hasDerivAt_const y (9 : ℝ)).mul
      (((hasDerivAt_const y (2 : ℝ)).mul (hasDerivAt_id y)).sub (hasDerivAt_const y 3))) (by simpa
        using mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hz0)))
  -- The resulting rational expression is the stated partial fraction identity.
  convert hd using 1
  · rfl
  · simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq, zero_mul, mul_one, sub_zero,
    zero_sub]
    simp only [zero_add, one_mul]
    generalize hz : 2 * y - 3 = z at *
    field_simp [hy0, hz0]
    rw [← hz]
    ring


private theorem remainder_integral_evaluation {k x : ℝ} (hx : 0 ≤ x)
    (h : x ^ 2 < 2 * k - 3 / 2) :
    (∫ t in (0 : ℝ)..x, 30 * k * t /
      ((2 * k - t ^ 2) ^ 2 * (2 * (2 * k - t ^ 2) - 3) ^ 2)) =
    (-15 * k) * ((4 / 27 : ℝ) * Real.log (2*k-x^2) - 1/(9*(2*k-x^2)) -
      (4/27 : ℝ) * Real.log (2*(2*k-x^2)-3) - 2/(9*(2*(2*k-x^2)-3))) -
    (-15 * k) * ((4 / 27 : ℝ) * Real.log (2*k) - 1/(9*(2*k)) -
      (4/27 : ℝ) * Real.log (2*(2*k)-3) - 2/(9*(2*(2*k)-3))) := by
  -- The interval lies in the positive domain of the primitive.
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ => (-15*k) * ((4/27 : ℝ)*Real.log (2*k-t^2) -
        1/(9*(2*k-t^2)) - (4/27 : ℝ)*Real.log (2*(2*k-t^2)-3) -
        2/(9*(2*(2*k-t^2)-3))))
        (30*k*t / ((2*k-t^2)^2 * (2*(2*k-t^2)-3)^2)) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht2 : t^2 ≤ x^2 := by nlinarith [ht.1, ht.2]
    have hy : 3/2 < 2*k-t^2 := by linarith
    have hp := remainder_primitive_deriv (2*k-t^2) hy
    have hinner := (hasDerivAt_const t (2*k)).sub ((hasDerivAt_id t).pow 2)
    have hh := (hasDerivAt_const t (-15*k)).mul (hp.comp t hinner)
    convert hh using 1
    · rfl
    · simp only [Function.comp_apply, id_eq, zero_mul, zero_sub, mul_one, zero_add]
      ring
  -- Apply the fundamental theorem with the previously established integrability.
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (foster_krasikov_remainder_integrable hx h)


/-- Foster–Krasikov, Lemma 3: the integral remainder has the printed upper bound. -/
theorem foster_krasikov_remainder_bound {k x : ℝ} (hk : 6 ≤ k) (hx : 0 ≤ x)
    (h : x ^ 2 < 2 * k - 3 / 2) :
    IntervalIntegrable (fun t : ℝ => 30 * k * t /
      ((2*k-t^2)^2 * (2*(2*k-t^2)-3)^2)) volume 0 x ∧
    (∫ t in (0 : ℝ)..x, 30*k*t /
      ((2*k-t^2)^2 * (2*(2*k-t^2)-3)^2)) ≤
      15*x^2 / (2*(2*k-x^2)*(2*(2*k-x^2)-3)^2) := by
  refine ⟨foster_krasikov_remainder_integrable hx h, ?_⟩
  let y : ℝ := 2*k-x^2
  let z : ℝ := 2*y-3
  let e : ℝ := 3*x^2/(2*k*z)
  have hk0 : 0 < k := by linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hz : 0 < z := by dsimp [z, y]; linarith
  have hw : 0 < 4*k-3 := by linarith
  have he : 0 ≤ e := by dsimp [e]; positivity
  -- The ratio of the two endpoint logarithms is 1 + e.
  have hratio : y * (4*k-3) / (2*k*z) = 1 + e := by
    dsimp [e]
    field_simp [hk0.ne', hz.ne']
    dsimp [z, y]
    ring
  have hlog : Real.log y - Real.log z - Real.log (2*k) + Real.log (4*k-3) =
      Real.log (1+e) := by
    rw [← hratio, Real.log_div (mul_ne_zero hy.ne' hw.ne')
      (mul_ne_zero (mul_ne_zero (by norm_num) hk0.ne') hz.ne'),
      Real.log_mul hy.ne' hw.ne', Real.log_mul (mul_ne_zero (by norm_num) hk0.ne') hz.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hk0.ne']
    ring
  have hlower := foster_krasikov_log_lower he
  have hi := remainder_integral_evaluation hx h
  have hc := foster_krasikov_remainder_cancellation hk h
  -- Insert the quadratic log bound and simplify to the rational cancellation.
  have hl : e - e^2/2 ≤ Real.log y - Real.log z - Real.log (2*k) +
      Real.log (4*k-3) := by linarith
  have hident :
      (-15*k) * ((4/27 : ℝ)*Real.log y - 1/(9*y) -
        (4/27 : ℝ)*Real.log z - 2/(9*z)) -
      (-15*k) * ((4/27 : ℝ)*Real.log (2*k) - 1/(9*(2*k)) -
        (4/27 : ℝ)*Real.log (4*k-3) - 2/(9*(4*k-3))) =
      15*x^2*(4*k^2-2*k*y+y^2-3*k)/(2*k*y*(4*k-3)*z^2) -
      (20*k/9) * ((Real.log y - Real.log z - Real.log (2*k) +
        Real.log (4*k-3)) - (e-e^2/2)) := by
    dsimp [e]
    generalize hw' : 4*k-3 = w at *
    field_simp [hk0.ne', hy.ne', hz.ne', hw.ne']
    rw [← hw']
    dsimp [z, y]
    ring
  have hn : 0 ≤ (20*k/9) * ((Real.log y - Real.log z - Real.log (2*k) +
        Real.log (4*k-3)) - (e-e^2/2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hl)
  have hfinal : (-15*k) * ((4/27 : ℝ)*Real.log y - 1/(9*y) -
        (4/27 : ℝ)*Real.log z - 2/(9*z)) -
      (-15*k) * ((4/27 : ℝ)*Real.log (2*k) - 1/(9*(2*k)) -
        (4/27 : ℝ)*Real.log (4*k-3) - 2/(9*(4*k-3))) ≤
      15*x^2 / (2*y*z^2) := by
    rw [hident]
    have hc' : 15*x^2*(4*k^2-2*k*y+y^2-3*k)/(2*k*y*(4*k-3)*z^2) ≤
        15*x^2/(2*y*z^2) := by simpa [y, z] using hc
    linarith
  rw [hi]
  simpa only [y, z, show 2*(2*k)-3 = 4*k-3 by ring] using hfinal

end PathLaws.LastPassage
