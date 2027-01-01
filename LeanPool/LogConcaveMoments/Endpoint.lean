/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import LeanPool.LogConcaveMoments.Poly

/-! Endpoint estimate for the truncated exponential density with mean zero. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real intervalIntegral MeasureTheory Set

lemma exp_upper {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ 2) :
    exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 480 := by
  let p : ℝ → ℝ := fun y => 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 480
  have hd : ∀ y, HasDerivAt (fun y => p y * exp (-y)) (y ^ 5 * (2 - y) / 480 * exp (-y)) y := by
    intro y
    have h1 : HasDerivAt p (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 80) y := by
      have := (((((((hasDerivAt_id y).const_add 1).add ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 4 y).div_const 24)).add
        ((hasDerivAt_pow 5 y).div_const 120)).add ((hasDerivAt_pow 6 y).div_const 480))
      exact this.congr_deriv (by norm_num; ring)
    have h2 : HasDerivAt (fun y => exp (-y)) (-exp (-y)) y := by
      simpa using (hasDerivAt_neg y).exp
    exact (h1.mul h2).congr_deriv (by simp only [p]; ring)
  have hm : MonotoneOn (fun y => p y * exp (-y)) (Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx := interior_subset hx
    rw [(hd x).deriv]
    have : 0 ≤ 2 - x := by linarith [hx.2]
    have := hx.1
    positivity
  have := hm (left_mem_Icc.2 (by norm_num)) ⟨h0, h2⟩ h0
  simp only [p] at this
  norm_num at this
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at this
  linarith

lemma exp_lower {y : ℝ} (h0 : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 ≤ exp y := by
  have := sum_le_exp_of_nonneg h0 6
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

lemma int_xexp (a b : ℝ) :
    ∫ x in a..b, x * exp (a - x) = (a + 1) - (b + 1) * exp (a - b) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => -(x + 1) * exp (a - x)) (x * exp (a - x)) x := by
    intro x _
    have h2 : HasDerivAt (fun x => exp (a - x)) (exp (a - x) * (-1)) x :=
      ((hasDerivAt_id x).const_sub a).exp
    exact (((hasDerivAt_id x).add_const 1).neg.mul h2).congr_deriv (by simp; ring)
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

/-- The mass of the negative part. -/
lemma int_sinh (a : ℝ) :
    ∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) = 1 + a - (1 - a) * exp (2 * a) := by
  have hd : ∀ x ∈ uIcc 0 a, HasDerivAt (fun x => 2 * exp a * (x * cosh x - sinh x))
      (2 * exp a * (x * sinh x)) x := by
    intro x _
    exact ((((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).const_mul
      (2 * exp a)).congr_deriv (by simp)
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  have : exp (2 * a) = exp a * exp a := by rw [← exp_add]; ring_nf
  have h2 : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
  rw [cosh_eq, sinh_eq, this]
  simp
  linear_combination (a + 1) * h2

lemma cont_xlog (a : ℝ) : Continuous fun x : ℝ => x * (log a - log x) := by
  have : (fun x : ℝ => x * (log a - log x)) = fun x => x * log a - x * log x := by ext; ring
  rw [this]
  exact (continuous_id.mul continuous_const).sub continuous_mul_log

lemma cont_xlog2 (a : ℝ) : Continuous fun x : ℝ => x ^ 2 * (log a - log x) ^ 2 := by
  have : (fun x : ℝ => x ^ 2 * (log a - log x) ^ 2) = fun x => (x * (log a - log x)) ^ 2
      := by ext; ring
  rw [this]; exact (cont_xlog a).pow 2

lemma int_log1 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x ^ 2 * ((log a - log x) - 1 / 3) = 0 := by
  have e : (fun x : ℝ => x ^ 2 * ((log a - log x) - 1 / 3)) =
      fun x => x * (x * (log a - log x)) - x ^ 2 / 3 := by ext; ring
  have cA : Continuous fun x : ℝ => x ^ 2 * (x * (log a - log x)) / 3 :=
    ((continuous_pow 2).mul (cont_xlog a)).div_const 3
  have := integral_eq_sub_of_hasDerivAt_of_le (f := fun x : ℝ => x ^ 2 * (x * (log a - log x)) / 3)
    (f' := fun x => x ^ 2 * ((log a - log x) - 1 / 3)) ha.le cA.continuousOn ?_ ?_
  · rw [this]; simp
  · intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := (hasDerivAt_log hx0).const_sub (log a)
    have h2 := (((hasDerivAt_pow 2 x).mul ((hasDerivAt_id x).mul h1))).div_const 3
    exact h2.congr_deriv (by simp; field_simp; ring)
  · rw [e]
    exact ((continuous_id.mul (cont_xlog a)).sub ((continuous_pow 2).div_const
        3)).intervalIntegrable _ _

lemma int_log2 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x ^ 2 * ((log a - log x) ^ 2 - 2 / 9) = 0 := by
  have e : (fun x : ℝ => x ^ 2 * ((log a - log x) ^ 2 - 2 / 9)) =
      fun x => x ^ 2 * (log a - log x) ^ 2 - x ^ 2 * (2 / 9) := by ext; ring
  have cA : Continuous fun x : ℝ => x * (x ^ 2 * (log a - log x) ^ 2) / 3
      + 2 * (x ^ 2 * (x * (log a - log x))) / 9 :=
    ((continuous_id.mul (cont_xlog2 a)).div_const 3).add
      ((continuous_const.mul ((continuous_pow 2).mul (cont_xlog a))).div_const 9)
  have := integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x : ℝ => x * (x ^ 2 * (log a - log x) ^ 2) / 3 + 2 * (x ^ 2 * (x * (log a
        - log x))) / 9)
    (f' := fun x => x ^ 2 * ((log a - log x) ^ 2 - 2 / 9)) ha.le cA.continuousOn ?_ ?_
  · rw [this]; simp
  · intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := (hasDerivAt_log hx0).const_sub (log a)
    have h2 := (((hasDerivAt_id x).mul ((hasDerivAt_pow 2 x).mul (h1.pow 2))).div_const 3).add
      ((((hasDerivAt_pow 2 x).mul ((hasDerivAt_id x).mul h1)).const_mul 2).div_const 9)
    exact h2.congr_deriv (by simp; field_simp; ring)
  · rw [e]
    exact ((cont_xlog2 a).sub ((continuous_pow 2).mul continuous_const)).intervalIntegrable _ _

lemma sinh_ratio_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : sinh x / x ≤ sinh y / y := by
  have hc : ConvexOn ℝ (Ici 0) sinh := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn ?_
    rw [Real.deriv_sinh, interior_Ici]
    intro u hu v hv huv
    exact cosh_le_cosh.2 (by rw [abs_of_pos hu, abs_of_pos hv]; exact huv)
  have := hc.secant_mono (a := 0) (x := x) (y := y) (by simp) hx.le (hx.trans_le hxy).le hx.ne'
    (hx.trans_le hxy).ne' hxy
  simpa using this

/-- Moving the weight from `x^2` to `x sinh x` lowers the average of a decreasing function. -/
lemma weight_compare {a c : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioc 0 a, ∀ y ∈ Ioc 0 a, x ≤ y → g y ≤ g x)
    (hz : ∃ z ∈ Ioc 0 a, g z = c)
    (h0 : ∫ x in (0 : ℝ)..a, x ^ 2 * (g x - c) = 0)
    (hi : IntervalIntegrable (fun x => x ^ 2 * (g x - c)) volume 0 a)
    (hi2 : IntervalIntegrable (fun x => x * sinh x * (g x - c)) volume 0 a) :
    ∫ x in (0 : ℝ)..a, x * sinh x * (g x - c) ≤ 0 := by
  obtain ⟨z, hz, hzc⟩ := hz
  have : ∫ x in (0 : ℝ)..a, x * sinh x * (g x - c) ≤
      ∫ x in (0 : ℝ)..a, (sinh z / z) * (x ^ 2 * (g x - c)) := by
    refine integral_mono_on_of_le_Ioo ha.le hi2 (hi.const_mul _) ?_
    intro x hx
    have hx0 := hx.1
    have e : x * sinh x * (g x - c) = (sinh x / x) * (x ^ 2 * (g x - c)) := by field_simp
    rw [e]
    rcases le_total x z with h | h
    · have h1 := hg x ⟨hx0, hx.2.le⟩ z hz h
      exact mul_le_mul_of_nonneg_right (sinh_ratio_mono hx0 h)
        (mul_nonneg (sq_nonneg _) (by linarith))
    · have h1 := hg z hz x ⟨hx0, hx.2.le⟩ h
      exact mul_le_mul_of_nonpos_right (sinh_ratio_mono hz.1 h)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
  rw [intervalIntegral.integral_const_mul, h0, mul_zero] at this
  exact this

lemma exists_log_eq {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∃ z ∈ Ioc 0 a, log a - log z = c := by
  refine ⟨a * exp (-c), ⟨by positivity, ?_⟩, ?_⟩
  · have : exp (-c) ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith
  · rw [log_mul ha.ne' (exp_pos _).ne', log_exp]; ring

lemma cont_sinhlog (a : ℝ) : Continuous fun x : ℝ => x * sinh x * (log a - log x) := by
  have : (fun x : ℝ => x * sinh x * (log a - log x)) =
    fun x => sinh x * (x * (log a - log x)) := by ext; ring
  rw [this]; exact continuous_sinh.mul (cont_xlog a)

/-- `sinh x / x` extended continuously. -/
lemma cont_sinhlog2 {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun x : ℝ => x * sinh x * (log a - log x) ^ 2) volume 0 a := by
  have h1 := ((cont_xlog2 a).mul (continuous_const (y := sinh a / a))).intervalIntegrable
    (μ := volume) 0 a
  refine h1.mono_fun' (by fun_prop) ?_
  rw [uIoc_of_le ha.le, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have hs : 0 < sinh x := sinh_pos_iff.2 hx.1
  have hx0 := hx.1
  rw [norm_of_nonneg (by positivity)]
  have := sinh_ratio_mono hx.1 hx.2
  calc x * sinh x * (log a - log x) ^ 2 = x ^ 2 * (log a - log x) ^ 2 * (sinh x / x)
      := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- First and second logarithmic moments of the negative part. -/
lemma neg_part {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) * (log a - log x) ≤
        (1 + a - (1 - a) * exp (2 * a)) / 3 ∧
    ∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) * (log a - log x) ^ 2 ≤
        2 * (1 + a - (1 - a) * exp (2 * a)) / 9 := by
  have mono : ∀ x ∈ Ioc 0 a, ∀ y ∈ Ioc 0 a, x ≤ y → log a - log y ≤ log a - log x :=
    fun x hx y _ hxy => by linarith [log_le_log hx.1 hxy]
  have nn : ∀ x ∈ Ioc 0 a, 0 ≤ log a - log x := fun x hx => by linarith [log_le_log hx.1 hx.2]
  have ci : IntervalIntegrable (fun x : ℝ => x * sinh x) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  have cs : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => x ^ 2 * c) volume 0 a := fun c => by
    apply Continuous.intervalIntegrable; fun_prop
  have i1 : IntervalIntegrable (fun x : ℝ => x * sinh x * (log a - log x)) volume 0 a :=
    (cont_sinhlog a).intervalIntegrable _ _
  have i2 := cont_sinhlog2 ha
  have c1 : IntervalIntegrable (fun x : ℝ => x ^ 2 * (log a - log x)) volume 0 a := by
    have : (fun x : ℝ => x ^ 2 * (log a - log x)) = fun x => x * (x * (log a - log x)) := by
      ext x
      ring
    rw [this]; exact (continuous_id.mul (cont_xlog a)).intervalIntegrable _ _
  have w1 := weight_compare ha mono (exists_log_eq ha (by norm_num)) (int_log1 ha)
    (by simpa only [mul_sub] using c1.sub (cs _))
    (by simpa only [mul_sub] using i1.sub (ci.mul_const _))
  have w2 := weight_compare ha (g := fun x => (log a - log x) ^ 2)
    (fun x hx y hy hxy => pow_le_pow_left₀ (nn y hy) (mono x hx y hy hxy) 2)
    (by
      obtain ⟨z, hz, h⟩ := exists_log_eq ha (sqrt_nonneg (2 / 9))
      exact ⟨z, hz, by simp only [h]; exact sq_sqrt (by norm_num)⟩) (int_log2 ha)
    (by simpa only [mul_sub] using ((cont_xlog2 a).intervalIntegrable _ _).sub (cs _))
    (by simpa only [mul_sub] using i2.sub (ci.mul_const _))
  have R := int_sinh a
  rw [intervalIntegral.integral_const_mul] at R
  simp only [mul_sub (_ * sinh _)] at w1 w2
  have w1' : ∫ x in (0 : ℝ)..a, (x * sinh x * (log a - log x) - x * sinh x * (1 / 3)) ≤ 0 := by
    simpa only [mul_sub] using w1
  rw [intervalIntegral.integral_sub i1 (ci.mul_const _), intervalIntegral.integral_mul_const] at w1'
  rw [intervalIntegral.integral_sub i2 (ci.mul_const _), intervalIntegral.integral_mul_const] at w2
  have hE := exp_pos a
  constructor
  · have : ∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) * (log a - log x) =
        2 * exp a * ∫ x in (0 : ℝ)..a, x * sinh x * (log a - log x) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext; ring
    rw [this, ← R]; nlinarith
  · have : ∫ x in (0 : ℝ)..a, 2 * exp a * (x * sinh x) * (log a - log x) ^ 2 =
        2 * exp a * ∫ x in (0 : ℝ)..a, x * sinh x * (log a - log x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext; ring
    rw [this, ← R]; nlinarith

/-- First logarithmic moment of the positive part. -/
lemma pos_part {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (1 - exp (a - b)) + (1 - (1 + (b - a)) * exp (a - b)) / (a + (1 - exp (a - b))) ≤
      ∫ x in a..b, exp (a - x) * (log x - log a + 1) := by
  set E := exp (a - b) with hE
  set d := b - a with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hE1 : E < 1 := exp_lt_one_iff.2 (by linarith)
  have hE0 : 0 < E := exp_pos _
  set M := a + (1 - E) with hM
  have hM0 : 0 < M := by rw [hM]; linarith
  -- the comparison integral
  have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun x => exp (a - x) *
      (-1 - (2 / M - a / M ^ 2) * ((x - a) + 1) + ((x - a) ^ 2 + 2 * (x - a) + 2) / (2 * M ^ 2)))
      (exp (a - x) * (2 * (x - a) * (1 / M - (x + a) / (4 * M ^ 2)) + 1)) x := by
    intro x _
    have h2 : HasDerivAt (fun x => exp (a - x)) (exp (a - x) * (-1)) x :=
      ((hasDerivAt_id x).const_sub a).exp
    have h3 := (hasDerivAt_id x).sub_const a
    have h4 := (((h3.add_const 1).const_mul (2 / M - a / M ^ 2)).const_sub (-1)).add
      ((((h3.pow 2).add (h3.const_mul 2)).add_const 2).div_const (2 * M ^ 2))
    exact (h2.mul h4).congr_deriv (by simp; field_simp; ring)
  have hint := integral_eq_sub_of_hasDerivAt hder (by apply Continuous.intervalIntegrable; fun_prop)
  have hle : ∫ x in a..b, exp (a - x) * (2 * (x - a) * (1 / M - (x + a) / (4 * M ^ 2)) + 1) ≤
      ∫ x in a..b, exp (a - x) * (log x - log a + 1) := by
    refine integral_mono_on hab.le (by apply Continuous.intervalIntegrable; fun_prop) ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      have : ContinuousOn log (Icc a b) := continuousOn_log.mono fun x hx => by
        have := hx.1; simp; linarith
      fun_prop
    · intro x hx
      have hxa : 0 ≤ x - a := by linarith [hx.1]
      have hx0 : 0 < x := by linarith [hx.1]
      refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ 1) (exp_pos _).le
      have h1 := le_log_one_add_of_nonneg (x := (x - a) / a) (by positivity)
      have e1 : 1 + (x - a) / a = x / a := by field_simp; ring
      rw [e1, log_div hx0.ne' ha.ne'] at h1
      refine le_trans ?_ h1
      have e2 : 2 * ((x - a) / a) / ((x - a) / a + 2) = 2 * (x - a) * (1 / (x + a)) := by
        field_simp; ring
      rw [e2]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hp : 0 < x + a := by linarith
      rw [div_sub_div _ _ hM0.ne' (by positivity), div_le_div_iff₀ (by positivity) hp]
      nlinarith [mul_nonneg hM0.le (sq_nonneg (2 * M - (x + a)))]
  refine le_trans ?_ hle
  rw [hint]
  simp only [sub_self, exp_zero]
  -- the elementary inequality
  have key : 2 ≤ d ^ 2 + 2 * (1 + d) * E := by
    let φ : ℝ → ℝ := fun t => t ^ 2 + 2 * (1 + t) * exp (-t)
    have hφ : ∀ t, HasDerivAt φ (2 * t * (1 - exp (-t))) t := by
      intro t
      have h2 : HasDerivAt (fun y => exp (-y)) (-exp (-t)) t
          := by simpa using (hasDerivAt_neg t).exp
      exact ((hasDerivAt_pow 2 t).add ((((hasDerivAt_id t).const_add 1).const_mul 2).mul
          h2)).congr_deriv
        (by simp; ring)
    have hmono : MonotoneOn φ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun x _ => (hφ x).continuousAt.continuousWithinAt)
        (fun x _ => (hφ x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hx : (0 : ℝ) ≤ x := interior_subset hx
      rw [(hφ x).deriv]
      have : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
      exact mul_nonneg (by positivity) (by linarith)
    have := hmono (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 hd0.le) hd0.le
    simp only [φ] at this
    have e : exp (-d) = E := by rw [hE, hd]; ring_nf
    rw [e] at this
    norm_num at this
    linarith
  have key2 : 0 ≤ E * (d ^ 2 - 2 + 2 * (1 + d) * E) := mul_nonneg hE0.le (by linarith)
  have ea : a = M - (1 - E) := by rw [hM]; ring
  rw [← sub_nonneg]
  have : (E * (-1 - (2 / M - a / M ^ 2) * (d + 1) + (d ^ 2 + 2 * d + 2) / (2 * M ^ 2)) -
      1 * (-1 - (2 / M - a / M ^ 2) * (0 + 1) + (0 ^ 2 + 2 * 0 + 2) / (2 * M ^ 2))) -
      ((1 - E) + (1 - (1 + d) * E) / M) = E * (d ^ 2 - 2 + 2 * (1 + d) * E) / (2 * M ^ 2) := by
    rw [ea]; field_simp; ring
  rw [this]
  positivity

/-- Consequences of the mean-zero condition. -/
lemma params {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : (1 - a) * exp a = (1 + b) * exp (-b)) :
    a < 1 ∧ a < b ∧ 0 < 1 + a - (1 - a) * exp (2 * a) ∧
      1 + a - (1 - a) * exp (2 * a) = (a + 1) - (b + 1) * exp (a - b) := by
  have h1 : a < 1 := by
    have : 0 < (1 - a) * exp a := by rw [hm]; positivity
    linarith [(pos_iff_pos_of_mul_pos this).2 (exp_pos a)]
  have e1 : (1 - a) * exp (2 * a) = (b + 1) * exp (a - b) := by
    have : exp (2 * a) = exp a * exp a := by rw [← exp_add]; ring_nf
    have h2 : exp (a - b) = exp a * exp (-b) := by rw [← exp_add]; ring_nf
    rw [this, h2]; linear_combination exp a * hm
  have hR : 0 < 1 + a - (1 - a) * exp (2 * a) := by
    have hu := exp_upper (y := 2 * a) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 - a by linarith)
    have : 0 < 2 / 3 * a ^ 3 + 2 / 3 * a ^ 4 + 2 / 5 * a ^ 5 := by positivity
    have h3 : 0 ≤ a ^ 6 * (1 - a) := mul_nonneg (by positivity) (by linarith)
    have h4 : 0 ≤ a ^ 6 := by positivity
    nlinarith
  refine ⟨h1, ?_, hR, by rw [e1]; ring⟩
  by_contra hba
  have hba : b ≤ a := not_lt.1 hba
  have h2 := add_one_le_exp (a - b)
  have h3 : (b + 1) * (a - b + 1) ≤ (b + 1) * exp (a - b)
      := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 0 ≤ (a - b) * b := mul_nonneg (by linarith) hb.le
  rw [e1] at hR
  nlinarith

/-- The endpoint inequality in the form needed for log-convexity. -/
theorem endpoint {a b P N1 N2 Qp : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : (1 - a) * exp a = (1 + b) * exp (-b))
    (hP : (1 - exp (a - b)) + (1 - (1 + (b - a)) * exp (a - b)) / (a + (1 - exp (a - b))) ≤ P)
    (hN0 : 0 ≤ N1) (hN1 : N1 ≤ (1 + a - (1 - a) * exp (2 * a)) / 3)
    (hN2 : N2 ≤ 2 * (1 + a - (1 - a) * exp (2 * a)) / 9)
    (hQ : P ^ 2 ≤ (a + (1 - exp (a - b))) * Qp) :
    (P + N1) ^ 2 ≤ (a * exp (2 * a) + (a + (1 - exp (a - b))) - (1 + a - (1 - a) * exp (2 * a)))
        * (Qp
        - N2) := by
  obtain ⟨h1, hab, hR, hR2⟩ := params ha hb hm
  have hu := exp_upper (y := 2 * a) (by linarith) (by linarith)
  have hl := exp_lower (y := 2 * a) (by linarith)
  set e := exp (2 * a) with he
  set E := exp (a - b) with hE
  have hE1 : E < 1 := exp_lt_one_iff.2 (by linarith)
  have hE0 : 0 < E := exp_pos _
  set R := 1 + a - (1 - a) * e with hRd
  set K := e - 1 - a with hKd
  set G := 1 - E with hG
  have hG0 : 0 < G := by rw [hG]; linarith
  have hG1 : G ≤ 1 := by rw [hG]; linarith
  have h1a : 0 ≤ 1 - a := by linarith
  have u1 := mul_le_mul_of_nonneg_left hu h1a
  have l1 := mul_le_mul_of_nonneg_left hl h1a
  have RL : 2 * a ^ 7 / 15 + 2 * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2 * a ^ 4 / 3 + 2 * a ^ 3 / 3 ≤ R
      := by rw [hRd]; linarith only [u1]
  have RU : R ≤ 4 * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2 * a ^ 4 / 3 + 2 * a ^ 3 / 3 := by
    rw [hRd]
    linarith only [l1]
  have KL : 4 * a ^ 5 / 15 + 2 * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a ≤ K := by
    rw [hKd]
    linarith only [hl]
  have KU : K ≤ 2 * a ^ 6 / 15 + 4 * a ^ 5 / 15 + 2 * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a
      := by rw [hKd]; linarith only [hu]
  have hdE : 1 - (b - a) ≤ E := by have := add_one_le_exp (a - b); rw [← hE] at this; linarith
  have RG : R ≤ G * (a + G) := by
    rw [hR2, hG]
    nlinarith only [mul_nonneg hE0.le (sub_nonneg.2 hdE)]
  have hG2 : 2 / 3 * a ^ 2 ≤ G := by
    by_contra hcon
    have hcon : G < 2 / 3 * a ^ 2 := not_le.1 hcon
    have p1 : G * (a + G) ≤ 2 / 3 * a ^ 2 * (a + 2 / 3 * a ^ 2) := by gcongr
    have p2 : 0 < a ^ 4 := by positivity
    have p3 : 0 < a ^ 5 := by positivity
    have p4 : 0 < a ^ 6 := by positivity
    have p5 : 0 < a ^ 7 := by positivity
    linarith only [RL, RG, p1, p2, p3, p4, p5]
  have main := poly_main ha h1 hG2 hG1 KL KU RL RU
  set M := a + G with hM
  have hM0 : 0 < M := by positivity
  have hK0 : 0 < K := by
    have : 0 < 4 * a ^ 5 / 15 + 2 * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a := by positivity
    linarith
  have hP' : (G ^ 2 + R) / M ≤ P := by
    refine le_trans (le_of_eq ?_) hP
    have : 1 - (1 + (b - a)) * E = R - a * G := by rw [hR2, hG]; ring
    rw [this, hM]; field_simp; ring
  set P0 := (G ^ 2 + R) / M with hP0
  have hP00 : 0 < P0 := by positivity
  have hPM : G ^ 2 + R = P0 * M := by rw [hP0]; field_simp
  have hPp : 0 < P := hP00.trans_le hP'
  -- the quadratic is positive at `P0`, hence at `P`
  have q0 : 0 < 9 * K * P0 ^ 2 - 6 * M * R * P0 - M * R * (R + 2 * (M + K)) := by
    rw [hPM] at main
    have : 9 * K * (P0 * M) ^ 2 - 6 * M ^ 2 * R * (P0 * M) - M ^ 3 * R * (R + 2 * (M + K)) =
      M ^ 2 * (9 * K * P0 ^ 2 - 6 * M * R * P0 - M * R * (R + 2 * (M + K))) := by ring
    rw [this] at main
    exact (mul_pos_iff_of_pos_left (by positivity)).1 main
  have q1 : 0 < 9 * K * P ^ 2 - 6 * M * R * P - M * R * (R + 2 * (M + K)) := by
    have : P0 * (9 * K * P ^ 2 - 6 * M * R * P - M * R * (R + 2 * (M + K))) =
      P * (9 * K * P0 ^ 2 - 6 * M * R * P0 - M * R * (R + 2 * (M + K))) +
        (P - P0) * (9 * K * P * P0 + M * R * (R + 2 * (M + K))) := by ring
    have h2 : 0 < P0 * (9 * K * P ^ 2 - 6 * M * R * P - M * R * (R + 2 * (M + K))) := by
      rw [this]
      exact add_pos_of_pos_of_nonneg (mul_pos hPp q0)
        (mul_nonneg (sub_nonneg.2 hP') (by positivity))
    exact (mul_pos_iff_of_pos_left hP00).1 h2
  have eD : a * e + M - R = M + K := by rw [hRd, hKd]; ring
  rw [eD]
  have s1 : (P + N1) ^ 2 ≤ (P + R / 3) ^ 2 := by gcongr
  refine s1.trans ?_
  have s2 : P ^ 2 / M ≤ Qp := by rw [div_le_iff₀ hM0]; linarith
  have s3 : (M + K) * (P ^ 2 / M - 2 * R / 9) ≤ (M + K) * (Qp - N2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_trans ?_ s3
  rw [← sub_nonneg]
  have : (M + K) * (P ^ 2 / M - 2 * R / 9) - (P + R / 3) ^ 2 =
      (9 * K * P ^ 2 - 6 * M * R * P - M * R * (R + 2 * (M + K))) / (9 * M) := by field_simp; ring
  rw [this]; positivity

end LogConcaveMoments
