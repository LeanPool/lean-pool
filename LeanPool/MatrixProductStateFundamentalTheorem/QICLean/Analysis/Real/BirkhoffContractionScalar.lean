/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar bound for the Birkhoff contraction coefficient

The logarithmic distance between two fractional-linear comparison endpoints
is bounded by the distance between the input endpoints times
`tanh (Δ / 4)`. This is the real-variable bound used in the finite-diameter
case of Wolf, *Quantum Channels & Operations*, Theorem 8.18. The passage
from cone order to these endpoints is separate.
-/

@[expose] public section

namespace Real

private theorem birkhoff_derivative_bound_squares (a b x : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hx : 0 ≤ x) :
    b ^ 2 * x / (1 + b ^ 2 * x) - a ^ 2 * x / (1 + a ^ 2 * x) ≤ (b - a) / (b + a) := by
  have hb : 0 < b := ha.trans_le hab
  have ha' : 0 < 1 + a ^ 2 * x := by positivity
  have hb' : 0 < 1 + b ^ 2 * x := by positivity
  have he : b ^ 2 * x / (1 + b ^ 2 * x) - a ^ 2 * x / (1 + a ^ 2 * x) =
      ((b - a) * (b + a) * x) / ((1 + b ^ 2 * x) * (1 + a ^ 2 * x)) := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (mul_pos hb' ha') (add_pos hb ha)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (1 - a * b * x))]

/-- For positive ordered endpoints the logistic derivative difference is uniformly bounded
by the sharp square-root ratio. -/
theorem birkhoff_logistic_derivative_bounds {α β x : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hx : 0 ≤ x) :
    0 ≤ β * x / (1 + β * x) - α * x / (1 + α * x) ∧
      β * x / (1 + β * x) - α * x / (1 + α * x) ≤
        (√β - √α) / (√β + √α) := by
  have hβ := hα.trans_le hαβ
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hαβ) hx]
  · have h := birkhoff_derivative_bound_squares (√α) (√β) x
      (Real.sqrt_pos.2 hα) (Real.sqrt_le_sqrt hαβ) hx
    rwa [Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le] at h

/-- The derivative bound is attained at the reciprocal product of the square roots. -/
theorem birkhoff_logistic_derivative_attains {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let x := (√α * √β)⁻¹
    β * x / (1 + β * x) - α * x / (1 + α * x) = (√β - √α) / (√β + √α) := by
  let a := √α
  let b := √β
  have ha : 0 < a := Real.sqrt_pos.2 hα
  have hb : 0 < b := Real.sqrt_pos.2 hβ
  have hα' : α = a ^ 2 := (Real.sq_sqrt hα.le).symm
  have hβ' : β = b ^ 2 := (Real.sq_sqrt hβ.le).symm
  let x := (a * b)⁻¹
  change β * x / (1 + β * x) - α * x / (1 + α * x) = (b - a) / (b + a)
  have hx : 0 < x := by positivity
  have hax : a ^ 2 * x = a / b := by dsimp [x]; field_simp
  have hbx : b ^ 2 * x = b / a := by dsimp [x]; field_simp
  rw [hα', hβ', hax, hbx]
  field_simp
  ring

/-- The square-root ratio is the hyperbolic tangent of one fourth of the log ratio. -/
theorem birkhoff_sqrt_ratio_eq_tanh {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (√β - √α) / (√β + √α) = tanh (log (β / α) / 4) := by
  let t := log (β / α) / 4
  have ht : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hsq : exp t ^ 2 = √β / √α := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    calc
      (exp t ^ 2) ^ 2 = exp (log (β / α)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        congr 1
        dsimp [t]
        ring
      _ = β / α := exp_log (div_pos hβ hα)
      _ = (√β / √α) ^ 2 := by rw [div_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt hα.le]
  change _ = tanh t
  rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity)]
  have hs := (eq_div_iff (Real.sqrt_pos.2 hα).ne').mp hsq
  apply mul_right_cancel₀ (exp_pos t).ne'
  calc
    ((√β - √α) * (exp t + exp (-t))) * exp t =
        (√β - √α) * (exp t ^ 2 + 1) := by
      rw [mul_assoc, show (exp t + exp (-t)) * exp t = exp t ^ 2 + 1 by
        rw [add_mul, ← pow_two, mul_comm (exp (-t)), ht]]
    _ = (exp t ^ 2 - 1) * (√β + √α) := by linear_combination -2 * hs
    _ = ((exp t - exp (-t)) * exp t) * (√β + √α) := by
      congr 1
      rw [sub_mul, ← pow_two, mul_comm (exp (-t)), ht]
    _ = _ := by ring

private theorem hasDerivAt_birkhoff_logarithm (a : ℝ) (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ log ((1 + a * exp s) / (1 + a)))
      (a * exp t / (1 + a * exp t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + a * exp s) (a * exp t) t := by
    exact ((hasDerivAt_exp t).const_mul a).const_add 1
  have he := hd.log (by positivity : 1 + a * exp t ≠ 0)
  have he' := he.sub_const (log (1 + a))
  convert he' using 1
  funext s
  exact log_div (by positivity) (by positivity)

/-- Sharp integrated scalar bound underlying the finite-diameter Birkhoff contraction. -/
theorem birkhoff_log_ratio_le {α β r : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hr : 1 ≤ r) :
    log ((1 + β * r) / (1 + β)) - log ((1 + α * r) / (1 + α)) ≤
      tanh (log (β / α) / 4) * log r := by
  let F (t : ℝ) := log ((1 + β * exp t) / (1 + β)) - log ((1 + α * exp t) / (1 + α))
  let D (t : ℝ) := β * exp t / (1 + β * exp t) - α * exp t / (1 + α * exp t)
  have hβ := hα.trans_le hαβ
  have hd (t : ℝ) : HasDerivAt F (D t) t :=
    (hasDerivAt_birkhoff_logarithm β hβ t).sub (hasDerivAt_birkhoff_logarithm α hα t)
  have hb (t : ℝ) : ‖D t‖ ≤ tanh (log (β / α) / 4) := by
    obtain ⟨hn, hu⟩ := birkhoff_logistic_derivative_bounds hα hαβ (exp_pos t).le
    change 0 ≤ D t at hn
    rw [Real.norm_of_nonneg hn, ← birkhoff_sqrt_ratio_eq_tanh hα hβ]
    exact hu
  have hv : log r ∈ Set.Icc (0 : ℝ) (log r) := ⟨Real.log_nonneg hr, le_rfl⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hb t) (log r) hv
  have hzero : F 0 = 0 := by
    dsimp [F]
    rw [exp_zero, mul_one, mul_one, div_self (by positivity), div_self (by positivity),
      log_one, sub_self]
  rw [hzero, sub_zero, sub_zero] at h
  have hF : F (log r) =
      log ((1 + β * r) / (1 + β)) - log ((1 + α * r) / (1 + α)) := by
    simp only [F, exp_log (zero_lt_one.trans_le hr)]
  rw [← hF]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)

/-- The contraction coefficient is increasing with the diameter. -/
theorem birkhoff_tanh_quarter_mono : Monotone (fun d : ℝ ↦ tanh (d / 4)) := by
  intro a b hab
  have h : exp (a / 4) * exp (-(b / 4)) ≤ exp (b / 4) * exp (-(a / 4)) := by
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  simp only
  rw [tanh_eq, tanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h]

/-- The scalar bound in the form of the two cone comparison endpoints. -/
theorem birkhoff_endpoint_log_ratio_le {α β m M Δ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hm : 0 < m) (hmM : m ≤ M)
    (hΔ : log (β / α) ≤ Δ) :
    log (((M * β + m) / (1 + β)) / ((M * α + m) / (1 + α))) ≤
      tanh (Δ / 4) * log (M / m) := by
  have hβ := hα.trans_le hαβ
  have hM := hm.trans_le hmM
  have hr : 1 ≤ M / m := (le_div_iff₀ hm).mpr (by simpa using hmM)
  have hnormalize (a : ℝ) (ha : 0 < a) :
      (M * a + m) / (1 + a) = m * ((1 + a * (M / m)) / (1 + a)) := by
    field_simp
    ring
  rw [hnormalize β hβ, hnormalize α hα, log_div (by positivity) (by positivity),
    log_mul hm.ne' (by positivity), log_mul hm.ne' (by positivity)]
  calc
    _ = log ((1 + β * (M / m)) / (1 + β)) - log ((1 + α * (M / m)) / (1 + α)) := by ring
    _ ≤ tanh (log (β / α) / 4) * log (M / m) := birkhoff_log_ratio_le hα hαβ hr
    _ ≤ _ := mul_le_mul_of_nonneg_right (birkhoff_tanh_quarter_mono hΔ) (log_nonneg hr)

/-- The derivative at the optimal mixture forces any secant bound to be
at least the Birkhoff coefficient. -/
theorem birkhoff_tanh_quarter_le_of_mixture_bound {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : let a := (√α * √β)⁻¹
      ∀ s : ℝ, 0 < s →
        log ((1 + β * a * exp s) / (1 + β * a)) -
          log ((1 + α * a * exp s) / (1 + α * a)) ≤ c * s) :
    tanh (log (β / α) / 4) ≤ c := by
  let a := (√α * √β)⁻¹
  have ha : 0 < a := by positivity
  let f (s : ℝ) := log ((1 + β * a * exp s) / (1 + β * a)) -
    log ((1 + α * a * exp s) / (1 + α * a))
  have hd : HasDerivAt f (tanh (log (β / α) / 4)) 0 := by
    have d := (hasDerivAt_birkhoff_logarithm (β * a) (mul_pos hβ ha) 0).sub
      (hasDerivAt_birkhoff_logarithm (α * a) (mul_pos hα ha) 0)
    simpa only [exp_zero, mul_one, birkhoff_logistic_derivative_attains hα hβ,
      birkhoff_sqrt_ratio_eq_tanh hα hβ, Pi.sub_def, f, a] using d
  have hz : f 0 = 0 := by
    dsimp [f]
    rw [exp_zero, mul_one, mul_one, div_self (by positivity), div_self (by positivity),
      log_one, sub_self]
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ))
    Set.self_notMem_Ioi).1 hd.hasDerivWithinAt
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, sub_zero, hz, sub_zero]
  exact (div_le_iff₀ hs).2 (h s hs)

end Real
