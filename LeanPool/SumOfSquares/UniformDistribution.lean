/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The standardized uniform distribution

The uniform distribution on `[-√3, √3]` is Lebesgue measure conditioned on the interval,
`volume[|Icc (-√3) √3]` (`ProbabilityTheory.cond`), with density `1/(2√3)` on it. It is centered
with variance one.

* **Integrals** (`ProbabilityTheory.integral_uniform`):
  `∫ f d volume[|[-√3, √3]] = (2√3)⁻¹ ∫_{-√3}^{√3} f`. Continuous functions are integrable
  (`ProbabilityTheory.integrable_uniform`), the law is at most `(2√3)⁻¹ • volume`
  (`ProbabilityTheory.uniform_le_smul_volume`), and it has mean zero and variance one
  (`ProbabilityTheory.integral_id_uniform`, `ProbabilityTheory.integral_sq_uniform`).
* **Strict subgaussianity** (`ProbabilityTheory.integral_exp_mul_uniform_le`):
  `∫ e^{hx} ≤ e^{h²/2}` for every real `h`, the moment generating function of the standard
  Gaussian.
* **The Poincaré inequality** (`ProbabilityTheory.integral_sq_sub_sq_uniform_le`):
  `∫ f² - (∫ f)² ≤ (3/2) ∫ f'²` for `f` with a continuous derivative `f'`; for polynomials,
  `ProbabilityTheory.integral_eval_sq_sub_sq_uniform_le`.

**Proof sketch.** *Subgaussianity*: for `h ≠ 0` the integral is `sinh y/y = ∑ₖ y^{2k}/(2k + 1)!`
with `y = √3 h`, and `(2k + 1)! ≥ 6^k k!` compares it termwise with `e^{y²/6} = e^{h²/2}`.
*Poincaré*: the variance is at most `E (f(X) - f(0))²`. On `[0, √3]`, Cauchy–Schwarz gives
`(f(x) - f(0))² ≤ x ∫_0^x f'² ≤ x ∫_0^{√3} f'²`, which integrates to `(3/2) ∫_0^{√3} f'²`, and
`x ↦ f(-x)` gives the same on `[-√3, 0]`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped Nat

private lemma sqrt_three_pos : 0 < √3 := by positivity

private lemma sq_sqrt_three : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma volume_Icc_sqrt_three : volume (Icc (-√3) √3) = ENNReal.ofReal (2 * √3) := by
  rw [Real.volume_Icc]
  congr 1
  ring

instance : IsProbabilityMeasure (volume[|Icc (-√3) √3]) :=
  cond_isProbabilityMeasure_of_finite
    (by rw [volume_Icc_sqrt_three]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (by rw [volume_Icc_sqrt_three]; exact ENNReal.ofReal_ne_top)

/-! ### Integrals -/

/-- Integrals against the uniform distribution on `[-√3, √3]`. -/
theorem integral_uniform (f : ℝ → ℝ) :
    ∫ x, f x ∂volume[|Icc (-√3) √3] = (2 * √3)⁻¹ * ∫ x in (-√3)..√3, f x := by
  rw [ProbabilityTheory.cond, integral_smul_measure, volume_Icc_sqrt_three, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [sqrt_three_pos]), smul_eq_mul]

/-- Continuous functions are integrable against the uniform distribution on `[-√3, √3]`. -/
theorem integrable_uniform {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (volume[|Icc (-√3) √3]) := by
  rw [ProbabilityTheory.cond]
  refine hf.integrableOn_Icc.smul_measure (ENNReal.inv_ne_top.2 ?_)
  rw [volume_Icc_sqrt_three]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- The uniform distribution on `[-√3, √3]` has density at most `1/(2√3)`. -/
theorem uniform_le_smul_volume :
    volume[|Icc (-√3) √3] ≤ ENNReal.ofReal (2 * √3)⁻¹ • volume := by
  rw [ProbabilityTheory.cond, volume_Icc_sqrt_three, ← ENNReal.ofReal_inv_of_pos (by positivity),
    Measure.le_iff']
  intro t
  simp only [smul_apply, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self

/-- The uniform distribution on `[-√3, √3]` is centered. -/
theorem integral_id_uniform : ∫ x, x ∂volume[|Icc (-√3) √3] = 0 := by
  rw [integral_uniform, integral_id]
  ring

/-- The uniform distribution on `[-√3, √3]` has variance one. -/
theorem integral_sq_uniform : ∫ x, x ^ 2 ∂volume[|Icc (-√3) √3] = 1 := by
  have h3 := sqrt_three_pos
  have e : √3 ^ 3 = 3 * √3 := by rw [pow_succ, sq_sqrt_three]
  rw [integral_uniform, integral_pow, show (-√3) ^ (2 + 1) = -(√3 ^ 3) by ring, e]
  field_simp
  ring

/-! ### Strict subgaussianity -/

/-- `6^k k! ≤ (2k + 1)!`. -/
private lemma six_pow_mul_factorial_le (k : ℕ) : 6 ^ k * k ! ≤ (2 * k + 1)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1 + 1),
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k, pow_succ]
    calc 6 ^ k * 6 * ((k + 1) * k !) = 6 * (k + 1) * (6 ^ k * k !) := by ring
      _ ≤ (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1) * (2 * k + 1)! :=
        Nat.mul_le_mul (by nlinarith) ih
      _ = (2 * k + 1 + 1 + 1) * ((2 * k + 1 + 1) * (2 * k + 1)!) := by ring

/-- `sinh y / y ≤ e^{y²/6}`. -/
private lemma sinh_div_le_exp (y : ℝ) (hy : y ≠ 0) : Real.sinh y / y ≤ Real.exp (y ^ 2 / 6) := by
  have h₁ : HasSum (fun k : ℕ ↦ (y ^ 2) ^ k / ((2 * k + 1)! : ℝ)) (Real.sinh y / y) := by
    convert (Real.hasSum_sinh y).div_const y using 1
    ext k
    rw [← pow_mul, pow_succ]
    field_simp
  have h₂ : HasSum (fun k : ℕ ↦ (y ^ 2 / 6) ^ k / (k ! : ℝ)) (Real.exp (y ^ 2 / 6)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine hasSum_le (fun k ↦ ?_) h₁ h₂
  have hk : (6 : ℝ) ^ k * k ! ≤ (2 * k + 1)! := by exact_mod_cast six_pow_mul_factorial_le k
  rw [div_pow, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hk

/-- **The uniform distribution on `[-√3, √3]` is strictly subgaussian**: `∫ e^{hx} ≤ e^{h²/2}`
for every real `h`. -/
theorem integral_exp_mul_uniform_le (h : ℝ) :
    ∫ x, Real.exp (h * x) ∂volume[|Icc (-√3) √3] ≤ Real.exp (h ^ 2 / 2) := by
  have h3 := sqrt_three_pos
  rw [integral_uniform]
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    rw [show √3 - -√3 = 2 * √3 by ring, inv_mul_cancel₀ (by positivity)]
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hh, integral_exp, smul_eq_mul]
  have e : (2 * √3)⁻¹ * (h⁻¹ * (Real.exp (h * √3) - Real.exp (h * -√3))) =
      Real.sinh (√3 * h) / (√3 * h) := by
    rw [Real.sinh_eq, mul_neg, mul_comm h]
    field_simp
  rw [e]
  have := sinh_div_le_exp (√3 * h) (mul_ne_zero h3.ne' hh)
  rwa [mul_pow, sq_sqrt_three, show 3 * h ^ 2 / 6 = h ^ 2 / 2 by ring] at this

/-! ### The Poincaré inequality -/

/-- Cauchy–Schwarz on `[0, x]`: `(∫_0^x g)² ≤ x ∫_0^x g²`. -/
private lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    (∫ t in (0)..x, g t) ^ 2 ≤ x * ∫ t in (0)..x, g t ^ 2 := by
  set A := ∫ t in (0)..x, g t
  set B := ∫ t in (0)..x, g t ^ 2
  have hexp (s : ℝ) : ∫ t in (0)..x, (g t - s) ^ 2 = B - 2 * s * A + s ^ 2 * x := by
    have : (fun t ↦ (g t - s) ^ 2) = fun t ↦ (g t ^ 2 - 2 * s * g t) + s ^ 2 := by
      ext t
      ring
    rw [this, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t ↦ g t ^ 2 - 2 * s * g t).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t ↦ g t ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t ↦ 2 * s * g t).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hpos (s : ℝ) : 0 ≤ x * ∫ t in (0)..x, (g t - s) ^ 2 := by
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (intervalIntegral.integral_nonneg hx fun t _ ↦ sq_nonneg _)
    · rw [intervalIntegral.integral_symm]
      exact mul_nonneg_of_nonpos_of_nonpos hx
        (neg_nonpos.2 (intervalIntegral.integral_nonneg hx fun t _ ↦ sq_nonneg _))
  rcases eq_or_ne x 0 with hx | hx
  · simp [A, hx]
  · have := hpos (A / x)
    rw [hexp] at this
    have e : x * (B - 2 * (A / x) * A + (A / x) ^ 2 * x) = x * B - A ^ 2 := by
      field_simp
      ring
    linarith

/-- `∫_0^a (f(x) - f(0))² ≤ (a²/2) ∫_0^a f'²` for `a ≥ 0`. -/
private lemma integral_sub_apply_zero_sq_le {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in (0)..a, (f x - f 0) ^ 2 ≤ a ^ 2 / 2 * ∫ x in (0)..a, g x ^ 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  set B := ∫ x in (0)..a, g x ^ 2
  have hle : ∀ x ∈ Icc 0 a, (f x - f 0) ^ 2 ≤ x * B := fun x hx ↦ by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hf y)
      (hg.intervalIntegrable 0 x)]
    refine (sq_intervalIntegral_le hg x).trans (mul_le_mul_of_nonneg_left ?_ hx.1)
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ fun t ↦ sq_nonneg (g t))
      ((by fun_prop : Continuous fun t ↦ g t ^ 2).intervalIntegrable _ _)
  calc ∫ x in (0)..a, (f x - f 0) ^ 2 ≤ ∫ x in (0)..a, x * B :=
        intervalIntegral.integral_mono_on ha
          ((by fun_prop : Continuous fun x ↦ (f x - f 0) ^ 2).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x ↦ x * B).intervalIntegrable _ _) hle
    _ = a ^ 2 / 2 * B := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring

/-- `∫_{-a}^a (f(x) - f(0))² ≤ (a²/2) ∫_{-a}^a f'²` for `a ≥ 0`. -/
private lemma integral_sub_apply_zero_sq_le_symm {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in (-a)..a, (f x - f 0) ^ 2 ≤ a ^ 2 / 2 * ∫ x in (-a)..a, g x ^ 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have h₁ := integral_sub_apply_zero_sq_le hf hg ha
  have h₂ := integral_sub_apply_zero_sq_le (f := fun x ↦ f (-x)) (g := fun x ↦ -g (-x))
    (fun x ↦ by simpa [Function.comp_def] using (hf (-x)).comp x (hasDerivAt_neg x))
    (by fun_prop) ha
  simp only [neg_zero, neg_sq] at h₂
  rw [intervalIntegral.integral_comp_neg (fun x ↦ (f x - f 0) ^ 2),
    intervalIntegral.integral_comp_neg (fun x ↦ g x ^ 2), neg_zero] at h₂
  have i₁ : ∀ b c : ℝ, IntervalIntegrable (fun x ↦ (f x - f 0) ^ 2) volume b c := fun b c ↦
    (by fun_prop : Continuous fun x ↦ (f x - f 0) ^ 2).intervalIntegrable _ _
  have i₂ : ∀ b c : ℝ, IntervalIntegrable (fun x ↦ g x ^ 2) volume b c := fun b c ↦
    (by fun_prop : Continuous fun x ↦ g x ^ 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (i₁ (-a) 0) (i₁ 0 a),
    ← intervalIntegral.integral_add_adjacent_intervals (i₂ (-a) 0) (i₂ 0 a)]
  linarith

/-- **The Poincaré inequality for the uniform distribution on `[-√3, √3]`**:
`∫ f² - (∫ f)² ≤ (3/2) ∫ f'²` for `f` with a continuous derivative `f'`. -/
theorem integral_sq_sub_sq_uniform_le {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) :
    ∫ x, f x ^ 2 ∂volume[|Icc (-√3) √3] - (∫ x, f x ∂volume[|Icc (-√3) √3]) ^ 2 ≤
      3 / 2 * ∫ x, g x ^ 2 ∂volume[|Icc (-√3) √3] := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have h3 := sqrt_three_pos
  have h := integral_sub_apply_zero_sq_le_symm hf hg h3.le
  rw [sq_sqrt_three] at h
  set A₁ := ∫ x in (-√3)..√3, f x
  set A₂ := ∫ x in (-√3)..√3, f x ^ 2
  have e : ∫ x in (-√3)..√3, (f x - f 0) ^ 2 = A₂ - 2 * f 0 * A₁ + f 0 ^ 2 * (2 * √3) := by
    have : (fun x ↦ (f x - f 0) ^ 2) = fun x ↦ (f x ^ 2 - 2 * f 0 * f x) + f 0 ^ 2 := by
      ext x
      ring
    rw [this, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x ↦ f x ^ 2 - 2 * f 0 * f x).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x ↦ f x ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x ↦ 2 * f 0 * f x).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h
  simp only [integral_uniform]
  set c := (2 * √3)⁻¹
  have hc : c * (2 * √3) = 1 := inv_mul_cancel₀ (by positivity)
  have hc0 : 0 < c := by positivity
  have h' := mul_le_mul_of_nonneg_left h hc0.le
  have e' : c * (A₂ - 2 * f 0 * A₁ + f 0 ^ 2 * (2 * √3)) = c * A₂ - 2 * f 0 * (c * A₁) + f 0 ^ 2 :=
    by rw [show c * (A₂ - 2 * f 0 * A₁ + f 0 ^ 2 * (2 * √3)) =
      c * A₂ - 2 * f 0 * (c * A₁) + f 0 ^ 2 * (c * (2 * √3)) by ring, hc, mul_one]
  rw [e'] at h'
  nlinarith [sq_nonneg (c * A₁ - f 0)]

/-- **The Poincaré inequality for the uniform distribution on `[-√3, √3]`**, for polynomials:
`∫ g² - (∫ g)² ≤ (3/2) ∫ g'²`. -/
theorem integral_eval_sq_sub_sq_uniform_le (g : Polynomial ℝ) :
    ∫ x, g.eval x ^ 2 ∂volume[|Icc (-√3) √3] - (∫ x, g.eval x ∂volume[|Icc (-√3) √3]) ^ 2 ≤
      3 / 2 * ∫ x, (Polynomial.derivative g).eval x ^ 2 ∂volume[|Icc (-√3) √3] :=
  integral_sq_sub_sq_uniform_le (fun x ↦ g.hasDerivAt x) (Polynomial.continuous _)

end ProbabilityTheory
