/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/LogSobolev/Hypercontractivity.lean
-/

public import LeanPool.GaussianFourthMoment.GaussianLogSobolev
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Mehler

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
public import TauCeti.Analysis.Convolution.Basic

/-!
# Nelson's Gaussian hypercontractivity

This file defines the Mehler (Ornstein–Uhlenbeck) semigroup on a finite-dimensional real inner
product space with its standard Gaussian measure, and proves Nelson's hypercontractivity. The case
of `ℝ` follows Gross's argument, with the entropy bound
`entropy_le_half_integral_deriv_sq_div_gaussianReal`, and the general case follows by tensorization
with Minkowski's integral inequality.

## Main declarations

* `ProbabilityTheory.stdGaussianMehler`: the Mehler semigroup.
* `ProbabilityTheory.stdGaussianMehler_const`, `ProbabilityTheory.stdGaussianMehler_add`,
  `ProbabilityTheory.stdGaussianMehler_const_mul`: its action on constants, sums and scalar
  multiples.
* `ProbabilityTheory.lintegral_hypercontractivity_stdGaussian`,
  `ProbabilityTheory.hypercontractivity_stdGaussian`: Nelson's hypercontractivity, with integrals in
  `ℝ≥0∞` and in `ℝ`.
* `ProbabilityTheory.hypercontractivity_stdGaussian_mvPolynomial`: the case of polynomials in
  several variables.
-/

public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric MvPolynomial ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Multivariate Ornstein–Uhlenbeck / Mehler semigroup -/

section MultivariateMehler

section Basic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The **multivariate Ornstein–Uhlenbeck (Mehler) semigroup** on `E`. -/
def stdGaussianMehler (t : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂stdGaussian E

/-- Definitional unfolding of `stdGaussianMehler`. -/
theorem stdGaussianMehler_def (t : ℝ) (f : E → ℝ) (x : E) : stdGaussianMehler t f x =
    ∫ y, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂stdGaussian E := by
  rw [stdGaussianMehler]

/-- `stdGaussianMehler` preserves constant functions. -/
@[simp] theorem stdGaussianMehler_const (t c : ℝ) (x : E) :
    stdGaussianMehler t (fun _ : E ↦ c) x = c := by simp [stdGaussianMehler_def]

/-- `stdGaussianMehler` is additive whenever both kernel sections are integrable. -/
theorem stdGaussianMehler_add (t : ℝ) (x : E) {f g : E → ℝ}
    (hf : Integrable (fun y ↦ f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y))
      (stdGaussian E))
    (hg : Integrable (fun y ↦ g (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y))
      (stdGaussian E)) : stdGaussianMehler t (fun z ↦ f z + g z) x =
    stdGaussianMehler t f x + stdGaussianMehler t g x := integral_add hf hg

/-- `stdGaussianMehler` commutes with scalar multiplication. -/
theorem stdGaussianMehler_const_mul (t c : ℝ) (f : E → ℝ) (x : E) :
    stdGaussianMehler t (fun z ↦ c * f z) x = c * stdGaussianMehler t f x := integral_const_mul c _
end Basic
end MultivariateMehler

/-! ### 1D Nelson hypercontractivity via Gross's differential inequality -/

section Hypercontractivity1D
private def rotInterp1D (θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, h (cos θ * x + sin θ * y) ∂gaussianReal 0 1
private lemma integrable_of_bdd_cont {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    Integrable g (gaussianReal 0 1) := Integrable.of_bound hg.aestronglyMeasurable M
  (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
private lemma integrable_rotInterp1D_arg {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) :
    Integrable (fun y ↦ h (cos θ * x + sin θ * y)) (gaussianReal 0 1) :=
  integrable_of_bdd_cont (hh.comp (by fun_prop)) fun _ ↦ hM _
private lemma le_rotInterp1D_of_le {h : ℝ → ℝ} {c M : ℝ} (hh : Continuous h) (hM : ∀ z, |h z| ≤ M)
    (hc : ∀ z, c ≤ h z) (θ x : ℝ) : c ≤ rotInterp1D θ h x :=
  (by simp : c = ∫ _y, c ∂gaussianReal 0 1).trans_le
    (integral_mono (integrable_const c) (integrable_rotInterp1D_arg hh hM θ x) fun _ ↦ hc _)
private lemma abs_rotInterp1D_le {h : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) :
    |rotInterp1D θ h x| ≤ M := by
  simpa [rotInterp1D, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := gaussianReal 0 1) (f := fun y ↦ h (cos θ * x + sin θ * y))
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)
private lemma abs_cos_pow_mul_rotInterp1D_le {h : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |h z| ≤ M) (k : ℕ)
    (θ x : ℝ) : |cos θ ^ k * rotInterp1D θ h x| ≤ M := by
  rw [abs_mul, abs_pow]; exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one θ))
    (abs_rotInterp1D_le hM θ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
private lemma rpow_le_max_rpow {ε M v e : ℝ} (hε : 0 < ε) (hlow : ε ≤ v) (hu : v ≤ M) :
    v ^ e ≤ max (ε ^ e) (M ^ e) := by
  rcases le_total 0 e with he | he
  · exact (Real.rpow_le_rpow (hε.trans_le hlow).le hu he).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hε hlow he).trans (le_max_left _ _)
private lemma abs_log_le_max_abs_log {ε M v : ℝ} (hε : 0 < ε) (hlow : ε ≤ v) (hu : v ≤ M) :
    |Real.log v| ≤ max |Real.log ε| |Real.log M| := abs_le.mpr
  ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (Real.log_le_log hε hlow)),
    (Real.log_le_log (hε.trans_le hlow) hu).trans ((le_abs_self _).trans (le_max_right _ _))⟩
private lemma continuous_rotInterp1D {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h) (hM : ∀ z, |h z| ≤ M)
    (θ : ℝ) : Continuous (rotInterp1D θ h) := continuous_of_dominated (bound := fun _ ↦ M)
  (fun _ ↦ (hh.comp (by fun_prop)).aestronglyMeasurable)
  (fun _ ↦ .of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _) (integrable_const M)
  (.of_forall fun _ ↦ hh.comp (by fun_prop))
private lemma hasDerivAt_rotInterp1D_x {h : ℝ → ℝ} {M M₁ : ℝ} (hh : ContDiff ℝ 1 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁) (θ x : ℝ) :
    HasDerivAt (fun u ↦ rotInterp1D θ h u) (cos θ * rotInterp1D θ (deriv h) x) x := by
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun u y ↦ h (cos θ * u + sin θ * y))
    (F' := fun u y ↦ deriv h (cos θ * u + sin θ * y) * cos θ) (x₀ := x) (bound := fun _ ↦ M₁)
    (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_rotInterp1D_arg hh.continuous hM θ x)
    (((hh.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const |>.aestronglyMeasurable)
    (.of_forall fun _ _ _ ↦ by rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (hM₁ _)
      (abs_cos_le_one θ) (abs_nonneg _) ((abs_nonneg _).trans (hM₁ 0))).trans_eq (mul_one _))
    (integrable_const M₁) (.of_forall fun y u _ ↦ (hh.differentiable one_ne_zero _).hasDerivAt.comp
      u (by simpa using ((hasDerivAt_id u).const_mul (cos θ)).add_const (sin θ * y)))).2)
    |>.congr_deriv ?_
  rw [rotInterp1D, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
private lemma hasDerivAt_rotInterp1D_theta {h : ℝ → ℝ} {M M₁ M₂ : ℝ} (hh : ContDiff ℝ 2 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂)
    (θ x : ℝ) : HasDerivAt (fun t ↦ rotInterp1D t h x) (-sin θ * x * rotInterp1D θ (deriv h) x +
      sin θ * cos θ * rotInterp1D θ (deriv (deriv h)) x) θ := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hhd1 : ContDiff ℝ 1 (deriv h) := hh.deriv' (n := 1)
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t y ↦ h (cos t * x + sin t * y))
    (F' := fun t y ↦ deriv h (cos t * x + sin t * y) * (-sin t * x + cos t * y))
    (x₀ := θ) (bound := fun y ↦ M₁ * (|x| + |y|)) (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_rotInterp1D_arg hh.continuous hM θ x)
    (((hh1.continuous_deriv le_rfl).comp (by fun_prop)).mul (by fun_prop) |>.aestronglyMeasurable)
    (.of_forall fun y t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hw : |-sin t * x + cos t * y| ≤ |x| + |y| := by
        calc |-sin t * x + cos t * y| ≤ |sin t| * |x| + |cos t| * |y| := by
              simpa [abs_mul, abs_neg] using abs_add_le (-sin t * x) (cos t * y)
          _ ≤ 1 * |x| + 1 * |y| := by gcongr; exacts [abs_sin_le_one t, abs_cos_le_one t]
          _ = |x| + |y| := by ring
      exact mul_le_mul (hM₁ _) hw (abs_nonneg _) ((abs_nonneg _).trans (hM₁ 0)))
    (((integrable_const |x|).add (integrable_abs_gaussianReal 0 1)).const_mul M₁)
    (.of_forall fun y t _ ↦ (hh1.differentiable one_ne_zero _).hasDerivAt.comp t
      (((hasDerivAt_cos t).mul_const x).add ((hasDerivAt_sin t).mul_const y)))).2).congr_deriv ?_
  have hint1 :=
    (integrable_rotInterp1D_arg (hh1.continuous_deriv le_rfl) hM₁ θ x).const_mul (-sin θ * x)
  have hint2 : Integrable (fun y ↦ cos θ * (y * deriv h (cos θ * x + sin θ * y)))
      (gaussianReal 0 1) := (((integrable_abs_gaussianReal 0 1).const_mul M₁).mono' (by fun_prop)
    (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]; exact
      mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _))).const_mul (cos θ)
  rw [show (fun y ↦ deriv h (cos θ * x + sin θ * y) * (-sin θ * x + cos θ * y)) =
      fun y ↦ (-sin θ * x) * deriv h (cos θ * x + sin θ * y) +
        cos θ * (y * deriv h (cos θ * x + sin θ * y)) from funext fun _ ↦ by ring,
    integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_mul_comp_affine_gaussianReal hhd1 hM₁ hM₂]; simp only [rotInterp1D]; ring
private lemma contDiff_two_rotInterp1D {f : ℝ → ℝ} {M M₁ M₂ : ℝ} (hf2 : ContDiff ℝ 2 f)
    (hM : ∀ z, |f z| ≤ M) (hM₁ : ∀ z, |deriv f z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv f) z| ≤ M₂)
    (θ : ℝ) : ContDiff ℝ 2 (rotInterp1D θ f) := by
  have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  have hfd1 : ContDiff ℝ 1 (deriv f) := hf2.deriv' (n := 1)
  have hd1 : deriv (rotInterp1D θ f) = fun x ↦ cos θ * rotInterp1D θ (deriv f) x :=
    funext fun x ↦ (hasDerivAt_rotInterp1D_x hf1 hM hM₁ θ x).deriv
  have hd2 : deriv (fun x ↦ cos θ * rotInterp1D θ (deriv f) x) =
      fun x ↦ cos θ ^ 2 * rotInterp1D θ (deriv (deriv f)) x := funext fun x ↦
    (((hasDerivAt_rotInterp1D_x hfd1 hM₁ hM₂ θ x).const_mul _).congr_deriv (by ring)).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_rotInterp1D_x hf1 hM hM₁ θ x).differentiableAt, by simp, ?_⟩
  rw [hd1, show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ ((hasDerivAt_rotInterp1D_x hfd1 hM₁ hM₂ θ x).const_mul _).differentiableAt,
    by simp, hd2 ▸ contDiff_zero.mpr
      (continuous_const.mul (continuous_rotInterp1D (hfd1.continuous_deriv le_rfl) hM₂ θ))⟩
private lemma integral_rpow_mul_log_sub_le_half_fisher {v : ℝ → ℝ} {ε M M₁ M₂ r : ℝ}
    (hv : ContDiff ℝ 2 v) (hε : 0 < ε) (hlow : ∀ x, ε ≤ v x) (hu : ∀ x, v x ≤ M)
    (hM₁ : ∀ x, |deriv v x| ≤ M₁) (hM₂ : ∀ x, |deriv (deriv v) x| ≤ M₂) (hr : 1 < r) :
    r * (∫ x, v x ^ r * Real.log (v x) ∂gaussianReal 0 1) -
        (∫ x, v x ^ r ∂gaussianReal 0 1) * Real.log (∫ x, v x ^ r ∂gaussianReal 0 1) ≤
      (1 / 2 : ℝ) * (r ^ 2 * ∫ x, v x ^ (r - 2) * deriv v x ^ 2 ∂gaussianReal 0 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hv_pos (x : ℝ) : 0 < v x := hε.trans_le (hlow x)
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have hvd1 : ContDiff ℝ 1 (deriv v) := hv.deriv' (n := 1); let h : ℝ → ℝ := fun x ↦ v x ^ r
  have hh2 : ContDiff ℝ 2 h := by
    rw [show h = fun x ↦ Real.exp (r * Real.log (v x)) from
      funext fun x ↦ (Real.rpow_def_of_pos (hv_pos x) r).trans (by rw [mul_comm])]
    exact (contDiff_const.mul (hv.log fun x ↦ (hv_pos x).ne')).exp
  have hhd1 (x : ℝ) : deriv h x = r * v x ^ (r - 1) * deriv v x :=
    (((hv1.differentiable one_ne_zero x).hasDerivAt.rpow_const
      (Or.inl (hv_pos x).ne')).congr_deriv (by ring)).deriv
  have hhd2 (x : ℝ) : deriv (deriv h) x =
      r * (r - 1) * v x ^ (r - 2) * deriv v x ^ 2 + r * v x ^ (r - 1) * deriv (deriv v) x := by
    rw [show deriv h = fun z ↦ r * (v z ^ (r - 1) * deriv v z) from
      funext fun z ↦ by rw [hhd1 z, mul_assoc]]
    have h1 : HasDerivAt (fun z ↦ v z ^ (r - 1)) ((r - 1) * v x ^ (r - 2) * deriv v x) x :=
      (((hv1.differentiable one_ne_zero x).hasDerivAt.rpow_const (Or.inl (hv_pos x).ne'))
        |>.congr_deriv (by rw [show r - 1 - 1 = r - 2 by ring]; ring))
    exact (((h1.mul (hvd1.differentiable one_ne_zero x).hasDerivAt).const_mul r)
      |>.congr_deriv (by ring)).deriv
  have hlow0 (x : ℝ) : (ε ^ (r / 2)) ^ 2 ≤ h x := by
    rw [← Real.rpow_natCast (ε ^ (r / 2)) 2, ← Real.rpow_mul hε.le,
      show r / 2 * (2 : ℕ) = r by push_cast; ring]; exact Real.rpow_le_rpow hε.le (hlow x) hr0.le
  have hM0 (x : ℝ) : |h x| ≤ M ^ r := (abs_of_pos (Real.rpow_pos_of_pos (hv_pos x) r)).trans_le
    (Real.rpow_le_rpow (hv_pos x).le (hu x) hr0.le)
  have hM_nn : 0 ≤ M := hε.le.trans ((hlow 0).trans (hu 0))
  have hrpow1 (x : ℝ) : |v x ^ (r - 1)| ≤ M ^ (r - 1) :=
    (abs_of_pos (Real.rpow_pos_of_pos (hv_pos x) _)).trans_le
      (Real.rpow_le_rpow (hv_pos x).le (hu x) (sub_nonneg.mpr hr.le))
  have hMh1 (x : ℝ) : |deriv h x| ≤ r * M ^ (r - 1) * M₁ := by
    rw [hhd1 x, abs_mul, abs_mul, abs_of_pos hr0]; exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hrpow1 x) hr0.le) (hM₁ x) (abs_nonneg _)
      (mul_nonneg hr0.le (Real.rpow_nonneg hM_nn _))
  have hMh2 (x : ℝ) : |deriv (deriv h) x| ≤
      r * (r - 1) * max (ε ^ (r - 2)) (M ^ (r - 2)) * M₁ ^ 2 + r * M ^ (r - 1) * M₂ := by
    rw [hhd2 x]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos (sub_pos.mpr hr),
        abs_of_pos (Real.rpow_pos_of_pos (hv_pos x) _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_max_rpow hε (hlow x) (hu x))
        (by positivity)) ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hM₁ x) 2))
        (sq_nonneg _)
        (mul_nonneg (by positivity) ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _)))
    · rw [abs_mul, abs_mul, abs_of_pos hr0]; exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hrpow1 x) hr0.le) (hM₂ x) (abs_nonneg _)
        (mul_nonneg hr0.le (Real.rpow_nonneg hM_nn _))
  have hlsi := entropy_le_half_integral_deriv_sq_div_gaussianReal hh2
    (Real.rpow_pos_of_pos hε _) hlow0 hM0 hMh1 hMh2
  have hlhs : (gaussianReal 0 1).entropy h =
      r * (∫ x, v x ^ r * Real.log (v x) ∂gaussianReal 0 1) -
        (∫ x, v x ^ r ∂gaussianReal 0 1) * Real.log (∫ x, v x ^ r ∂gaussianReal 0 1) := by
    simp_rw [Measure.entropy_def, h]; rw [← integral_const_mul]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Real.log_rpow (hv_pos x)]; ring)
  have hrhs : ∫ x, deriv h x ^ 2 / h x ∂gaussianReal 0 1 =
      r ^ 2 * ∫ x, v x ^ (r - 2) * deriv v x ^ 2 ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [h]
    rw [hhd1 x, mul_pow, mul_pow, ← Real.rpow_natCast (v x ^ (r - 1)) 2,
      ← Real.rpow_mul (hv_pos x).le, mul_div_right_comm, mul_div_assoc,
      ← Real.rpow_sub (hv_pos x), show (r - 1) * (2 : ℕ) - r = r - 2 by push_cast; ring, mul_assoc]
  rwa [hlhs, hrhs] at hlsi
private lemma integrable_mul_rotInterp1D_rpow_deriv {f : ℝ → ℝ} {ε M M₁ r θ : ℝ}
    (hf1 : ContDiff ℝ 1 f) (hε : 0 < ε) (hlow : ∀ z, ε ≤ f z) (hM : ∀ z, |f z| ≤ M)
    (hM₁ : ∀ z, |deriv f z| ≤ M₁) (hr : 1 < r) : Integrable (fun x ↦ x *
      (rotInterp1D θ f x ^ (r - 1) * (cos θ * rotInterp1D θ (deriv f) x))) (gaussianReal 0 1) := by
  have hv_pos (x : ℝ) : 0 < rotInterp1D θ f x :=
    hε.trans_le (le_rotInterp1D_of_le hf1.continuous hM hlow θ x)
  exact ((integrable_abs_gaussianReal 0 1).const_mul (M ^ (r - 1) * M₁)).mono'
    ((continuous_id.mul (((continuous_rotInterp1D hf1.continuous hM θ).rpow_const
      fun _ ↦ Or.inl (hv_pos _).ne').mul (continuous_const.mul
        (continuous_rotInterp1D (hf1.continuous_deriv le_rfl) hM₁ θ)))).aestronglyMeasurable)
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hv_pos x) _),
        mul_comm (M ^ (r - 1) * M₁)]; exact mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.rpow_le_rpow (hv_pos x).le ((le_abs_self _).trans (abs_rotInterp1D_le hM θ x))
          (sub_nonneg.mpr hr.le)) (by simpa using abs_cos_pow_mul_rotInterp1D_le hM₁ 1 θ x)
        (abs_nonneg _) (Real.rpow_nonneg ((abs_nonneg _).trans (hM 0)) _)) (abs_nonneg _))
private lemma integrable_rotInterp1D_rpow_secDeriv {f : ℝ → ℝ} {ε M M₂ r θ : ℝ} (hf : Continuous f)
    (hfd2 : Continuous (deriv (deriv f))) (hε : 0 < ε) (hlow : ∀ z, ε ≤ f z) (hM : ∀ z, |f z| ≤ M)
    (hM₂ : ∀ z, |deriv (deriv f) z| ≤ M₂) (hr : 1 < r) : Integrable (fun x ↦
      rotInterp1D θ f x ^ (r - 1) * (cos θ ^ 2 * rotInterp1D θ (deriv (deriv f)) x))
      (gaussianReal 0 1) := by
  have hv_pos (x : ℝ) : 0 < rotInterp1D θ f x := hε.trans_le (le_rotInterp1D_of_le hf hM hlow θ x)
  exact integrable_of_bdd_cont (((continuous_rotInterp1D hf hM θ).rpow_const
    fun _ ↦ Or.inl (hv_pos _).ne').mul (continuous_const.mul (continuous_rotInterp1D hfd2 hM₂ θ)))
    (M := M ^ (r - 1) * M₂) fun x ↦ by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hv_pos x) _)]; exact mul_le_mul
        (Real.rpow_le_rpow (hv_pos x).le ((le_abs_self _).trans (abs_rotInterp1D_le hM θ x))
          (sub_nonneg.mpr hr.le)) (abs_cos_pow_mul_rotInterp1D_le hM₂ 2 θ x) (abs_nonneg _)
        (Real.rpow_nonneg ((abs_nonneg _).trans (hM 0)) _)
private lemma integral_mehler_ibp_rpow {f : ℝ → ℝ} {ε M M₁ M₂ r θ : ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfd1 : ContDiff ℝ 1 (deriv f)) (hε : 0 < ε) (hlow : ∀ z, ε ≤ f z) (hM : ∀ z, |f z| ≤ M)
    (hM₁ : ∀ z, |deriv f z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv f) z| ≤ M₂) (hr : 1 < r) :
    ∫ x, x * (rotInterp1D θ f x ^ (r - 1) * (cos θ * rotInterp1D θ (deriv f) x)) ∂gaussianReal 0 1 =
      (r - 1) * (∫ x, rotInterp1D θ f x ^ (r - 2) * (cos θ * rotInterp1D θ (deriv f) x) ^ 2
        ∂gaussianReal 0 1) + ∫ x, rotInterp1D θ f x ^ (r - 1) *
          (cos θ ^ 2 * rotInterp1D θ (deriv (deriv f)) x) ∂gaussianReal 0 1 := by
  let v : ℝ → ℝ := rotInterp1D θ f; let v' : ℝ → ℝ := fun x ↦ cos θ * rotInterp1D θ (deriv f) x
  let v'' : ℝ → ℝ := fun x ↦ cos θ ^ 2 * rotInterp1D θ (deriv (deriv f)) x
  have hv_low (x : ℝ) : ε ≤ v x := le_rotInterp1D_of_le hf1.continuous hM hlow θ x
  have hv_pos (x : ℝ) : 0 < v x := hε.trans_le (hv_low x)
  have hv_le (x : ℝ) : v x ≤ M := (le_abs_self _).trans (abs_rotInterp1D_le hM θ x)
  let Ψ : ℝ → ℝ := fun x ↦ v x ^ (r - 1) * v' x
  have hΨ_deriv (x : ℝ) : HasDerivAt Ψ
      ((r - 1) * (v x ^ (r - 2) * v' x ^ 2) + v x ^ (r - 1) * v'' x) x := by
    have h1 : HasDerivAt (fun z ↦ v z ^ (r - 1)) ((r - 1) * v x ^ (r - 2) * v' x) x :=
      (((hasDerivAt_rotInterp1D_x hf1 hM hM₁ θ x).rpow_const (p := r - 1)
        (Or.inl (hv_pos x).ne')).congr_deriv (by rw [show r - 1 - 1 = r - 2 by ring]; ring))
    have hv'_d : HasDerivAt v' (v'' x) x := ((hasDerivAt_rotInterp1D_x hfd1 hM₁ hM₂ θ x).const_mul
      (cos θ)).congr_deriv (by dsimp [v'']; ring); exact (h1.mul hv'_d).congr_deriv (by ring)
  have hΨ_d_eq : deriv Ψ = fun x ↦ (r - 1) * (v x ^ (r - 2) * v' x ^ 2) + v x ^ (r - 1) * v'' x :=
    funext fun x ↦ (hΨ_deriv x).deriv
  have hint_grad : Integrable (fun x ↦ v x ^ (r - 2) * v' x ^ 2) (gaussianReal 0 1) :=
    integrable_of_bdd_cont (((continuous_rotInterp1D hf1.continuous hM θ).rpow_const
      fun _ ↦ Or.inl (hv_pos _).ne').mul ((continuous_const.mul
        (continuous_rotInterp1D (hf1.continuous_deriv le_rfl) hM₁ θ)).pow 2))
      (M := max (ε ^ (r - 2)) (M ^ (r - 2)) * M₁ ^ 2) fun x ↦ by
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hv_pos x).le _) (sq_nonneg _))]
      exact mul_le_mul (rpow_le_max_rpow hε (hv_low x) (hv_le x))
        ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [v', pow_one] using abs_cos_pow_mul_rotInterp1D_le hM₁ 1 θ x) 2))
        (sq_nonneg _) ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _))
  have hint_sec : Integrable (fun x ↦ v x ^ (r - 1) * v'' x) (gaussianReal 0 1) :=
    integrable_rotInterp1D_rpow_secDeriv hf1.continuous (hfd1.continuous_deriv le_rfl) hε hlow hM
      hM₂ hr (θ := θ)
  have hibp := integral_mul_eq_integral_deriv_gaussianReal Ψ (fun x ↦ (hΨ_deriv x).differentiableAt)
    (integrable_mul_rotInterp1D_rpow_deriv hf1 hε hlow hM hM₁ hr)
    (by rw [hΨ_d_eq]; exact (hint_grad.const_mul (r - 1)).add hint_sec)
  rwa [hΨ_d_eq, integral_add (hint_grad.const_mul (r - 1)) hint_sec, integral_const_mul] at hibp
private def grossTheta (s : ℝ) : ℝ := Real.arccos (Real.exp (-s))
private def grossP (p₀ s : ℝ) : ℝ := 1 + (p₀ - 1) * Real.exp (2 * s)
private lemma grossP_gt_one {p₀ : ℝ} (hp₀ : 1 < p₀) (s : ℝ) : 1 < grossP p₀ s := by
  dsimp [grossP]; linarith [mul_pos (sub_pos.mpr hp₀) (Real.exp_pos (2 * s))]
private lemma hasDerivAt_grossP (p₀ s : ℝ) : HasDerivAt (grossP p₀) (2 * (grossP p₀ s - 1)) s := by
  have he : HasDerivAt (fun w : ℝ ↦ Real.exp (2 * w)) (Real.exp (2 * s) * 2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).exp
  exact ((he.const_mul (p₀ - 1)).const_add 1).congr_deriv (by dsimp [grossP]; ring)
private lemma cos_grossTheta {s : ℝ} (hs : 0 ≤ s) : cos (grossTheta s) = Real.exp (-s) :=
  Real.cos_arccos (by linarith [Real.exp_pos (-s)]) (Real.exp_le_one_iff.mpr (by linarith))
private lemma sin_grossTheta {s : ℝ} : sin (grossTheta s) = √(1 - Real.exp (-2 * s)) := by
  rw [grossTheta, Real.sin_arccos, show Real.exp (-s) ^ 2 = Real.exp (-2 * s) by
    rw [sq, ← Real.exp_add]; congr 1; ring]
private lemma hasDerivAt_integral_rotInterp1D_rpow {f : ℝ → ℝ} {ε M M₁ M₂ p₀ s : ℝ}
    (hf2 : ContDiff ℝ 2 f) (hε : 0 < ε) (hlow : ∀ z, ε ≤ f z) (hM : ∀ z, |f z| ≤ M)
    (hM₁ : ∀ z, |deriv f z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv f) z| ≤ M₂) (hp₀ : 1 < p₀)
    (hs : 0 < s) : let u := fun r x ↦ rotInterp1D (grossTheta r) f x
    HasDerivAt (fun r ↦ ∫ x, u r x ^ grossP p₀ r ∂gaussianReal 0 1) (2 * (grossP p₀ s - 1) *
      (∫ x, u s x ^ grossP p₀ s * Real.log (u s x) ∂gaussianReal 0 1) - grossP p₀ s *
        (grossP p₀ s - 1) * ∫ x, u s x ^ (grossP p₀ s - 2) *
          (cos (grossTheta s) * rotInterp1D (grossTheta s) (deriv f) x) ^ 2
            ∂gaussianReal 0 1) s := by
  intro u; have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  have hfd1 : ContDiff ℝ 1 (deriv f) := hf2.deriv' (n := 1)
  have hp_pos (r : ℝ) : 0 < grossP p₀ r := zero_lt_one.trans (grossP_gt_one hp₀ r)
  have hu_low (r x : ℝ) : ε ≤ u r x := le_rotInterp1D_of_le hf2.continuous hM hlow (grossTheta r) x
  have hu_pos (r x : ℝ) : 0 < u r x := hε.trans_le (hu_low r x)
  have hu_le (r x : ℝ) : u r x ≤ M := (le_abs_self _).trans (abs_rotInterp1D_le hM (grossTheta r) x)
  have hu_cont_x (r : ℝ) : Continuous (u r) := continuous_rotInterp1D hf2.continuous hM _
  have hpow_le (r x : ℝ) {B : ℝ} (hB : grossP p₀ r ≤ B) : u r x ^ grossP p₀ r ≤ max 1 M ^ B :=
    (Real.rpow_le_rpow (hu_pos r x).le ((hu_le r x).trans (le_max_right 1 M)) (hp_pos r).le).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 M) hB)
  let du : ℝ → ℝ → ℝ := fun r x ↦ -cos (grossTheta r) * x * rotInterp1D (grossTheta r) (deriv f) x +
    cos (grossTheta r) ^ 2 * rotInterp1D (grossTheta r) (deriv (deriv f)) x
  have hdu_deriv {r : ℝ} (hr : 0 < r) (x : ℝ) : HasDerivAt (fun w ↦ u w x) (du r x) r := by
    have hθ_d : HasDerivAt grossTheta (Real.exp (-r) / √(1 - Real.exp (-2 * r))) r := by
      have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-r)) r := by
        simpa using (hasDerivAt_id r).neg.exp
      refine ((Real.hasDerivAt_arccos (by linarith [Real.exp_pos (-r)])
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)).ne).comp r h1).congr_deriv ?_
      rw [sq, ← Real.exp_add, show -r + -r = -2 * r by ring]; ring
    refine ((hasDerivAt_rotInterp1D_theta hf2 hM hM₁ hM₂ (grossTheta r) x).comp r hθ_d)
      |>.congr_deriv ?_
    have hmul : √(1 - Real.exp (-2 * r)) / √(1 - Real.exp (-2 * r)) = 1 :=
      div_self (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))).ne'
    rw [sin_grossTheta, cos_grossTheta hr.le]; dsimp [du]; rw [cos_grossTheta hr.le]
    linear_combination (-x * rotInterp1D (grossTheta r) (deriv f) x * Real.exp (-r) +
      Real.exp (-r) ^ 2 * rotInterp1D (grossTheta r) (deriv (deriv f)) x) * hmul
  have hdu_bdd (r x : ℝ) : |du r x| ≤ M₁ * |x| + M₂ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_cos_pow_mul_rotInterp1D_le hM₂ 2 _ x))
    rw [show -cos (grossTheta r) * x * rotInterp1D (grossTheta r) (deriv f) x =
      -(cos (grossTheta r) * rotInterp1D (grossTheta r) (deriv f) x) * x by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right
      (by simpa [pow_one] using abs_cos_pow_mul_rotInterp1D_le hM₁ 1 (grossTheta r) x)
      (abs_nonneg x)
  let B : ℝ := grossP p₀ (s + 1); let Llog : ℝ := max |Real.log ε| |Real.log M|
  let F' : ℝ → ℝ → ℝ := fun r x ↦ 2 * (grossP p₀ r - 1) * (u r x ^ grossP p₀ r * Real.log (u r x)) +
    grossP p₀ r * u r x ^ (grossP p₀ r - 1) * du r x
  have hF'_cont : Continuous (F' s) :=
    (continuous_const.mul (((hu_cont_x s).rpow_const fun _ ↦ Or.inl (hu_pos s _).ne').mul
      ((hu_cont_x s).log fun _ ↦ (hu_pos s _).ne'))).add
      ((continuous_const.mul ((hu_cont_x s).rpow_const fun _ ↦ Or.inl (hu_pos s _).ne')).mul
        (((continuous_const.mul continuous_id).mul
          (continuous_rotInterp1D (hf1.continuous_deriv le_rfl) hM₁ (grossTheta s))).add
          (continuous_const.mul
            (continuous_rotInterp1D (hfd1.continuous_deriv le_rfl) hM₂ (grossTheta s)))))
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun r x ↦ u r x ^ grossP p₀ r) (F' := F') (x₀ := s)
    (bound := fun x ↦ 2 * B * (max 1 M ^ B * Llog) + B * max 1 M ^ B * (M₁ * |x| + M₂))
    (s := Ioo (s / 2) (s + 1)) (Ioo_mem_nhds (half_lt_self hs) (lt_add_one s))
    (.of_forall fun r ↦
      ((hu_cont_x r).rpow_const fun _ ↦ Or.inl (hu_pos r _).ne').aestronglyMeasurable)
    (integrable_of_bdd_cont ((hu_cont_x s).rpow_const fun _ ↦ Or.inl (hu_pos s _).ne') fun x ↦
      (abs_of_pos (Real.rpow_pos_of_pos (hu_pos s x) _)).trans_le (hpow_le s x le_rfl))
    hF'_cont.aestronglyMeasurable (.of_forall fun x r hr ↦ by
      have hpr_le : grossP p₀ r ≤ B := by
        dsimp [B, grossP]
        nlinarith [sub_pos.mpr hp₀, Real.exp_le_exp.mpr (by linarith [hr.2] : 2 * r ≤ 2 * (s + 1))]
      have hpow1 : u r x ^ (grossP p₀ r - 1) ≤ max 1 M ^ B :=
        (Real.rpow_le_rpow (hu_pos r x).le ((hu_le r x).trans (le_max_right 1 M))
          (sub_nonneg.mpr (grossP_gt_one hp₀ r).le)).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 M) (by linarith))
      rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (sub_pos.mpr (grossP_gt_one hp₀ r)),
          abs_of_pos (Real.rpow_pos_of_pos (hu_pos r x) _)]
        exact mul_le_mul (by linarith) (mul_le_mul (hpow_le r x hpr_le)
          (abs_log_le_max_abs_log hε (hu_low r x) (hu_le r x)) (abs_nonneg _)
          (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 M)) _))
          (mul_nonneg (Real.rpow_nonneg (hu_pos r x).le _) (abs_nonneg _))
          (mul_nonneg zero_le_two (hp_pos (s + 1)).le)
      · rw [abs_mul, abs_mul, abs_of_pos (hp_pos r),
          abs_of_pos (Real.rpow_pos_of_pos (hu_pos r x) _)]
        exact mul_le_mul (mul_le_mul hpr_le hpow1 (Real.rpow_nonneg (hu_pos r x).le _)
          (hp_pos (s + 1)).le) (hdu_bdd r x) (abs_nonneg _) (mul_nonneg (hp_pos (s + 1)).le
            (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 M)) _)))
    ((integrable_const _).add (((integrable_abs_gaussianReal 0 1).const_mul M₁
      |>.add (integrable_const M₂)).const_mul _)) (.of_forall fun x r hr ↦ by
      rw [show (fun w ↦ u w x ^ grossP p₀ w) = fun w ↦ exp (grossP p₀ w * Real.log (u w x)) from
        funext fun w ↦ (Real.rpow_def_of_pos (hu_pos w x) _).trans (by rw [mul_comm])]
      refine (((hasDerivAt_grossP p₀ r).mul
        ((hdu_deriv (lt_trans (half_pos hs) hr.1) x).log (hu_pos r x).ne')).exp).congr_deriv ?_
      have hexp : Real.exp (grossP p₀ r * Real.log (u r x)) = u r x ^ grossP p₀ r := by
        rw [mul_comm, ← Real.rpow_def_of_pos (hu_pos r x)]
      have hsub : u r x ^ grossP p₀ r / u r x = u r x ^ (grossP p₀ r - 1) := by
        rw [Real.rpow_sub (hu_pos r x), Real.rpow_one]
      dsimp [F']; rw [hexp, ← hsub]; field_simp [(hu_pos r x).ne'])).2).congr_deriv ?_
  let v' : ℝ → ℝ := fun x ↦ cos (grossTheta s) * rotInterp1D (grossTheta s) (deriv f) x
  let v'' : ℝ → ℝ := fun x ↦ cos (grossTheta s) ^ 2 * rotInterp1D (grossTheta s) (deriv (deriv f)) x
  have hp_le : grossP p₀ s ≤ B := by
    dsimp [B, grossP]; nlinarith [sub_pos.mpr hp₀,
      Real.exp_le_exp.mpr (by linarith : 2 * s ≤ 2 * (s + 1))]
  have h1 : Integrable (fun x ↦ 2 * (grossP p₀ s - 1) *
      (u s x ^ grossP p₀ s * Real.log (u s x))) (gaussianReal 0 1) :=
    (integrable_of_bdd_cont (g := fun x ↦ u s x ^ grossP p₀ s * Real.log (u s x))
      (((hu_cont_x s).rpow_const fun _ ↦ Or.inl (hu_pos s _).ne').mul
        ((hu_cont_x s).log fun _ ↦ (hu_pos s _).ne')) (M := max 1 M ^ B * Llog) fun x ↦ by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hu_pos s x) _)]
      exact mul_le_mul (hpow_le s x hp_le) (abs_log_le_max_abs_log hε (hu_low s x) (hu_le s x))
        (abs_nonneg _) (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 M)) _)).const_mul _
  have h2 : Integrable (fun x ↦ grossP p₀ s * (u s x ^ (grossP p₀ s - 1) * v'' x))
      (gaussianReal 0 1) := (integrable_rotInterp1D_rpow_secDeriv hf1.continuous
    (hfd1.continuous_deriv le_rfl) hε hlow hM hM₂ (grossP_gt_one hp₀ s)
    (θ := grossTheta s)).const_mul (grossP p₀ s)
  have h3 : Integrable (fun x ↦ grossP p₀ s * (x * (u s x ^ (grossP p₀ s - 1) * v' x)))
      (gaussianReal 0 1) := (integrable_mul_rotInterp1D_rpow_deriv hf1 hε hlow hM hM₁
    (grossP_gt_one hp₀ s) (θ := grossTheta s)).const_mul (grossP p₀ s)
  have hibp := integral_mehler_ibp_rpow hf1 hfd1 hε hlow hM hM₁ hM₂ (grossP_gt_one hp₀ s)
    (θ := grossTheta s)
  have h23 : Integrable (fun x ↦ grossP p₀ s * (u s x ^ (grossP p₀ s - 1) * v'' x) -
      grossP p₀ s * (x * (u s x ^ (grossP p₀ s - 1) * v' x))) (gaussianReal 0 1) := h2.sub h3
  have hF'_eq (x : ℝ) : F' s x = 2 * (grossP p₀ s - 1) * (u s x ^ grossP p₀ s * Real.log (u s x)) +
      (grossP p₀ s * (u s x ^ (grossP p₀ s - 1) * v'' x) -
        grossP p₀ s * (x * (u s x ^ (grossP p₀ s - 1) * v' x))) := by dsimp [F', du, v', v'']; ring
  simp_rw [hF'_eq]; rw [integral_add h1 h23, integral_sub h2 h3, integral_const_mul,
    integral_const_mul, integral_const_mul]; dsimp [u, v', v''] at hibp ⊢; rw [hibp]; ring
private lemma hypercontractivity_mehler_smooth_curve {f : ℝ → ℝ} {ε M M₁ M₂ p₀ t : ℝ}
    (hf2 : ContDiff ℝ 2 f) (hε : 0 < ε) (hlow : ∀ z, ε ≤ f z) (hM : ∀ z, |f z| ≤ M)
    (hM₁ : ∀ z, |deriv f z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv f) z| ≤ M₂) (hp₀ : 1 < p₀)
    (ht : 0 ≤ t) : (∫ x, mehler t f x ^ (1 + (p₀ - 1) * Real.exp (2 * t)) ∂gaussianReal 0 1) ^
      (1 / (1 + (p₀ - 1) * Real.exp (2 * t))) ≤ (∫ x, f x ^ p₀ ∂gaussianReal 0 1) ^ (1 / p₀) := by
  have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  have hfd1 : ContDiff ℝ 1 (deriv f) := hf2.deriv' (n := 1)
  let u : ℝ → ℝ → ℝ := fun s x ↦ rotInterp1D (grossTheta s) f x
  let I : ℝ → ℝ := fun s ↦ ∫ x, u s x ^ grossP p₀ s ∂gaussianReal 0 1
  let Φ : ℝ → ℝ := fun s ↦ Real.log (I s) / grossP p₀ s
  have hp_pos (s : ℝ) : 0 < grossP p₀ s := zero_lt_one.trans (grossP_gt_one hp₀ s)
  have hmehler_eq (s : ℝ) (hs : 0 ≤ s) (x : ℝ) : mehler s f x = u s x := by
    rw [mehler_def]; dsimp [u, rotInterp1D]; rw [cos_grossTheta hs, sin_grossTheta]
  have hu_low (s x : ℝ) : ε ≤ u s x := le_rotInterp1D_of_le hf2.continuous hM hlow (grossTheta s) x
  have hu_pos (s x : ℝ) : 0 < u s x := hε.trans_le (hu_low s x)
  have hu_le (s x : ℝ) : u s x ≤ M := (le_abs_self _).trans (abs_rotInterp1D_le hM (grossTheta s) x)
  have hu_cont_x (s : ℝ) : Continuous (u s) := continuous_rotInterp1D hf2.continuous hM _
  have hu_cont_s (x : ℝ) : Continuous (fun s ↦ u s x) := (continuous_iff_continuousAt.mpr fun α ↦
    (hasDerivAt_rotInterp1D_theta hf2 hM hM₁ hM₂ α x).continuousAt).comp
      (Real.continuous_arccos.comp (Real.continuous_exp.comp continuous_neg))
  have hpow_le (s x : ℝ) {B : ℝ} (hB : grossP p₀ s ≤ B) : u s x ^ grossP p₀ s ≤ max 1 M ^ B :=
    (Real.rpow_le_rpow (hu_pos s x).le ((hu_le s x).trans (le_max_right 1 M)) (hp_pos s).le).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 M) hB)
  have hI_pos (s : ℝ) : 0 < I s := (Real.rpow_pos_of_pos hε (grossP p₀ s)).trans_le
    ((by simp : ε ^ grossP p₀ s = ∫ _x, ε ^ grossP p₀ s ∂gaussianReal 0 1).trans_le (integral_mono
      (integrable_const _) (integrable_of_bdd_cont
        ((hu_cont_x s).rpow_const fun _ ↦ Or.inl (hu_pos s _).ne')
        fun x ↦ (abs_of_pos (Real.rpow_pos_of_pos (hu_pos s x) _)).trans_le (hpow_le s x le_rfl))
      fun x ↦ Real.rpow_le_rpow hε.le (hu_low s x) (hp_pos s).le))
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun s₀ ↦ by
    let B : ℝ := grossP p₀ (s₀ + 1); exact continuousAt_of_dominated (μ := gaussianReal 0 1)
      (bound := fun _ ↦ max 1 M ^ B) (Eventually.of_forall fun s ↦
        ((hu_cont_x s).rpow_const fun _ ↦ Or.inl (hu_pos s _).ne').aestronglyMeasurable)
      (by filter_upwards [Ioo_mem_nhds (sub_one_lt s₀) (lt_add_one s₀)] with s hs
          exact .of_forall fun x ↦ (Real.norm_eq_abs _ ▸
            (abs_of_pos (Real.rpow_pos_of_pos (hu_pos s x) _)).trans_le (hpow_le s x (by
              dsimp [B, grossP]; nlinarith [sub_pos.mpr hp₀,
                Real.exp_le_exp.mpr (by linarith [hs.2] : 2 * s ≤ 2 * (s₀ + 1))]))))
      (integrable_const _) (.of_forall fun x ↦ (hu_cont_s x).continuousAt.rpow
        (hasDerivAt_grossP p₀ s₀).continuousAt (Or.inl (hu_pos s₀ x).ne'))
  have hΦ_cont : Continuous Φ := (hI_cont.log fun s ↦ (hI_pos s).ne').div
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_grossP p₀ s).continuousAt)
    fun s ↦ (hp_pos s).ne'
  have hΦ_deriv_nonpos {s : ℝ} (hs : 0 < s) : DifferentiableAt ℝ Φ s ∧ deriv Φ s ≤ 0 := by
    have hI_deriv := hasDerivAt_integral_rotInterp1D_rpow hf2 hε hlow hM hM₁ hM₂ hp₀ hs
    let v' : ℝ → ℝ := fun x ↦ cos (grossTheta s) * rotInterp1D (grossTheta s) (deriv f) x
    have hv'_eq : deriv (u s) = v' :=
      funext fun x ↦ (hasDerivAt_rotInterp1D_x hf1 hM hM₁ (grossTheta s) x).deriv
    have hv''_eq : deriv (deriv (u s)) =
        fun x ↦ cos (grossTheta s) ^ 2 * rotInterp1D (grossTheta s) (deriv (deriv f)) x := by
      rw [hv'_eq]; exact funext fun x ↦
        (((hasDerivAt_rotInterp1D_x hfd1 hM₁ hM₂ (grossTheta s) x).const_mul _).congr_deriv
          (by ring)).deriv
    have hfish := integral_rpow_mul_log_sub_le_half_fisher
      (contDiff_two_rotInterp1D hf2 hM hM₁ hM₂ (grossTheta s)) hε (hu_low s) (hu_le s)
      (fun x ↦ by rw [hv'_eq]; simpa [v', pow_one] using
        abs_cos_pow_mul_rotInterp1D_le hM₁ 1 (grossTheta s) x)
      (fun x ↦ by rw [hv''_eq]; exact abs_cos_pow_mul_rotInterp1D_le hM₂ 2 (grossTheta s) x)
      (grossP_gt_one hp₀ s)
    rw [hv'_eq] at hfish; let I' : ℝ := 2 * (grossP p₀ s - 1) *
      (∫ x, u s x ^ grossP p₀ s * Real.log (u s x) ∂gaussianReal 0 1) -
      grossP p₀ s * (grossP p₀ s - 1) * ∫ x, u s x ^ (grossP p₀ s - 2) * v' x ^ 2 ∂gaussianReal 0 1
    have hΦ_d : HasDerivAt Φ ((I' / I s * grossP p₀ s -
        Real.log (I s) * (2 * (grossP p₀ s - 1))) / grossP p₀ s ^ 2) s :=
      (hI_deriv.log (hI_pos s).ne').div (hasDerivAt_grossP p₀ s) (hp_pos s).ne'
    refine ⟨hΦ_d.differentiableAt, ?_⟩; rw [hΦ_d.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rw [show I' / I s * grossP p₀ s - Real.log (I s) * (2 * (grossP p₀ s - 1)) =
        (2 * (grossP p₀ s - 1) * (grossP p₀ s *
          (∫ x, u s x ^ grossP p₀ s * Real.log (u s x) ∂gaussianReal 0 1) - I s * Real.log (I s) -
          (1 / 2 : ℝ) * (grossP p₀ s ^ 2 *
            ∫ x, u s x ^ (grossP p₀ s - 2) * v' x ^ 2 ∂gaussianReal 0 1))) / I s by
      dsimp [I']; field_simp [(hI_pos s).ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by linarith [grossP_gt_one hp₀ s]) (by dsimp [I] at *; linarith)) (hI_pos s).le
  have hexp_le := Real.exp_le_exp.mpr (antitoneOn_of_deriv_nonpos (convex_Ici 0)
    hΦ_cont.continuousOn
    (fun s hs ↦ by rw [interior_Ici] at hs; exact (hΦ_deriv_nonpos hs).1.differentiableWithinAt)
    (fun s hs ↦ (hΦ_deriv_nonpos (by rwa [interior_Ici] at hs)).2) (mem_Ici.mpr le_rfl) ht ht)
  have hΦ_exp (r : ℝ) : Real.exp (Φ r) = (I r) ^ (1 / grossP p₀ r) := by
    dsimp [Φ]; rw [Real.rpow_def_of_pos (hI_pos r)]; congr 1; ring
  rw [hΦ_exp t, hΦ_exp 0, show I t = ∫ x, mehler t f x ^ grossP p₀ t ∂gaussianReal 0 1 from
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hmehler_eq t ht x]),
    show I 0 = ∫ x, f x ^ p₀ ∂gaussianReal 0 1 by
      dsimp [I, grossP]; simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← hmehler_eq 0 le_rfl x, mehler_zero]),
    show grossP p₀ 0 = p₀ by dsimp [grossP]; simp] at hexp_le; exact hexp_le
private lemma rpow_integral_rpow_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg_nn : ∀ x, 0 ≤ g x) (hga : Integrable (fun x ↦ g x ^ a) μ)
    (hgb : Integrable (fun x ↦ g x ^ b) μ) :
    (∫ x, g x ^ a ∂μ) ^ (1 / a) ≤ (∫ x, g x ^ b ∂μ) ^ (1 / b) := by
  have hb : 0 < b := ha.trans_le hab
  have hcomp : ((fun y : ℝ ↦ y ^ (b / a)) ∘ fun x ↦ g x ^ a) = fun x ↦ g x ^ b := funext fun x ↦ by
    simp only [Function.comp_apply, ← Real.rpow_mul (hg_nn x)]; congr 1; field_simp [ha.ne']
  have hj := (convexOn_rpow ((one_le_div ha).mpr hab)).map_integral_le
    (Continuous.continuousOn (Real.continuous_rpow_const (by positivity))) isClosed_Ici
    (.of_forall fun x ↦ Real.rpow_nonneg (hg_nn x) a) hga (hcomp ▸ hgb)
  rw [show (fun x ↦ (g x ^ a) ^ (b / a)) = fun x ↦ g x ^ b from hcomp] at hj
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun x ↦
    Real.rpow_nonneg (hg_nn x) a) _) hj (by positivity : (0 : ℝ) ≤ 1 / b)
  rwa [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn x) a),
    show b / a * (1 / b) = 1 / a by field_simp [ha.ne', hb.ne']] at h1
private lemma continuous_mehler_of_bdd {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g) (hC : ∀ z, |g z| ≤ C)
    (t : ℝ) : Continuous (mehler t g) := by
  rw [show mehler t g = fun x ↦ ∫ y, g (Real.exp (-t) * x +
    Real.sqrt (1 - Real.exp (-2 * t)) * y) ∂gaussianReal 0 1 from funext (mehler_def t g)]
  exact continuous_of_dominated (bound := fun _ ↦ C)
    (fun _ ↦ (hg.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hC _) (integrable_const C)
    (.of_forall fun _ ↦ hg.comp (by fun_prop))
private lemma exists_smooth_approx_seq {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    (hM : ∀ x, f x ≤ M) : ∃ g : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 2 (g n)) ∧
      (∀ n, ∃ ε > 0, ∀ x, ε ≤ g n x) ∧ (∀ n x, 0 ≤ g n x ∧ g n x ≤ M + 1) ∧
      (∀ n, ∃ M₁ M₂, (∀ x, |deriv (g n) x| ≤ M₁) ∧ (∀ x, |deriv (deriv (g n)) x| ≤ M₂)) ∧
      (∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ_le (n : ℕ) : δ n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦ ⟨δ n / 2, δ n, half_pos (hδ_pos n),
    half_lt_self (hδ_pos n)⟩
  let f_cut : ℕ → ℝ → ℝ := fun n x ↦ χ (δ n * x) * f x
  have hf_cut_cont (n : ℕ) : Continuous (f_cut n) :=
    (χ.continuous.comp (continuous_const.mul continuous_id)).mul hf
  let conv_n : ℕ → ℝ → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] (f_cut n)
  have hconv_hi (n : ℕ) : ConvolutionExists ((ρ n).normed volume) (f_cut n) (lsmul ℝ ℝ) volume :=
    (ρ n).hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      (ρ n).integrable_normed.locallyIntegrable (hf_cut_cont n)
  have hconv_bdd (n : ℕ) (x : ℝ) : 0 ≤ conv_n n x ∧ conv_n n x ≤ M :=
    ⟨le_convolution_lsmul_of_forall_le (ρ n).support_normed_eq.subset (ρ n).nonneg_normed
      (ρ n).integral_normed (hconv_hi n x) fun y _ ↦ mul_nonneg (χ.nonneg' _) (hnn y),
    convolution_lsmul_le_of_forall_le (ρ n).support_normed_eq.subset (ρ n).nonneg_normed
      (ρ n).integral_normed (hconv_hi n x) fun y _ ↦
        (mul_le_mul χ.le_one (hM y) (hnn y) zero_le_one).trans_eq (one_mul M)⟩
  have hconv_smooth (n : ℕ) : ContDiff ℝ ∞ (conv_n n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      (hf_cut_cont n).locallyIntegrable
  let g : ℕ → ℝ → ℝ := fun n x ↦ δ n + conv_n n x
  refine ⟨g, fun n ↦ contDiff_const.add ((hconv_smooth n).of_le (by simp)),
    fun n ↦ ⟨δ n, hδ_pos n, fun x ↦ by dsimp [g]; linarith [(hconv_bdd n x).1]⟩,
    fun n x ↦ ⟨by dsimp [g]; linarith [hδ_pos n, (hconv_bdd n x).1],
      by dsimp [g]; linarith [hδ_le n, (hconv_bdd n x).2]⟩, fun n ↦ ?_, fun x ↦ ?_⟩
  · have hcs : HasCompactSupport (conv_n n) := (ρ n).hasCompactSupport_normed.convolution
      (lsmul ℝ ℝ) ((χ.hasCompactSupport.comp_smul (hδ_pos n).ne').mul_right)
    have hd_eq : deriv (g n) = deriv (conv_n n) := funext fun _ ↦ deriv_const_add (δ n)
    obtain ⟨M₁, hM₁⟩ := hcs.deriv.exists_bound_of_continuous
      ((hconv_smooth n).continuous_deriv (by simp))
    obtain ⟨M₂, hM₂⟩ := hcs.deriv.deriv.exists_bound_of_continuous
      (((hconv_smooth n).deriv' (n := ∞)).continuous_deriv (by simp))
    exact ⟨M₁, M₂, fun z ↦ by rw [hd_eq]; simpa [Real.norm_eq_abs] using hM₁ z,
      fun z ↦ by rw [hd_eq]; simpa [Real.norm_eq_abs] using hM₂ z⟩
  · have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      simpa [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hconv_tend : Tendsto (fun n ↦ conv_n n x) atTop (𝓝 (f x)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨r, hr_pos, hr_cont⟩ := continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
      have h1 : Tendsto (fun n ↦ δ n * (|x| + 1)) atTop (𝓝 0) := by
        simpa using hδ_tend.mul_const (|x| + 1)
      filter_upwards [h1.eventually (gt_mem_nhds one_pos),
        hδ_tend.eventually (gt_mem_nhds (lt_min hr_pos one_pos))] with n hn1 hn2
      have hχ_one {y : ℝ} (hy : |y| ≤ |x| + 1) : χ (δ n * y) = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (hδ_pos n)]
        exact (mul_le_mul_of_nonneg_left hy (hδ_pos n).le).trans hn1.le)
      have hfx : f_cut n x = f x := by
        dsimp [f_cut]; rw [hχ_one (le_add_of_nonneg_right zero_le_one), one_mul]
      refine (hfx ▸ (ρ n).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := ε / 2)
        (hf_cut_cont n).aestronglyMeasurable fun y hy ↦ le_of_lt ?_).trans_lt (half_lt_self hε)
      have hyx : dist y x < δ n := Metric.mem_ball.mp hy
      have hd : |y - x| < 1 := (Real.dist_eq y x ▸ hyx).trans (hn2.trans_le (min_le_right r 1))
      rw [show f_cut n y = f y by dsimp [f_cut]; rw [hχ_one ((by ring_nf : |y| = |(y - x) + x|)
        |>.trans_le ((abs_add_le _ _).trans (by linarith))), one_mul], hfx]
      exact hr_cont (hyx.trans (hn2.trans_le (min_le_left r 1)))
    simpa [g] using hδ_tend.add hconv_tend
private lemma hypercontractivity_mehler_bdd_cont_nonneg {f : ℝ → ℝ} {M p q t : ℝ}
    (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) (hp : 1 < p) (hpq : p ≤ q)
    (ht : 0 ≤ t) (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1))) :
    (∫ x, mehler t f x ^ q ∂gaussianReal 0 1) ^ (1 / q) ≤
      (∫ x, f x ^ p ∂gaussianReal 0 1) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := hp0.trans_le hpq
  have hq_le : q ≤ 1 + (p - 1) * Real.exp (2 * t) := by
    have hsq := pow_le_pow_left₀ (Real.exp_pos (-t)).le hcond 2
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr (hp.le.trans hpq))),
      sq, ← Real.exp_add, show -t + -t = -(2 * t) by ring] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq (sub_pos.mpr (hp.trans_le hpq)).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr (hp.trans_le hpq)).ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (2 * t)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul2; linarith
  obtain ⟨g, hg_c2, hg_low, hg_bdd, hg_derivs, hg_tend⟩ := exists_smooth_approx_seq hf hnn hM
  have hg_abs (n : ℕ) (z : ℝ) : |g n z| ≤ M + 1 :=
    (abs_of_nonneg (hg_bdd n z).1).trans_le (hg_bdd n z).2
  have hmnn (n : ℕ) (x : ℝ) : 0 ≤ mehler t (g n) x := mehler_nonneg t (fun z ↦ (hg_bdd n z).1) x
  have hmbdd (n : ℕ) (x : ℝ) : |mehler t (g n) x| ≤ M + 1 := by
    simpa only [Real.norm_eq_abs] using norm_mehler_le t (f := g n) (C := M + 1)
      (fun z ↦ by rw [Real.norm_eq_abs]; exact hg_abs n z) x
  have hg_step (n : ℕ) : (∫ x, mehler t (g n) x ^ q ∂gaussianReal 0 1) ^ (1 / q) ≤
      (∫ x, g n x ^ p ∂gaussianReal 0 1) ^ (1 / p) := by
    obtain ⟨ε, hε, hlow⟩ := hg_low n; obtain ⟨M₁, M₂, hM₁, hM₂⟩ := hg_derivs n
    have hmcont : Continuous (mehler t (g n)) :=
      continuous_mehler_of_bdd (hg_c2 n).continuous (hg_abs n) t
    have hmq_int (r : ℝ) (hr : 0 < r) :
        Integrable (fun x ↦ mehler t (g n) x ^ r) (gaussianReal 0 1) :=
      integrable_of_bdd_cont (hmcont.rpow_const fun _ ↦ Or.inr hr.le) (M := (M + 1) ^ r) fun x ↦
        (abs_of_nonneg (Real.rpow_nonneg (hmnn n x) _)).trans_le
          (Real.rpow_le_rpow (hmnn n x) ((le_abs_self _).trans (hmbdd n x)) hr.le)
    exact (rpow_integral_rpow_le_of_le hq0 hq_le (hmnn n) (hmq_int q hq0)
      (hmq_int _ (hq0.trans_le hq_le))).trans
      (hypercontractivity_mehler_smooth_curve (hg_c2 n) hε hlow (hg_abs n) hM₁ hM₂ hp ht)
  have hmg_tend (x : ℝ) : Tendsto (fun n ↦ mehler t (g n) x) atTop (𝓝 (mehler t f x)) := by
    simp_rw [mehler_def]; exact tendsto_integral_of_dominated_convergence (fun _ ↦ M + 1)
      (fun n ↦ ((hg_c2 n).continuous.comp (by fun_prop)).aestronglyMeasurable)
      (integrable_const (M + 1)) (fun n ↦ .of_forall fun _ ↦ by
        simpa [Real.norm_eq_abs] using hg_abs n _) (.of_forall fun _ ↦ hg_tend _)
  have htend_rpow {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hu_cont : ∀ n, Continuous (u n))
      (hu_nn : ∀ n x, 0 ≤ u n x) (hu_le : ∀ n x, u n x ≤ M + 1)
      (hut : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
      Tendsto (fun n ↦ (∫ x, u n x ^ r ∂gaussianReal 0 1) ^ (1 / r)) atTop
        (𝓝 ((∫ x, v x ^ r ∂gaussianReal 0 1) ^ (1 / r))) :=
    (Real.continuous_rpow_const (one_div_nonneg.mpr hr.le)).continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence (fun _ ↦ (M + 1) ^ r)
        (fun n ↦ ((hu_cont n).rpow_const fun _ ↦ Or.inr hr.le).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hu_nn n x) _)]
          exact Real.rpow_le_rpow (hu_nn n x) (hu_le n x) hr.le)
        (.of_forall fun x ↦ (Real.continuous_rpow_const hr.le).continuousAt.tendsto.comp (hut x)))
  exact le_of_tendsto_of_tendsto' (htend_rpow hq0
    (fun n ↦ continuous_mehler_of_bdd (hg_c2 n).continuous (hg_abs n) t) hmnn
      (fun n x ↦ (le_abs_self _).trans (hmbdd n x)) hmg_tend)
    (htend_rpow hp0 (fun n ↦ (hg_c2 n).continuous) (fun n x ↦ (hg_bdd n x).1)
      (fun n x ↦ (hg_bdd n x).2) hg_tend) hg_step
end Hypercontractivity1D

/-! ### Tensorization via Minkowski's integral inequality and multivariate hypercontractivity -/

section MultivariateHypercontractivity
private lemma ofReal_integral_rpow_eq_lintegral {u : ℝ → ℝ} {M r : ℝ} (hr : 0 < r)
    (hu_cont : Continuous u) (hu_nn : ∀ z, 0 ≤ u z) (hu_le : ∀ z, u z ≤ M) :
    ENNReal.ofReal ((∫ z, u z ^ r ∂gaussianReal 0 1) ^ (1 / r)) =
      (∫⁻ z, ENNReal.ofReal (u z) ^ r ∂gaussianReal 0 1) ^ (1 / r) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun z ↦ Real.rpow_nonneg (hu_nn z) _)
    (by positivity)]; congr 1; rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_of_bdd_cont (hu_cont.rpow_const fun _ ↦ Or.inr hr.le) (M := M ^ r) fun z ↦
      (abs_of_nonneg (Real.rpow_nonneg (hu_nn z) _)).trans_le
        (Real.rpow_le_rpow (hu_nn z) (hu_le z) hr.le))
    (.of_forall fun z ↦ Real.rpow_nonneg (hu_nn z) _)]
  exact lintegral_congr fun z ↦ (ENNReal.ofReal_rpow_of_nonneg (hu_nn z) hr.le).symm
private lemma lintegral_mehler_bdd_cont_nonneg_le {g : ℝ → ℝ} {M p q t : ℝ} (hg : Continuous g)
    (hnn : ∀ z, 0 ≤ g z) (hM : ∀ z, g z ≤ M) (hp : 1 < p) (hpq : p ≤ q) (ht : 0 ≤ t)
    (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1))) :
    ∫⁻ x₀, (∫⁻ y₀, ENNReal.ofReal (g (Real.exp (-t) * x₀ +
        Real.sqrt (1 - Real.exp (-2 * t)) * y₀)) ∂gaussianReal 0 1) ^ q ∂gaussianReal 0 1 ≤
      (∫⁻ z, ENNReal.ofReal (g z) ^ p ∂gaussianReal 0 1) ^ (q / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := hp0.trans_le hpq
  have hg_abs (z : ℝ) : |g z| ≤ M := (abs_of_nonneg (hnn z)).trans_le (hM z)
  have hmnn (x₀ : ℝ) : 0 ≤ mehler t g x₀ := mehler_nonneg t hnn x₀
  have hmle (x₀ : ℝ) : mehler t g x₀ ≤ M := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using norm_mehler_le t (f := g) (C := M)
      (fun z ↦ by rw [Real.norm_eq_abs]; exact hg_abs z) x₀)
  have hL_eq : ENNReal.ofReal ((∫ x₀, mehler t g x₀ ^ q ∂gaussianReal 0 1) ^ (1 / q)) =
      (∫⁻ x₀, (∫⁻ y₀, ENNReal.ofReal (g (Real.exp (-t) * x₀ +
        Real.sqrt (1 - Real.exp (-2 * t)) * y₀)) ∂gaussianReal 0 1) ^ q ∂gaussianReal 0 1) ^
          (1 / q) := by
    rw [ofReal_integral_rpow_eq_lintegral hq0 (continuous_mehler_of_bdd hg hg_abs t) hmnn hmle]
    congr 1; refine lintegral_congr fun x₀ ↦ ?_; congr 1; rw [mehler_def]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_of_bdd_cont (hg.comp (by fun_prop))
      fun _ ↦ hg_abs _) (.of_forall fun _ ↦ hnn _)
  have hle_enn :=
    ENNReal.ofReal_le_ofReal (hypercontractivity_mehler_bdd_cont_nonneg hg hnn hM hp hpq ht hcond)
  rw [hL_eq, ofReal_integral_rpow_eq_lintegral hp0 hg hnn hM] at hle_enn
  have hpow := ENNReal.rpow_le_rpow hle_enn hq0.le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    one_div_mul_eq_div] at hpow
private lemma lintegral_hypercontractivity_pi_bdd_cont {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (ht : 0 ≤ t) (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1))) :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), Continuous f → (∀ x, 0 ≤ f x) → (∃ M, ∀ x, f x ≤ M) →
      (∫⁻ x, (∫⁻ y, ENNReal.ofReal (f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y))
          ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ^ q
        ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ^ (1 / q) ≤
      (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := hp0.trans_le hpq
  have hqp1 : 1 ≤ q / p := (one_le_div hp0).mpr hpq
  let a : ℝ := Real.exp (-t); let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t)); intro n
  induction n with
  | zero =>
    intro f _ _ _; have hconst (x : Fin 0 → ℝ) : f x = f 0 := congrArg f (Subsingleton.elim x 0)
    simp only [hconst, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', mul_one_div_cancel hp0.ne', ENNReal.rpow_one, le_rfl]
  | succ n ih =>
    intro f hf hnn ⟨M, hM⟩; set γ : Measure ℝ := gaussianReal 0 1
    set γn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    set γn1 : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp_symm : MeasurePreserving e.symm (γ.prod γn) γn1 :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0).symm
    have he_symm_lin (x₀ y₀ : ℝ) (x' y' : Fin n → ℝ) :
        a • e.symm (x₀, x') + b • e.symm (y₀, y') = e.symm (a * x₀ + b * y₀, a • x' + b • y') := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    let H : ℝ → (Fin n → ℝ) → ℝ := fun z x' ↦ ∫ y', f (e.symm (z, a • x' + b • y')) ∂γn
    have he_symm_cont : Continuous e.symm := by
      rw [show (e.symm : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ) = fun p ↦ Fin.cons p.1 p.2 by
        ext p i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]]
      exact continuous_pi fun i ↦ Fin.cases continuous_fst
        (fun j ↦ (continuous_apply j).comp continuous_snd) i
    have hsec_cont (z : ℝ) (x' : Fin n → ℝ) : Continuous (fun y' : Fin n → ℝ ↦
        f (e.symm (z, a • x' + b • y'))) :=
      hf.comp (he_symm_cont.comp (continuous_const.prodMk (by fun_prop)))
    have hsec_int (z : ℝ) (x' : Fin n → ℝ) : Integrable (fun y' : Fin n → ℝ ↦
        f (e.symm (z, a • x' + b • y'))) γn := Integrable.of_bound
      (hsec_cont z x').aestronglyMeasurable M
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]; exact hM _)
    have hH_cont : Continuous (Function.uncurry H) := continuous_of_dominated (bound := fun _ ↦ M)
      (fun p ↦ (hsec_cont p.1 p.2).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]; exact hM _)
      (integrable_const M) (.of_forall fun y' ↦ hf.comp
        (he_symm_cont.comp (continuous_fst.prodMk (by fun_prop))))
    have hH_ofReal (z : ℝ) (x' : Fin n → ℝ) : ENNReal.ofReal (H z x') =
        ∫⁻ y', ENNReal.ofReal (f (e.symm (z, a • x' + b • y'))) ∂γn :=
      ofReal_integral_eq_lintegral_ofReal (hsec_int z x') (.of_forall fun _ ↦ hnn _)
    have hinner (x₀ : ℝ) (x' : Fin n → ℝ) :
        ∫⁻ y, ENNReal.ofReal (f (a • e.symm (x₀, x') + b • y)) ∂γn1 =
          ∫⁻ y₀, ENNReal.ofReal (H (a * x₀ + b * y₀) x') ∂γ := by
      have hm1 : Measurable (fun y : Fin (n + 1) → ℝ ↦
          ENNReal.ofReal (f (a • e.symm (x₀, x') + b • y))) :=
        (hf.comp (by fun_prop)).measurable.ennreal_ofReal
      have hmap := lintegral_map (μ := γ.prod γn) hm1 e.symm.measurable
      rw [hmp_symm.map_eq] at hmap; rw [hmap, lintegral_prod (μ := γ) (ν := γn)
        (f := fun p : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (f (a • e.symm (x₀, x') + b • e.symm p)))
        (hm1.comp e.symm.measurable).aemeasurable]
      refine lintegral_congr fun y₀ ↦ ?_; rw [hH_ofReal]
      exact lintegral_congr fun y' ↦ by rw [he_symm_lin]
    have hH_le (z : ℝ) (x' : Fin n → ℝ) : H z x' ≤ M :=
      (integral_mono (hsec_int z x') (integrable_const M) fun _ ↦ hM _).trans_eq (by simp)
    have h1D (x' : Fin n → ℝ) : ∫⁻ x₀, (∫⁻ y₀, ENNReal.ofReal (H (a * x₀ + b * y₀) x') ∂γ) ^ q ∂γ ≤
        (∫⁻ z, ENNReal.ofReal (H z x') ^ p ∂γ) ^ (q / p) :=
      lintegral_mehler_bdd_cont_nonneg_le (hH_cont.comp (continuous_id.prodMk continuous_const))
        (fun _ ↦ integral_nonneg fun _ ↦ hnn _) (fun z ↦ hH_le z x') hp hpq ht hcond
    have hMink := TauCeti.lintegral_Lp_lintegral_le (μ := γn) (ν := γ)
      (f := fun x' z ↦ ENNReal.ofReal (H z x') ^ p)
      ((((hH_cont.comp continuous_swap).measurable.ennreal_ofReal).pow_const p).aemeasurable) hqp1
    have hIH (z : ℝ) : (∫⁻ x', (ENNReal.ofReal (H z x') ^ p) ^ (q / p) ∂γn) ^ (1 / (q / p)) ≤
        ∫⁻ w', ENNReal.ofReal (f (e.symm (z, w'))) ^ p ∂γn := by
      have hf_z : Continuous (fun w' ↦ f (e.symm (z, w'))) :=
        hf.comp (he_symm_cont.comp (continuous_const.prodMk continuous_id))
      have hpow := ENNReal.rpow_le_rpow
        (ih (fun w' ↦ f (e.symm (z, w'))) hf_z (fun _ ↦ hnn _) ⟨M, fun _ ↦ hM _⟩) hp0.le
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        one_div_mul_eq_div] at hpow; refine le_trans (le_of_eq ?_) hpow
      rw [show (1 : ℝ) / (q / p) = p / q by field_simp [hp0.ne', hq0.ne']]; congr 1
      exact lintegral_congr fun x' ↦ by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne', hH_ofReal]
    have hmeas_n1 : Measurable (fun x : Fin (n + 1) → ℝ ↦
        (∫⁻ y, ENNReal.ofReal (f (a • x + b • y)) ∂γn1) ^ q) :=
      (((hf.comp (by fun_prop : Continuous fun p :
        (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ a • p.1 + b • p.2)).measurable
        |>.ennreal_ofReal).lintegral_prod_right' (ν := γn1)).pow_const q
    have hstep12 : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (f (a • x + b • y)) ∂γn1) ^ q ∂γn1 =
        ∫⁻ x', ∫⁻ x₀, (∫⁻ y₀, ENNReal.ofReal (H (a * x₀ + b * y₀) x') ∂γ) ^ q ∂γ ∂γn := by
      have hm := lintegral_map (μ := γ.prod γn) hmeas_n1 e.symm.measurable
      rw [hmp_symm.map_eq] at hm; rw [hm, lintegral_prod_symm (μ := γ) (ν := γn)
        (f := fun p : ℝ × (Fin n → ℝ) ↦ (∫⁻ y, ENNReal.ofReal (f (a • e.symm p + b • y)) ∂γn1) ^ q)
        (hmeas_n1.comp e.symm.measurable).aemeasurable]
      exact lintegral_congr fun x' ↦ lintegral_congr fun x₀ ↦ by rw [hinner]
    have hstep3 : ∫⁻ z, ∫⁻ w', ENNReal.ofReal (f (e.symm (z, w'))) ^ p ∂γn ∂γ =
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂γn1 := by
      rw [← lintegral_prod (μ := γ) (ν := γn) (f := fun w : ℝ × (Fin n → ℝ) ↦
          ENNReal.ofReal (f (e.symm w)) ^ p)
          (((hf.comp he_symm_cont).measurable.ennreal_ofReal).pow_const p).aemeasurable,
        ← lintegral_map (μ := γ.prod γn) ((hf.measurable.ennreal_ofReal).pow_const p)
          e.symm.measurable, hmp_symm.map_eq]
    calc (∫⁻ x, (∫⁻ y, ENNReal.ofReal (f (a • x + b • y)) ∂γn1) ^ q ∂γn1) ^ (1 / q)
          = (∫⁻ x', ∫⁻ x₀, (∫⁻ y₀, ENNReal.ofReal (H (a * x₀ + b * y₀) x') ∂γ) ^ q
              ∂γ ∂γn) ^ (1 / q) := by rw [hstep12]
        _ ≤ (∫⁻ x', (∫⁻ z, ENNReal.ofReal (H z x') ^ p ∂γ) ^ (q / p) ∂γn) ^ (1 / q) :=
              ENNReal.rpow_le_rpow (lintegral_mono h1D) (by positivity)
        _ = ((∫⁻ x', (∫⁻ z, ENNReal.ofReal (H z x') ^ p ∂γ) ^ (q / p) ∂γn) ^ (1 / (q / p))) ^
              (1 / p) := by rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne', hq0.ne']
        _ ≤ (∫⁻ z, (∫⁻ x', (ENNReal.ofReal (H z x') ^ p) ^ (q / p) ∂γn) ^
              (1 / (q / p)) ∂γ) ^ (1 / p) := ENNReal.rpow_le_rpow hMink (by positivity)
        _ ≤ (∫⁻ z, ∫⁻ w', ENNReal.ofReal (f (e.symm (z, w'))) ^ p ∂γn ∂γ) ^ (1 / p) :=
              ENNReal.rpow_le_rpow (lintegral_mono hIH) (by positivity)
        _ = (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂γn1) ^ (1 / p) := by rw [hstep3]

/-- **Nelson's Gaussian hypercontractivity (`ℝ≥0∞` form)** on `E`. -/
theorem lintegral_hypercontractivity_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) (ht : 0 ≤ t)
    (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1))) {f : E → ℝ} (hf : Continuous f) :
    (∫⁻ x, (∫⁻ y, ENNReal.ofReal |f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)|
        ∂stdGaussian E) ^ q ∂stdGaussian E) ^ (1 / q) ≤
      (∫⁻ x, ENNReal.ofReal |f x| ^ p ∂stdGaussian E) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := hp0.trans_le hpq
  set a : ℝ := Real.exp (-t); set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  let d : ℕ := Module.finrank ℝ E; let basis := stdOrthonormalBasis ℝ E
  let φ : (Fin d → ℝ) → E := fun v ↦ ∑ i, v i • basis i
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_lin (c₁ c₂ : ℝ) (v w : Fin d → ℝ) : φ (c₁ • v + c₂ • w) = c₁ • φ v + c₂ • φ w := by
    dsimp [φ]; simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hmap : stdGaussian E = (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map φ :=
    stdGaussian_eq_map_pi_orthonormalBasis basis
  set μ_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let g : (Fin d → ℝ) → ℝ := fun v ↦ |f (φ v)|; have hg_cont : Continuous g := (hf.comp hφ_cont).abs
  let g_k : ℕ → (Fin d → ℝ) → ℝ := fun k v ↦ min (g v) (k : ℝ)
  have hgk_mono : Monotone fun k v ↦ ENNReal.ofReal (g_k k v) := fun _ _ hk _ ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hk))
  have hgk_sup (v : Fin d → ℝ) : ENNReal.ofReal (g v) = ⨆ k : ℕ, ENNReal.ofReal (g_k k v) :=
    le_antisymm (le_iSup_of_le ⌈g v⌉₊ (ENNReal.ofReal_le_ofReal (le_min le_rfl (Nat.le_ceil _))))
      (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hpi_g : (∫⁻ x, (∫⁻ y, ENNReal.ofReal (g (a • x + b • y)) ∂μ_pi) ^ q ∂μ_pi) ^ (1 / q) ≤
      (∫⁻ x, ENNReal.ofReal (g x) ^ p ∂μ_pi) ^ (1 / p) := by
    have hmeas_k (k : ℕ) : Measurable (fun x : Fin d → ℝ ↦
        (∫⁻ y, ENNReal.ofReal (g_k k (a • x + b • y)) ∂μ_pi) ^ q) :=
      ((((hg_cont.min continuous_const).comp (by fun_prop : Continuous
        fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ a • p.1 + b • p.2)).measurable
        |>.ennreal_ofReal).lintegral_prod_right' (ν := μ_pi)).pow_const q
    have hL_sup : (∫⁻ x, (∫⁻ y, ENNReal.ofReal (g (a • x + b • y)) ∂μ_pi) ^ q ∂μ_pi) ^ (1 / q) =
        ⨆ k : ℕ, (∫⁻ x, (∫⁻ y, ENNReal.ofReal (g_k k (a • x + b • y)) ∂μ_pi) ^ q
          ∂μ_pi) ^ (1 / q) := by
      rw [← ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hq0)]; congr 1
      rw [← lintegral_iSup (μ := μ_pi) hmeas_k
        (fun _ _ hk _ ↦ ENNReal.rpow_le_rpow (lintegral_mono fun _ ↦ hgk_mono hk _) hq0.le)]
      refine lintegral_congr fun x ↦ ?_; rw [← ENNReal.iSup_rpow_of_pos hq0]; congr 1
      have hsec_m (k : ℕ) : Measurable (fun y : Fin d → ℝ ↦
          ENNReal.ofReal (g_k k (a • x + b • y))) :=
        ((hg_cont.min continuous_const).comp (by fun_prop)).measurable.ennreal_ofReal
      rw [← lintegral_iSup (μ := μ_pi) hsec_m (fun _ _ hk _ ↦ hgk_mono hk _)]
      exact lintegral_congr fun _ ↦ hgk_sup _
    rw [hL_sup]; refine iSup_le fun k ↦ (lintegral_hypercontractivity_pi_bdd_cont hp hpq ht hcond d
      (g_k k) (hg_cont.min continuous_const) (fun _ ↦ le_min (abs_nonneg _) (Nat.cast_nonneg k))
      ⟨k, fun _ ↦ min_le_right _ _⟩).trans (ENNReal.rpow_le_rpow (lintegral_mono fun _ ↦
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hp0.le) (by positivity))
  have hLHS : ∫⁻ x, (∫⁻ y, ENNReal.ofReal |f (a • x + b • y)| ∂stdGaussian E) ^ q ∂stdGaussian E =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (g (a • x + b • y)) ∂μ_pi) ^ q ∂μ_pi := by
    have hE_m : Measurable (fun x : E ↦
        (∫⁻ y, ENNReal.ofReal |f (a • x + b • y)| ∂stdGaussian E) ^ q) :=
      (((hf.abs.comp (by fun_prop : Continuous fun p : E × E ↦ a • p.1 + b • p.2)).measurable
        |>.ennreal_ofReal).lintegral_prod_right' (ν := stdGaussian E)).pow_const q
    have hmap1 := lintegral_map (μ := μ_pi) hE_m hφ_cont.measurable
    rw [← hmap] at hmap1; rw [hmap1]; refine lintegral_congr fun x ↦ ?_; congr 1
    have hE_sec : Measurable (fun y : E ↦ ENNReal.ofReal |f (a • φ x + b • y)|) :=
      (hf.abs.comp (by fun_prop)).measurable.ennreal_ofReal
    have hmap2 := lintegral_map (μ := μ_pi) hE_sec hφ_cont.measurable
    rw [← hmap] at hmap2; rw [hmap2]; exact lintegral_congr fun y ↦ by dsimp [g]; rw [hφ_lin]
  have hRHS : ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂stdGaussian E =
      ∫⁻ x, ENNReal.ofReal (g x) ^ p ∂μ_pi := by
    have hmap3 := lintegral_map (μ := μ_pi) ((hf.abs.measurable.ennreal_ofReal).pow_const p)
      hφ_cont.measurable; rwa [← hmap] at hmap3
  rw [hLHS, hRHS]; exact hpi_g

/-- **Nelson's Gaussian hypercontractivity** on a finite-dimensional real inner product space. -/
theorem hypercontractivity_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p q t : ℝ} (hp : 1 < p)
    (hpq : p ≤ q) (ht : 0 ≤ t) (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1))) {f : E → ℝ}
    (hf : Continuous f) (hfp : Integrable (fun x ↦ |f x| ^ p) (stdGaussian E)) :
    (∫ x, |stdGaussianMehler t f x| ^ q ∂stdGaussian E) ^ (1 / q) ≤
      (∫ x, |f x| ^ p ∂stdGaussian E) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := hp0.trans_le hpq
  have h_enn := lintegral_hypercontractivity_stdGaussian (E := E) hp hpq ht hcond hf
  set a : ℝ := Real.exp (-t); set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hpt (x : E) : ENNReal.ofReal |stdGaussianMehler t f x| ≤
      ∫⁻ y, ENNReal.ofReal |f (a • x + b • y)| ∂stdGaussian E := by
    rw [stdGaussianMehler_def]; simpa only [Real.eNorm_eq_ofReal_abs] using
      eNorm_integral_le_lintegral_eNorm (μ := stdGaussian E) (fun y ↦ f (a • x + b • y))
  have hL_le : (∫⁻ x, ENNReal.ofReal (|stdGaussianMehler t f x| ^ q) ∂stdGaussian E) ^ (1 / q) ≤
      (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂stdGaussian E) ^ (1 / p) := by
    calc (∫⁻ x, ENNReal.ofReal (|stdGaussianMehler t f x| ^ q) ∂stdGaussian E) ^ (1 / q)
          = (∫⁻ x, ENNReal.ofReal |stdGaussianMehler t f x| ^ q ∂stdGaussian E) ^ (1 / q) := by
            congr 1; exact lintegral_congr fun _ ↦
              (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le).symm
        _ ≤ (∫⁻ x, (∫⁻ y, ENNReal.ofReal |f (a • x + b • y)| ∂stdGaussian E) ^ q
              ∂stdGaussian E) ^ (1 / q) := ENNReal.rpow_le_rpow
            (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hq0.le) (by positivity)
        _ ≤ (∫⁻ x, ENNReal.ofReal |f x| ^ p ∂stdGaussian E) ^ (1 / p) := h_enn
        _ = (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂stdGaussian E) ^ (1 / p) := by
            congr 1; exact lintegral_congr fun _ ↦
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le
  have hR_eq : ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂stdGaussian E =
      ENNReal.ofReal (∫ x, |f x| ^ p ∂stdGaussian E) := (ofReal_integral_eq_lintegral_ofReal hfp
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  have hR_ne_top : (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂stdGaussian E) ^ (1 / p) ≠ ⊤ := by
    rw [hR_eq]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hL_ne_top : ∫⁻ x, ENNReal.ofReal (|stdGaussianMehler t f x| ^ q) ∂stdGaussian E ≠ ⊤ := by
    have h1 := ne_top_of_le_ne_top hR_ne_top hL_le
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq0)] at h1; exact h1 rfl
  have hm_meas : StronglyMeasurable (stdGaussianMehler t f) := by
    rw [show stdGaussianMehler t f = fun x ↦ ∫ y, f (a • x + b • y) ∂stdGaussian E from
      funext (stdGaussianMehler_def t f)]
    exact ((hf.comp (by fun_prop : Continuous fun p : E × E ↦
      a • p.1 + b • p.2)).stronglyMeasurable).integral_prod_right' (ν := stdGaussian E)
  have hLq_int : Integrable (fun x ↦ |stdGaussianMehler t f x| ^ q) (stdGaussian E) := by
    refine ⟨((continuous_abs.comp_stronglyMeasurable hm_meas).measurable.pow_const q)
      |>.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]; refine lt_of_le_of_lt (le_of_eq ?_) hL_ne_top.lt_top
    exact lintegral_congr fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hL_eq : ∫⁻ x, ENNReal.ofReal (|stdGaussianMehler t f x| ^ q) ∂stdGaussian E =
      ENNReal.ofReal (∫ x, |stdGaussianMehler t f x| ^ q ∂stdGaussian E) :=
    (ofReal_integral_eq_lintegral_ofReal hLq_int
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  rw [hL_eq, hR_eq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) (by positivity)] at hL_le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) _)).mp hL_le

end MultivariateHypercontractivity

/-! ### Hypercontractivity for polynomials -/

section PolynomialObservables
variable {σ : Type*} [Fintype σ]
private lemma contDiff_eval_euclidean (P : MvPolynomial σ ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ σ ↦ eval x.ofLp P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv σ ℝ).toContinuousLinearMap P).contDiff
private lemma exists_poly_bound_eval (P : MvPolynomial σ ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∃ d : ℕ, ∀ x : EuclideanSpace ℝ σ, |eval x.ofLp P| ≤ C * (1 + ‖x‖) ^ d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    refine ⟨|c|, abs_nonneg c, s.sum fun _ n ↦ n, fun x ↦ ?_⟩
    have hxi (i : σ) : |x.ofLp i| ≤ 1 + ‖x‖ := by
      have h0 := PiLp.norm_apply_le x i; rw [Real.norm_eq_abs] at h0; linarith
    have hp : ∏ i ∈ s.support, |x.ofLp i| ^ s i ≤ ∏ i ∈ s.support, (1 + ‖x‖) ^ s i := by
      induction s.support using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hxi a) _) ih
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [eval_monomial, abs_mul, Finsupp.prod, Finset.abs_prod]; simp_rw [abs_pow]
    exact mul_le_mul_of_nonneg_left
      (hp.trans_eq (by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum])) (abs_nonneg c)
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨C₁, hC₁, d₁, hb₁⟩ := h₁; obtain ⟨C₂, hC₂, d₂, hb₂⟩ := h₂
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max d₁ d₂, fun x ↦ ?_⟩
    have h1x : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x); rw [map_add]
    exact (abs_add_le _ _).trans ((add_le_add ((hb₁ x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1x (le_max_left _ _)) hC₁))
      ((hb₂ x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1x (le_max_right _ _)) hC₂))).trans_eq (by ring))
private lemma integrable_one_add_norm_pow_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) :
    Integrable (fun x : E ↦ (1 + ‖x‖) ^ m) (stdGaussian E) := by
  have hchi := integrable_pow_chiMeasure (Module.finrank ℝ E) 1 m
  rw [← stdGaussian_map_norm E] at hchi
  refine (((integrable_const (1 : ℝ)).add ((integrable_map_measure
    (continuous_pow m).aestronglyMeasurable measurable_norm.aemeasurable).mp hchi)).const_mul
    ((2 : ℝ) ^ m)).mono' ((continuous_const.add continuous_norm).pow m).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; rcases le_total ‖x‖ 1 with hx | hx
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) m).trans
      (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg x) m)))
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) m).trans
      ((mul_pow 2 ‖x‖ m).trans_le
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)))
private lemma integrable_abs_eval_rpow_stdGaussian (P : MvPolynomial σ ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : EuclideanSpace ℝ σ ↦ |eval x.ofLp P| ^ q)
      (stdGaussian (EuclideanSpace ℝ σ)) := by
  obtain ⟨C, hC, d, hb⟩ := exists_poly_bound_eval P
  refine ((integrable_one_add_norm_pow_stdGaussian (EuclideanSpace ℝ σ) (d * ⌈q⌉₊)).const_mul
    (C ^ q)).mono' (((contDiff_eval_euclidean (n := 1) P).continuous.abs).rpow_const
      fun _ ↦ Or.inr hq).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  exact ((Real.rpow_le_rpow (abs_nonneg _) (hb x) hq).trans_eq
    (Real.mul_rpow hC (by positivity))).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le
        (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))) (Nat.le_ceil q))
      (Real.rpow_nonneg hC q)).trans_eq (by rw [Real.rpow_natCast, ← pow_mul]))

/-- **Nelson's Gaussian hypercontractivity for multivariate polynomials**. -/
theorem hypercontractivity_stdGaussian_mvPolynomial {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (ht : 0 ≤ t) (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1))) (P : MvPolynomial σ ℝ) :
    (∫ x, |stdGaussianMehler t (fun z : EuclideanSpace ℝ σ ↦ eval z.ofLp P) x| ^ q
        ∂stdGaussian (EuclideanSpace ℝ σ)) ^ (1 / q) ≤
      (∫ x, |eval x.ofLp P| ^ p ∂stdGaussian (EuclideanSpace ℝ σ)) ^ (1 / p) :=
  hypercontractivity_stdGaussian hp hpq ht hcond (contDiff_eval_euclidean (n := 1) P).continuous
    (integrable_abs_eval_rpow_stdGaussian P (zero_lt_one.trans hp).le)

end PolynomialObservables

end ProbabilityTheory
