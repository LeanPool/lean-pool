/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/LogSobolev/Gaussian.lean
-/

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Mehler

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-!
# Entropy and Fisher information for the standard Gaussian measure on `ℝ`

For a bounded `C²` function `h : ℝ → ℝ` with `ε ^ 2 ≤ h` for some `0 < ε` and with bounded first and
second derivatives, this file bounds the entropy of `h` under `gaussianReal 0 1` by half its Fisher
information. The proof differentiates the entropy along the rotation interpolation
`Q_θ h(x) = ∫ y, h (cos θ * x + sin θ * y) ∂(gaussianReal 0 1)`.

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_rotInterp_mul_log`: derivative in `θ` of the entropy
  integral of `Q_θ h`.
* `ProbabilityTheory.entropy_le_half_integral_deriv_sq_div_gaussianReal`: the entropy of `h` is at
  most `(1 / 2) * ∫ x, deriv h x ^ 2 / h x ∂(gaussianReal 0 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Rotation interpolation and 1D Gaussian Fisher-information inequality -/

section RotationInterpolation

/-- The planar Gaussian rotation interpolation `(Q_θ h)(x) = ∫ h(cos θ * x + sin θ * y) dγ(y)`. -/
private def rotInterp (θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, h (cos θ * x + sin θ * y) ∂gaussianReal 0 1

private lemma integrable_rotInterp_arg {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) :
    Integrable (fun y ↦ h (cos θ * x + sin θ * y)) (gaussianReal 0 1) :=
  Integrable.of_bound (hh.comp (by fun_prop)).aestronglyMeasurable M
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma le_rotInterp_of_le {h : ℝ → ℝ} {c M : ℝ} (hh : Continuous h) (hM : ∀ z, |h z| ≤ M)
    (hc : ∀ z, c ≤ h z) (θ x : ℝ) : c ≤ rotInterp θ h x := by
  calc c = ∫ _y, c ∂gaussianReal 0 1 := by simp
    _ ≤ rotInterp θ h x :=
      integral_mono (integrable_const c) (integrable_rotInterp_arg hh hM θ x) fun _ ↦ hc _

private lemma abs_rotInterp_le {h : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) :
    |rotInterp θ h x| ≤ M := by
  simpa [rotInterp, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun y ↦ h (cos θ * x + sin θ * y))
      (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma integral_rotInterp_eq {F : ℝ → ℝ} (hFc : Continuous F)
    (hFb : ∃ M, ∀ z, |F z| ≤ M) (θ : ℝ) :
    ∫ x, rotInterp θ F x ∂gaussianReal 0 1 = ∫ z, F z ∂gaussianReal 0 1 := by
  obtain ⟨M, hM⟩ := hFb
  have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ cos θ * p.1 + sin θ * p.2) = gaussianReal 0 1 :=
    gaussianReal_map_linear_combination (cos θ) (sin θ) (cos_sq_add_sin_sq θ)
  have hint : Integrable (fun p : ℝ × ℝ ↦ F (cos θ * p.1 + sin θ * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (hFc.comp (by fun_prop)).aestronglyMeasurable M
      (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)
  calc ∫ x, rotInterp θ F x ∂gaussianReal 0 1
        = ∫ p, F (cos θ * p.1 + sin θ * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
          (integral_prod _ hint).symm
    _ = ∫ z, F z ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ cos θ * p.1 + sin θ * p.2)) :=
          (integral_map (by fun_prop) (by rw [hmap]; exact hFc.aestronglyMeasurable)).symm
    _ = ∫ z, F z ∂gaussianReal 0 1 := by rw [hmap]

private lemma continuous_rotInterp {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) (θ : ℝ) : Continuous (rotInterp θ h) :=
  continuous_of_dominated (bound := fun _ ↦ M)
    (fun _ ↦ (hh.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _) (integrable_const M)
    (.of_forall fun _ ↦ hh.comp (by fun_prop))

private lemma integrable_rotInterp_fisher {h : ℝ → ℝ} {ε M M₁ : ℝ} (hh : ContDiff ℝ 1 h)
    (hε : 0 < ε) (hlow : ∀ z, ε ^ 2 ≤ h z) (hM : ∀ z, |h z| ≤ M)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (θ : ℝ) :
    Integrable (fun x ↦ rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x) (gaussianReal 0 1) := by
  have hlowQ (x : ℝ) : ε ^ 2 ≤ rotInterp θ h x := le_rotInterp_of_le hh.continuous hM hlow θ x
  have hposQ (x : ℝ) : 0 < rotInterp θ h x := lt_of_lt_of_le (sq_pos_of_pos hε) (hlowQ x)
  refine Integrable.of_bound
    (((continuous_rotInterp (hh.continuous_deriv le_rfl) hM₁ θ).pow 2).div
      (continuous_rotInterp hh.continuous hM θ) fun x ↦ (hposQ x).ne').aestronglyMeasurable
    (M₁ ^ 2 / ε ^ 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hposQ x).le)]
  exact div_le_div₀ (sq_nonneg M₁)
    ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_rotInterp_le hM₁ θ x) 2))
    (sq_pos_of_pos hε) (hlowQ x)

private lemma hasDerivAt_rotInterp_x {h : ℝ → ℝ} {M M₁ : ℝ} (hh : ContDiff ℝ 1 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁) (θ x : ℝ) :
    HasDerivAt (fun u ↦ rotInterp θ h u) (cos θ * rotInterp θ (deriv h) x) x := by
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun u y ↦ h (cos θ * u + sin θ * y))
    (F' := fun u y ↦ deriv h (cos θ * u + sin θ * y) * cos θ)
    (x₀ := x) (bound := fun _ ↦ M₁) (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_rotInterp_arg hh.continuous hM θ x)
    (((hh.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const |>.aestronglyMeasurable)
    (.of_forall fun y u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hM₁ _) (abs_cos_le_one θ) (abs_nonneg _)
        ((abs_nonneg _).trans (hM₁ 0))).trans_eq (mul_one _))
    (integrable_const M₁) (.of_forall fun y u _ ↦
      (hh.differentiable one_ne_zero _).hasDerivAt.comp u
        (by simpa using ((hasDerivAt_id u).const_mul (cos θ)).add_const (sin θ * y)))).2
  refine h1.congr_deriv ?_
  rw [rotInterp, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

private lemma hasDerivAt_rotInterp_theta {h : ℝ → ℝ} {M M₁ M₂ : ℝ} (hh : ContDiff ℝ 2 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁)
    (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) (θ x : ℝ) :
    HasDerivAt (fun t ↦ rotInterp t h x)
      (-sin θ * x * rotInterp θ (deriv h) x +
        sin θ * cos θ * rotInterp θ (deriv (deriv h)) x) θ := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hhd1 : ContDiff ℝ 1 (deriv h) := hh.deriv' (n := 1)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t y ↦ h (cos t * x + sin t * y))
    (F' := fun t y ↦ deriv h (cos t * x + sin t * y) * (-sin t * x + cos t * y))
    (x₀ := θ) (bound := fun y ↦ M₁ * (|x| + |y|)) (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_rotInterp_arg hh.continuous hM θ x)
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
      (((hasDerivAt_cos t).mul_const x).add ((hasDerivAt_sin t).mul_const y)))).2
  refine hdiff.congr_deriv ?_
  have hint1 : Integrable (fun y ↦ (-sin θ * x) * deriv h (cos θ * x + sin θ * y))
      (gaussianReal 0 1) :=
    (integrable_rotInterp_arg (hh1.continuous_deriv le_rfl) hM₁ θ x).const_mul _
  have hint2 : Integrable (fun y ↦ cos θ * (y * deriv h (cos θ * x + sin θ * y)))
      (gaussianReal 0 1) :=
    (((integrable_abs_gaussianReal 0 1).const_mul M₁).mono' (by fun_prop)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _))).const_mul (cos θ)
  have hsplit : (fun y ↦ deriv h (cos θ * x + sin θ * y) * (-sin θ * x + cos θ * y)) =
      fun y ↦ (-sin θ * x) * deriv h (cos θ * x + sin θ * y) +
        cos θ * (y * deriv h (cos θ * x + sin θ * y)) := funext fun y ↦ by ring
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_mul_comp_affine_gaussianReal hhd1 hM₁ hM₂]
  simp only [rotInterp]; ring

/-- **Exact entropy dissipation along the Gaussian rotation interpolation**: for any `C²` bounded
function `h : ℝ → ℝ` bounded below by `ε² > 0` with uniformly bounded first and second derivatives,
`d/dθ ∫ (Q_θ h)(x) * log ((Q_θ h)(x)) dγ(x) = -sin θ * cos θ * ∫ (Q_θ h')² / (Q_θ h) dγ(x)`. -/
theorem hasDerivAt_integral_rotInterp_mul_log {h : ℝ → ℝ} {ε M M₁ M₂ : ℝ}
    (hh : ContDiff ℝ 2 h) (hε : 0 < ε) (hlow : ∀ z, ε ^ 2 ≤ h z) (hM : ∀ z, |h z| ≤ M)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) (θ : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ x, (∫ y, h (cos t * x + sin t * y) ∂gaussianReal 0 1) *
        Real.log (∫ y, h (cos t * x + sin t * y) ∂gaussianReal 0 1) ∂gaussianReal 0 1)
      (-sin θ * cos θ * ∫ x, (∫ y, deriv h (cos θ * x + sin θ * y) ∂gaussianReal 0 1) ^ 2 /
        (∫ y, h (cos θ * x + sin θ * y) ∂gaussianReal 0 1) ∂gaussianReal 0 1) θ := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hhd1 : ContDiff ℝ 1 (deriv h) := hh.deriv' (n := 1)
  have hQ_low (t x : ℝ) : ε ^ 2 ≤ rotInterp t h x := le_rotInterp_of_le hh.continuous hM hlow t x
  have hQ_pos (t x : ℝ) : 0 < rotInterp t h x := lt_of_lt_of_le (sq_pos_of_pos hε) (hQ_low t x)
  let L : ℝ := 1 + max |Real.log (ε ^ 2)| |Real.log M|
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hlog_le (t x : ℝ) : |Real.log (rotInterp t h x)| ≤ max |Real.log (ε ^ 2)| |Real.log M| :=
    abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
        (Real.log_le_log (sq_pos_of_pos hε) (hQ_low t x))),
      (Real.log_le_log (hQ_pos t x) ((le_abs_self _).trans (abs_rotInterp_le hM t x))).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  have hlog_bdd (t x : ℝ) : |1 + Real.log (rotInterp t h x)| ≤ L :=
    ((abs_add_le 1 _).trans_eq (by simp)).trans (add_le_add_right (hlog_le t x) 1)
  let dQ : ℝ → ℝ → ℝ := fun t x ↦
    -sin t * x * rotInterp t (deriv h) x + sin t * cos t * rotInterp t (deriv (deriv h)) x
  have hdQ_bdd (t x : ℝ) : |dQ t x| ≤ M₁ * |x| + M₂ := by
    calc |dQ t x| ≤ |sin t| * |x| * |rotInterp t (deriv h) x| +
          |sin t| * |cos t| * |rotInterp t (deriv (deriv h)) x| := by
          simpa [dQ, abs_mul, abs_neg] using abs_add_le
            (-sin t * x * rotInterp t (deriv h) x) (sin t * cos t * rotInterp t (deriv (deriv h)) x)
      _ ≤ 1 * |x| * M₁ + 1 * 1 * M₂ := by
          gcongr
          exacts [abs_sin_le_one t, abs_rotInterp_le hM₁ t x, abs_sin_le_one t, abs_cos_le_one t,
            abs_rotInterp_le hM₂ t x]
      _ = M₁ * |x| + M₂ := by ring
  have hQ_cont (t : ℝ) : Continuous (rotInterp t h) := continuous_rotInterp hh.continuous hM t
  have hQd_cont (t : ℝ) : Continuous (rotInterp t (deriv h)) :=
    continuous_rotInterp (hh1.continuous_deriv le_rfl) hM₁ t
  have hQdd_cont (t : ℝ) : Continuous (rotInterp t (deriv (deriv h))) :=
    continuous_rotInterp (hhd1.continuous_deriv le_rfl) hM₂ t
  have hJ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t x ↦ rotInterp t h x * Real.log (rotInterp t h x))
    (F' := fun t x ↦ (1 + Real.log (rotInterp t h x)) * dQ t x)
    (x₀ := θ) (bound := fun x ↦ L * (M₁ * |x| + M₂)) (s := univ) univ_mem
    (.of_forall fun t ↦ (continuous_mul_log.comp (hQ_cont t)).aestronglyMeasurable)
    (Integrable.of_bound (continuous_mul_log.comp (hQ_cont θ)).aestronglyMeasurable (M * L)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_rotInterp_le hM θ x) ((hlog_le θ x).trans (by dsimp [L]; linarith))
          (abs_nonneg _) ((abs_nonneg _).trans (hM 0))))
    ((((continuous_const.add ((hQ_cont θ).log fun x ↦ (hQ_pos θ x).ne')).mul
      (((continuous_const.mul continuous_id).mul (hQd_cont θ)).add
        (continuous_const.mul (hQdd_cont θ))))).aestronglyMeasurable)
    (.of_forall fun x t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hlog_bdd t x) (hdQ_bdd t x) (abs_nonneg _) hL0)
    ((((integrable_abs_gaussianReal 0 1).const_mul M₁).add (integrable_const M₂)).const_mul L)
    (.of_forall fun x t _ ↦ by
      have hQt := hasDerivAt_rotInterp_theta hh hM hM₁ hM₂ t x
      refine (hQt.mul (hQt.log (hQ_pos t x).ne')).congr_deriv ?_
      have hp : rotInterp t h x ≠ 0 := (hQ_pos t x).ne'
      field_simp; ring)).2
  let Ψ : ℝ → ℝ := fun x ↦ (1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv h) x
  have hΨ_deriv (x : ℝ) : HasDerivAt Ψ
      (cos θ * (rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x) +
        cos θ * ((1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv (deriv h)) x)) x := by
    have hlogx : HasDerivAt (fun u ↦ 1 + Real.log (rotInterp θ h u))
        (cos θ * rotInterp θ (deriv h) x / rotInterp θ h x) x := by
      simpa using ((hasDerivAt_rotInterp_x hh1 hM hM₁ θ x).log (hQ_pos θ x).ne').const_add 1
    exact (hlogx.mul (hasDerivAt_rotInterp_x hhd1 hM₁ hM₂ θ x)).congr_deriv (by ring)
  have hΨ_x_int : Integrable (fun x ↦ x * Ψ x) (gaussianReal 0 1) := by
    refine ((integrable_abs_gaussianReal 0 1).const_mul (L * M₁)).mono'
      (((continuous_id.mul ((continuous_const.add
        ((hQ_cont θ).log fun x ↦ (hQ_pos θ x).ne')).mul (hQd_cont θ)))).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (L * M₁)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hlog_bdd θ x) (abs_rotInterp_le hM₁ θ x) (abs_nonneg _) hL0) (abs_nonneg _)
  have hΨ_d_eq : deriv Ψ = fun x ↦
      cos θ * (rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x) +
        cos θ * ((1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv (deriv h)) x) :=
    funext fun x ↦ (hΨ_deriv x).deriv
  have hint_fisher := integrable_rotInterp_fisher hh1 hε hlow hM hM₁ θ
  have hint_second : Integrable
      (fun x ↦ (1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv (deriv h)) x)
      (gaussianReal 0 1) :=
    Integrable.of_bound
      (((continuous_const.add ((hQ_cont θ).log fun x ↦ (hQ_pos θ x).ne')).mul
        (hQdd_cont θ))).aestronglyMeasurable (L * M₂) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hlog_bdd θ x) (abs_rotInterp_le hM₂ θ x) (abs_nonneg _) hL0)
  have hibp := integral_mul_eq_integral_deriv_gaussianReal Ψ
    (fun x ↦ (hΨ_deriv x).differentiableAt) hΨ_x_int
    (by rw [hΨ_d_eq]; exact (hint_fisher.const_mul (cos θ)).add (hint_second.const_mul (cos θ)))
  rw [hΨ_d_eq, integral_add (hint_fisher.const_mul (cos θ)) (hint_second.const_mul (cos θ)),
    integral_const_mul, integral_const_mul] at hibp
  refine hJ.congr_deriv ?_
  have hrewrite : (fun x ↦ (1 + Real.log (rotInterp θ h x)) * dQ θ x) =
      fun x ↦ (-sin θ) * (x * Ψ x) + (sin θ * cos θ) *
        ((1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv (deriv h)) x) :=
    funext fun x ↦ by dsimp [dQ, Ψ]; ring
  rw [hrewrite, integral_add (hΨ_x_int.const_mul _) (hint_second.const_mul _),
    integral_const_mul, integral_const_mul, hibp]
  simp only [rotInterp]; ring

/-- **1D Gaussian Fisher-information bound**: for any `C²` bounded function `h : ℝ → ℝ` satisfying
`ε ^ 2 ≤ h z` (`0 < ε`) with uniformly bounded first and second derivatives,
`(gaussianReal 0 1).entropy h ≤ (1 / 2) * ∫ x, deriv h x ^ 2 / h x ∂(gaussianReal 0 1)`. -/
theorem entropy_le_half_integral_deriv_sq_div_gaussianReal {h : ℝ → ℝ} {ε M M₁ M₂ : ℝ}
    (hh : ContDiff ℝ 2 h) (hε : 0 < ε) (hlow : ∀ z, ε ^ 2 ≤ h z) (hM : ∀ z, |h z| ≤ M)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) :
    (gaussianReal 0 1).entropy h ≤ (1 / 2 : ℝ) * ∫ x, deriv h x ^ 2 / h x ∂gaussianReal 0 1 := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  let J : ℝ → ℝ := fun θ ↦ ∫ x, rotInterp θ h x * Real.log (rotInterp θ h x) ∂gaussianReal 0 1
  let I : ℝ := ∫ z, deriv h z ^ 2 / h z ∂gaussianReal 0 1
  have hF_cont : Continuous fun z ↦ deriv h z ^ 2 / h z :=
    ((hh1.continuous_deriv le_rfl).pow 2).div hh.continuous fun z ↦
      (lt_of_lt_of_le (sq_pos_of_pos hε) (hlow z)).ne'
  have hF_bdd : ∀ z, |deriv h z ^ 2 / h z| ≤ M₁ ^ 2 / ε ^ 2 := fun z ↦ by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (le_trans (sq_nonneg ε) (hlow z)))]
    exact div_le_div₀ (sq_nonneg M₁)
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hM₁ z) 2))
      (sq_pos_of_pos hε) (hlow z)
  have hcs (θ x : ℝ) :
      rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x ≤
        rotInterp θ (fun z ↦ deriv h z ^ 2 / h z) x := by
    rw [div_le_iff₀
      (lt_of_lt_of_le (sq_pos_of_pos hε) (le_rotInterp_of_le hh.continuous hM hlow θ x))]
    let A : ℝ → ℝ := fun y ↦ deriv h (cos θ * x + sin θ * y) / √(h (cos θ * x + sin θ * y))
    let B : ℝ → ℝ := fun y ↦ √(h (cos θ * x + sin θ * y))
    have hAB (y : ℝ) : A y * B y = deriv h (cos θ * x + sin θ * y) :=
      div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_lt_of_le (sq_pos_of_pos hε) (hlow _)))
    have hA2 (y : ℝ) :
        A y ^ 2 = deriv h (cos θ * x + sin θ * y) ^ 2 / h (cos θ * x + sin θ * y) := by
      dsimp [A]; rw [div_pow, Real.sq_sqrt (le_trans (sq_nonneg ε) (hlow _))]
    have hB2 (y : ℝ) : B y ^ 2 = h (cos θ * x + sin θ * y) :=
      Real.sq_sqrt (le_trans (sq_nonneg ε) (hlow _))
    have hlin : Continuous fun y : ℝ ↦ cos θ * x + sin θ * y := by fun_prop
    have hAm : MemLp A 2 (gaussianReal 0 1) := MemLp.of_bound
      ((((hh1.continuous_deriv le_rfl).comp hlin).div
        (Real.continuous_sqrt.comp (hh.continuous.comp hlin))
        fun _ ↦ (Real.sqrt_pos.mpr
          (lt_of_lt_of_le (sq_pos_of_pos hε) (hlow _))).ne').aestronglyMeasurable) (M₁ / ε)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact div_le_div₀ ((abs_nonneg _).trans (hM₁ 0)) (hM₁ _) hε
          (by simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt (hlow _)))
    have hBm : MemLp B 2 (gaussianReal 0 1) := MemLp.of_bound
      (Real.continuous_sqrt.comp (hh.continuous.comp hlin)).aestronglyMeasurable √M
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hM _)))
    simpa only [rotInterp, hAB, hA2, hB2] using
      TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hAm hBm
  have hfisher_le (θ : ℝ) :
      ∫ x, rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x ∂gaussianReal 0 1 ≤ I :=
    (integral_mono (integrable_rotInterp_fisher hh1 hε hlow hM hM₁ θ)
      (Integrable.of_bound (continuous_rotInterp hF_cont hF_bdd θ).aestronglyMeasurable
        (M₁ ^ 2 / ε ^ 2) (.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using abs_rotInterp_le hF_bdd θ x)) (hcs θ)).trans_eq
      (integral_rotInterp_eq hF_cont ⟨_, hF_bdd⟩ θ)
  let Φ : ℝ → ℝ := fun θ ↦ J θ + I * sin θ ^ 2 / 2
  have hΦ_deriv (θ : ℝ) : HasDerivAt Φ
      (sin θ * cos θ *
        (I - ∫ x, rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x ∂gaussianReal 0 1)) θ := by
    have h1 := hasDerivAt_integral_rotInterp_mul_log hh hε hlow hM hM₁ hM₂ θ
    have h2 : HasDerivAt (fun t ↦ I * sin t ^ 2 / 2) (I * sin θ * cos θ) θ :=
      (((hasDerivAt_sin θ).pow 2).const_mul I |>.div_const 2).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by simp only [rotInterp]; ring)
  have hΦ_mono : MonotoneOn Φ (Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun θ _ ↦ (hΦ_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hΦ_deriv θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [(hΦ_deriv θ).deriv, interior_Icc] at *
    exact mul_nonneg (mul_nonneg
      (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos]))
      (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩))
      (sub_nonneg.mpr (hfisher_le θ))
  have hmono := hΦ_mono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], le_rfl⟩
    (by linarith [pi_pos])
  have hJ0 : J 0 = ∫ x, h x * Real.log (h x) ∂gaussianReal 0 1 := by simp [J, rotInterp]
  have hJpi : J (π / 2) =
      (∫ x, h x ∂gaussianReal 0 1) * Real.log (∫ x, h x ∂gaussianReal 0 1) := by
    simp [J, rotInterp]
  simp only [Φ, hJ0, hJpi, sin_zero, sin_pi_div_two] at hmono
  rw [Measure.entropy_def]; linarith

end RotationInterpolation

end ProbabilityTheory
