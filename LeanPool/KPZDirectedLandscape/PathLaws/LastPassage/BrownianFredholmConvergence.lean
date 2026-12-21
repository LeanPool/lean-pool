/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmControls
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Brownian fredholm convergence -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace PathLaws

/-- The separable determinant envelope is integrable on the literal finite
product measure, and its integral is the corresponding power. This is the
product-integral step for `abs_det_le_of_separable_entries`. -/
theorem integrable_fredholm_separable_envelope {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (w : X → ℝ)
    (hw : Integrable (fun x => w x ^ 2) μ) (m : ℕ) (C : ℝ) :
    Integrable (fun x : Fin m → X => (Real.sqrt m * C) ^ m * ∏ i, w (x i) ^ 2)
        (Measure.pi (fun _ => μ)) ∧
      (∫ x : Fin m → X, (Real.sqrt m * C) ^ m * ∏ i, w (x i) ^ 2
        ∂(Measure.pi (fun _ => μ))) =
        (Real.sqrt m * C) ^ m * (∫ x, w x ^ 2 ∂μ) ^ m := by
  -- Finite products of the square-integrable weights are integrable.
  have hi : Integrable (fun x : Fin m → X => ∏ i, w (x i) ^ 2)
      (Measure.pi (fun _ => μ)) := Integrable.fin_nat_prod (fun _ => hw)
  refine ⟨hi.const_mul _, ?_⟩
  -- Fubini identifies the product integral, including the empty product.
  rw [integral_const_mul, integral_fintype_prod_eq_pow (ι := Fin m) (fun x => w x ^ 2)]
  simp

/-- The determinant associated with a measurable kernel is integrable under
`abs_det_le_of_separable_entries` and the product-integral estimate. -/
theorem integrable_fredholm_determinant {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ)
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (w : X → ℝ) (hwpos : ∀ x, 0 < w x)
    (hw : Integrable (fun x => w x ^ 2) μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x y, |K x y| ≤ C * w x * w y) (m : ℕ) :
    Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi (fun _ => μ)) := by
  -- Coordinate evaluations make the determinant measurable.
  have hm : Measurable (fun x : Fin m → X =>
      (Matrix.of fun i j => K (x i) (x j)).det) := by
    apply (continuous_id.matrix_det.measurable).comp
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable (fun x : Fin m → X => K (x i) (x j))
    exact hK.comp (show Measurable (fun x : Fin m → X => (x i, x j)) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  -- Dominate the determinant by the integrable separable envelope.
  apply (integrable_fredholm_separable_envelope μ w hw m C).1.mono' hm.aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs] using
    (abs_det_le_of_separable_entries (Matrix.of fun i j => K (x i) (x j))
      (fun i => w (x i)) (fun i => hwpos (x i)) hC (fun i j => hbound (x i) (x j)))

/-- Each Fredholm coefficient is bounded by the summable Hadamard sequence
from `summable_fredholm_hadamard`, with the integrated separable weight. -/
theorem abs_fredholm_coefficient_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ)
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (w : X → ℝ) (hwpos : ∀ x, 0 < w x)
    (hw : Integrable (fun x => w x ^ 2) μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x y, |K x y| ≤ C * w x * w y) (m : ℕ) :
    Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi (fun _ => μ)) ∧
    |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det
        ∂(Measure.pi (fun _ => μ))| ≤
      (Real.sqrt m * (C * ∫ x, w x ^ 2 ∂μ)) ^ m / m.factorial := by
  -- Establish integrability before integrating the pointwise envelope.
  refine ⟨integrable_fredholm_determinant μ K hK w hwpos hw C hC hbound m, ?_⟩
  have he := integrable_fredholm_separable_envelope μ w hw m C
  have hd : |∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det
      ∂(Measure.pi (fun _ => μ))| ≤
      (Real.sqrt m * C)^m * (∫ x, w x ^ 2 ∂μ)^m := by
    have h := norm_integral_le_of_norm_le (f := fun x : Fin m → X => (Matrix.of fun i j => K (x i)
      (x j)).det) he.1 (Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using
        (abs_det_le_of_separable_entries (Matrix.of fun i j => K (x i) (x j))
          (fun i => w (x i)) (fun i => hwpos (x i)) hC (fun i j => hbound (x i) (x j)))))
    simpa only [Real.norm_eq_abs, he.2] using h
  -- The alternating sign has unit absolute value.
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  rw [show Real.sqrt (m : ℝ) * (C * ∫ x, w x ^ 2 ∂μ) =
      (Real.sqrt m * C) * (∫ x, w x ^ 2 ∂μ) by ring, mul_pow]
  have hf : (0 : ℝ) < m.factorial := by positivity
  simpa only [one_mul, div_mul_eq_mul_div] using div_le_div_of_nonneg_right hd hf.le

/-- Pointwise kernel convergence gives convergence of each determinant integral
by the envelope in `integrable_fredholm_separable_envelope`. -/
theorem tendsto_fredholm_determinant_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (Kn : ℕ → X → X → ℝ) (K : X → X → ℝ)
    (hKn : ∀ n, Measurable (fun p : X × X => Kn n p.1 p.2))
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (w : X → ℝ) (hwpos : ∀ x, 0 < w x)
    (hw : Integrable (fun x => w x ^ 2) μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, ∀ x y, |Kn n x y| ≤ C * w x * w y)
    (hlim : ∀ x y, Tendsto (fun n => Kn n x y) atTop (𝓝 (K x y))) (m : ℕ) :
    Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi (fun _ => μ)) ∧
    (∀ᶠ n in atTop, Integrable
      (fun x : Fin m → X => (Matrix.of fun i j => Kn n (x i) (x j)).det)
      (Measure.pi (fun _ => μ))) ∧
    Tendsto (fun n => ∫ x : Fin m → X,
      (Matrix.of fun i j => Kn n (x i) (x j)).det ∂(Measure.pi (fun _ => μ)))
      atTop (𝓝 (∫ x : Fin m → X,
        (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi (fun _ => μ)))) := by
  -- The limit inherits the envelope and all determinants in the tail are integrable.
  have hKbound : ∀ x y, |K x y| ≤ C * w x * w y := by
    intro x y
    apply le_of_tendsto (hlim x y).abs
    filter_upwards [hbound] with n hn
    exact hn x y
  refine ⟨integrable_fredholm_determinant μ K hK w hwpos hw C hC hKbound m, ?_, ?_⟩
  · filter_upwards [hbound] with n hn
    exact integrable_fredholm_determinant μ (Kn n) (hKn n) w hwpos hw C hC hn m
  -- Use the common separable envelope on the literal product measure.
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : Fin m → X => (Real.sqrt m * C)^m * ∏ i, w (x i)^2)
  · filter_upwards [hbound] with n hn
    exact (integrable_fredholm_determinant μ (Kn n) (hKn n) w hwpos hw C hC hn
      m).aestronglyMeasurable
  · filter_upwards [hbound] with n hn
    exact Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using
        (abs_det_le_of_separable_entries (Matrix.of fun i j => Kn n (x i) (x j))
          (fun i => w (x i)) (fun i => hwpos (x i)) hC (fun i j => hn (x i) (x j))))
  · exact (integrable_fredholm_separable_envelope μ w hw m C).1
  · -- Each matrix entry converges, so continuity transfers the limit to determinants.
    apply Eventually.of_forall
    intro x
    apply (continuous_id.matrix_det.continuousAt.tendsto).comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact hlim (x i) (x j)

/-- Fredholm expansions converge under a common eventual separable envelope,
by `tendsto_fredholm_determinant_integral` and
`summable_fredholm_hadamard`. Pointwise convergence includes diagonal tuples. -/
theorem tendsto_fredholm_expansion {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (Kn : ℕ → X → X → ℝ) (K : X → X → ℝ)
    (hKn : ∀ n, Measurable (fun p : X × X => Kn n p.1 p.2))
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (w : X → ℝ) (hwpos : ∀ x, 0 < w x) (_hwmeas : Measurable w)
    (hw : Integrable (fun x => w x ^ 2) μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, ∀ x y, |Kn n x y| ≤ C * w x * w y)
    (hlim : ∀ x y, Tendsto (fun n => Kn n x y) atTop (𝓝 (K x y))) :
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi (fun _ => μ))) ∧
    (∀ᶠ n in atTop, ∀ m, Integrable
      (fun x : Fin m → X => (Matrix.of fun i j => Kn n (x i) (x j)).det)
      (Measure.pi (fun _ => μ))) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det
        ∂(Measure.pi (fun _ => μ))|) ∧
    (∀ᶠ n in atTop, Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => Kn n (x i) (x j)).det
        ∂(Measure.pi (fun _ => μ))|)) ∧
    Tendsto (fun n => ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => Kn n (x i) (x j)).det
        ∂(Measure.pi (fun _ => μ))) atTop
      (𝓝 (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det
          ∂(Measure.pi (fun _ => μ)))) := by
  -- The pointwise limit inherits the same envelope, including on the diagonal.
  have hKbound : ∀ x y, |K x y| ≤ C * w x * w y := by
    intro x y
    apply le_of_tendsto (hlim x y).abs
    filter_upwards [hbound] with n hn
    exact hn x y
  -- Integrability holds for the limit and the uniformly bounded tail.
  have hKi := fun m => integrable_fredholm_determinant μ K hK w hwpos hw C hC hKbound m
  have hNi : ∀ᶠ n in atTop, ∀ m, Integrable
      (fun x : Fin m → X => (Matrix.of fun i j => Kn n (x i) (x j)).det)
      (Measure.pi (fun _ => μ)) := by
    filter_upwards [hbound] with n hn
    exact fun m => integrable_fredholm_determinant μ (Kn n) (hKn n) w hwpos hw C hC hn m
  have hW : 0 ≤ ∫ x, w x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hs := summable_fredholm_hadamard (C * ∫ x, w x ^ 2 ∂μ) (mul_nonneg hC hW)
  -- The common coefficient majorant sums absolutely for the limit and tail.
  have hks := hs.of_norm_bounded (f := fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det
        ∂(Measure.pi (fun _ => μ))|) (fun m => by
    simpa only [Real.norm_eq_abs, abs_abs] using
      (abs_fredholm_coefficient_le μ K hK w hwpos hw C hC hKbound m).2)
  have hns : ∀ᶠ n in atTop, Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => Kn n (x i) (x j)).det
        ∂(Measure.pi (fun _ => μ))|) := by
    filter_upwards [hbound] with n hn
    apply hs.of_norm_bounded
    intro m
    simpa only [Real.norm_eq_abs, abs_abs] using
      (abs_fredholm_coefficient_le μ (Kn n) (hKn n) w hwpos hw C hC hn m).2
  refine ⟨hKi, hNi, hks, hns, ?_⟩
  -- Apply dominated convergence for series to the coefficient limits.
  apply tendsto_tsum_of_dominated_convergence hs
  · intro m
    exact (tendsto_fredholm_determinant_integral μ Kn K hKn hK w hwpos hw C hC hbound hlim
      m).2.2.const_mul _
  · filter_upwards [hbound] with n hn
    intro m
    simpa only [Real.norm_eq_abs] using
      (abs_fredholm_coefficient_le μ (Kn n) (hKn n) w hwpos hw C hC hn m).2

end PathLaws
