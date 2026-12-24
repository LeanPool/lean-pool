/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryKernelGaussianComplement
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

/-! # Airy kernel time decoupling -/

@[expose] public section

namespace PathLaws
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

private theorem tendsto_halfLine_laplace_integral_atTop_zero
    (g : ℝ → ℝ) (hg : Measurable g) (a : ℝ)
    (ha : IntegrableOn (fun x => Real.exp (-a * x) * |g x|) (Ioi (0 : ℝ))) :
    Tendsto (fun t : ℝ => ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) * g x)
      atTop (𝓝 0) := by
  -- The reference exponential dominates the integrand once t ≥ a.
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-t * x) * g x) (volume.restrict (Ioi (0 : ℝ))) := by
    intro t
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      hg).aestronglyMeasurable
  have hbound : ∀ᶠ t : ℝ in atTop,
      ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖Real.exp (-t * x) * g x‖ ≤ Real.exp (-a * x) * |g x| := by
    filter_upwards [eventually_ge_atTop a] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hexp : Real.exp (-t * x) ≤ Real.exp (-a * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (le_of_lt hx))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
  -- At each positive x the exponential tends to zero.
  have hlim : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun t : ℝ => Real.exp (-t * x) * g x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hexp : Tendsto (fun t : ℝ => Real.exp (-t * x)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun t : ℝ => t * x) atTop atTop :=
        tendsto_id.atTop_mul_const (show 0 < x from hx)
      have hneg : Tendsto (fun t : ℝ => -(t * x)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hmul
      rw [show (fun t : ℝ => Real.exp (-t * x)) =
        Real.exp ∘ (fun t : ℝ => -(t * x)) from by
          funext t
          simp only [Function.comp_apply, neg_mul]]
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.mul_const (g x)
  -- Dominated convergence passes this limit through the integral.
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun t x => Real.exp (-t * x) * g x)
    (f := fun _ => (0 : ℝ))
    (fun x => Real.exp (-a * x) * |g x|)
    (Filter.Eventually.of_forall hmeas) hbound ha hlim
  simpa using h

/-- The two literal spectral branches in the pinned Liao definition, as maintained in
`physical_airyContour_nonpositive_clock` and `physical_airyContour_positive_clock`,
are integrable for positive time and decay as the time difference tends to infinity. -/
theorem physical_airyContour_spectral_branches_decay (x y : ℝ) :
    let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ s : ℝ,
      (Complex.exp ((1 + (s : ℂ) * Complex.I)^3 / 3 -
        (u : ℂ) * (1 + (s : ℂ) * Complex.I))).re
    (∀ u : ℝ, Integrable (fun s : ℝ =>
      (Complex.exp ((1 + (s : ℂ) * Complex.I)^3 / 3 -
        (u : ℂ) * (1 + (s : ℂ) * Complex.I))).re)) ∧
    (∀ t : ℝ, 0 < t →
      IntegrableOn (fun z : ℝ => Real.exp (-t*z) * A (x+z) * A (y+z)) (Set.Ioi 0) ∧
      IntegrableOn (fun z : ℝ => Real.exp (t*z) * A (x+z) * A (y+z)) (Set.Iio 0)) ∧
    Tendsto (fun t : ℝ => ∫ z in Set.Ioi 0, Real.exp (-t*z) * A (x+z) * A (y+z))
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => -(∫ z in Set.Iio 0, Real.exp (t*z) * A (x+z) * A (y+z)))
      atTop (𝓝 0) := by
  dsimp only
  let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ s : ℝ,
    (Complex.exp ((1 + (s : ℂ) * Complex.I)^3 / 3 -
      (u : ℂ) * (1 + (s : ℂ) * Complex.I))).re
  -- The accepted branch certificates supply integrability at every positive time.
  have hp (t : ℝ) (ht : 0 < t) :
      IntegrableOn (fun z : ℝ => Real.exp (-t*z) * A (x+z) * A (y+z)) (Ioi 0) :=
    (physical_airyContour_nonpositive_clock (show -t ≤ 0 by linarith) x y).2.2.1
  have hn (t : ℝ) (ht : 0 < t) :
      IntegrableOn (fun z : ℝ => Real.exp (t*z) * A (x+z) * A (y+z)) (Iio 0) :=
    (physical_airyContour_positive_clock ht x y).2.2.1
  have hA : Measurable A := continuous_airyContour.2.measurable
  have hpabs : IntegrableOn (fun z : ℝ => Real.exp (-(1 : ℝ)*z) * |A (x+z) * A (y+z)|) (Ioi 0) := by
    have h := (hp 1 zero_lt_one).norm
    simpa only [IntegrableOn, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      using h
  -- Apply the rate-one dominated convergence certificate to the positive branch.
  have hpos := tendsto_halfLine_laplace_integral_atTop_zero
    (fun z => A (x+z) * A (y+z))
    ((hA.comp (by fun_prop)).mul (hA.comp (by fun_prop))) 1 hpabs
  have hnabs : IntegrableOn (fun z : ℝ => Real.exp (-(1 : ℝ)*z) * |A (x + -z) * A (y + -z)|) (Ioi 0)
    := by
    have h := (hn 1 zero_lt_one).norm
    have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding (f := fun z : ℝ => ‖Real.exp (1*z) *
        A (x+z) * A (y+z)‖) (s := Iio 0)
    have hr := he.mpr h
    simpa [IntegrableOn, Function.comp_def, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_assoc] using hr
  -- Reflect the negative-energy integral and apply the same rate-one lemma.
  have hneg := tendsto_halfLine_laplace_integral_atTop_zero
    (fun z => A (x + -z) * A (y + -z))
    ((hA.comp (by fun_prop)).mul (hA.comp (by fun_prop))) 1 hnabs
  refine ⟨(physical_airyContour_nonpositive_clock (show (0 : ℝ) ≤ 0 by rfl) x y).1,
    fun t ht => ⟨hp t ht, hn t ht⟩, ?_, ?_⟩
  · change Tendsto (fun t : ℝ => ∫ z in Ioi 0, Real.exp (-t*z) * A (x+z) * A (y+z)) atTop (𝓝 0)
    simpa only [mul_assoc] using hpos
  · change Tendsto (fun t : ℝ => -(∫ z in Iio 0, Real.exp (t*z) * A (x+z) * A (y+z))) atTop (𝓝 0)
    have heq (t : ℝ) : (∫ z in Ioi 0, Real.exp (-t*z) * (A (x + -z) * A (y + -z))) =
        ∫ z in Iio 0, Real.exp (t*z) * A (x+z) * A (y+z) := by
      have h := integral_comp_neg_Ioi 0 (fun z : ℝ => Real.exp (t*z) * A (x+z) * A (y+z))
      rw [integral_Iic_eq_integral_Iio] at h
      simpa [mul_assoc, neg_mul, mul_neg] using h
    simp_rw [heq] at hneg
    simpa using hneg.neg

end
end PathLaws
