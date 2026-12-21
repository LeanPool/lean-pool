/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.Scheffe
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! A total-variation consequence of Scheffé's lemma for probability measures. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws

private theorem toSignedMeasure_eq_withDensityᵥ_of_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : ProbabilityMeasure X}
    {f : X → ℝ} (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    (hd : (P : Measure X) = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (P : Measure X).toSignedMeasure = μ.withDensityᵥ f := by
  ext A hA
  rw [Measure.toSignedMeasure_apply_measurable hA, measureReal_def, hd, withDensity_apply _ hA,
    withDensityᵥ_apply hf hA,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_restrict_of_ae hn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hn))]

/-- For probability laws with nonnegative densities relative to one measure, a.e.
pointwise density convergence implies convergence of the full signed variation mass. -/
theorem tendsto_totalVariation_of_ae_tendsto_density
    {X : Type*} [MeasurableSpace X] :
    ∀ (μ : Measure X) (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X)
      (f : ℕ → X → ℝ) (g : X → ℝ),
      (∀ n, Integrable (f n) μ) → Integrable g μ →
      (∀ n, 0 ≤ᵐ[μ] f n) → 0 ≤ᵐ[μ] g →
      (∀ n, (P n : Measure X) = μ.withDensity (fun x ↦ ENNReal.ofReal (f n x))) →
      (Q : Measure X) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) →
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) →
      Tendsto (fun n ↦ (((P n : Measure X).toSignedMeasure -
        (Q : Measure X).toSignedMeasure).totalVariation univ)) atTop (𝓝 0) := by
  intro μ P Q f g hf hg hfn hgn hP hQ h_lim
  have h_real (W : ProbabilityMeasure X) {p : X → ℝ} (hp : Integrable p μ)
      (hn : 0 ≤ᵐ[μ] p)
      (hd : (W : Measure X) = μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) :
      (∫ x, p x ∂μ) = 1 := by
    have h_signed := congrArg (fun v : SignedMeasure X ↦ v univ)
      (toSignedMeasure_eq_withDensityᵥ_of_integrable hp hn hd)
    rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def,
      measure_univ, ENNReal.toReal_one, withDensityᵥ_apply hp MeasurableSet.univ,
      Measure.restrict_univ] at h_signed
    exact h_signed.symm
  have h_mass : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    simpa only [h_real Q hg hgn hQ, fun n ↦ h_real (P n) (hf n) (hfn n) (hP n)]
      using (tendsto_const_nhds (x := (1 : ℝ)))
  have h_scheffe := tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
    μ f g hf hg hfn hgn h_lim h_mass
  have h_compare (n : ℕ) : (((P n : Measure X).toSignedMeasure -
      (Q : Measure X).toSignedMeasure).totalVariation univ) =
      ENNReal.ofReal (∫ x, |f n x - g x| ∂μ) := by
    rw [toSignedMeasure_eq_withDensityᵥ_of_integrable (hf n) (hfn n) (hP n),
      toSignedMeasure_eq_withDensityᵥ_of_integrable hg hgn hQ,
      ← withDensityᵥ_sub' (hf n) hg, SignedMeasure.totalVariation_eq_variation,
      Measure.variation_withDensityᵥ (f := fun x ↦ f n x - g x) ((hf n).sub hg),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa only [Real.norm_eq_abs] using
      (ofReal_integral_norm_eq_lintegral_eNorm (f := fun x ↦ f n x - g x) ((hf n).sub hg)).symm
  simp_rw [h_compare]
  have h_ofReal : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt
  exact h_ofReal.comp h_scheffe.2

end PathLaws
