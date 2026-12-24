/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Thin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Translation of the complex Gaussian integral -/

public section
namespace Lieb.Shift
open MeasureTheory Real Finset
open scoped ENNReal

/-- The density multiplier for translation of a single standard complex Gaussian coordinate. -/
@[expose] noncomputable def density (w z : ℂ) :=
  ENNReal.ofReal (exp (‖z‖^2-‖z+w‖^2))

theorem density_one (w : ℂ) :
    (stdComplexGaussianOne.withDensity (density w)).map (fun z => z+w) = stdComplexGaussianOne := by
  have hf : Measurable fun z : ℂ => z+w := by fun_prop
  have hρ : Measurable fun z => ENNReal.ofReal (complexGaussianPDF z) := by
    unfold complexGaussianPDF; fun_prop
  have hτ : Measurable (density w) := by unfold density; fun_prop
  rw [stdComplexGaussianOne_eq_withDensity, ← withDensity_mul _ hρ hτ]
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA), withDensity_apply _ hA,
    ← lintegral_indicator (hf hA), ← lintegral_indicator hA]
  conv_rhs => rw [← lintegral_add_right_eq_self _ w]
  apply lintegral_congr
  intro z
  by_cases h : z+w ∈ A
  · rw [Set.indicator_of_mem (show z ∈ (fun z => z+w) ⁻¹' A from h), Set.indicator_of_mem h,
      Pi.mul_apply, density, ← ENNReal.ofReal_mul (by unfold complexGaussianPDF; positivity),
      complexGaussianPDF, complexGaussianPDF, mul_assoc, ← exp_add]
    congr 3
    ring
  · rw [Set.indicator_of_notMem (show z ∉ (fun z => z+w) ⁻¹' A from h), Set.indicator_of_notMem h]

variable {ι : Type} [Fintype ι]

/-- The product of Gaussian density multipliers under a coordinatewise translation. -/
@[expose] noncomputable def change (w z : ι → ℂ) :=
  ∏ i, exp (‖z i‖^2-‖z i+w i‖^2)

theorem translate (w : ι → ℂ) {F : (ι → ℂ) → ℝ} (hf : Measurable F)
    (hi : Integrable F (stdComplexGaussian ι)) :
    Integrable (fun z => change w z * F (z+w)) (stdComplexGaussian ι) ∧
    ∫ z, change w z * F (z+w) ∂stdComplexGaussian ι = ∫ z, F z ∂stdComplexGaussian ι := by
  let τ := fun i => density (w i)
  let μ := Measure.pi fun i => stdComplexGaussianOne.withDensity (τ i)
  have hm : ∀ i, Measurable (τ i) := by intro i; unfold τ density; fun_prop
  have hφi : ∀ i, Measurable fun z => z+w i := fun _ => by fun_prop
  have hfτ : ∀ i, IsFiniteMeasure (stdComplexGaussianOne.withDensity (τ i)) := fun i => by
    have : IsFiniteMeasure ((stdComplexGaussianOne.withDensity (τ i)).map fun z => z+w i) := by
      rw [density_one]; infer_instance
    exact Measure.isFiniteMeasure_of_map (hφi i).aemeasurable
  have : ∀ i, SigmaFinite ((stdComplexGaussianOne.withDensity (τ i)).map
      fun z => z+w i) := fun i => by rw [density_one]; infer_instance
  have hmap : μ.map (fun z => z+w) = stdComplexGaussian ι := by
    change (Measure.pi fun i => stdComplexGaussianOne.withDensity (τ i)).map
      (fun z i => z i + w i) = _
    rw [Measure.pi_map_pi fun i => (hφi i).aemeasurable]
    simp_rw [τ,density_one]
    rfl
  have hφ : Measurable (fun z => z+w) := by fun_prop
  have hμ : μ = (stdComplexGaussian ι).withDensity (fun z => ∏ i, τ i (z i)) :=
    pi_withDensity_eq hm
  have hτ : Measurable fun z : ι → ℂ => ∏ i, τ i (z i) := by unfold τ density; fun_prop
  have ht : ∀ᵐ z ∂stdComplexGaussian ι, ∏ i, τ i (z i) < ⊤ :=
    ae_of_all _ fun z => by simp [τ, density, ENNReal.prod_lt_top]
  have he (z : ι → ℂ) : (∏ i, τ i (z i)).toReal = change w z := by
    simp only [ENNReal.toReal_prod, τ, density, change, ENNReal.toReal_ofReal (exp_pos _).le]
  have hi' : Integrable (F ∘ (fun z => z+w)) μ :=
    (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mp (by rwa [hmap])
  rw [hμ, integrable_withDensity_iff_integrable_smul' hτ ht] at hi'
  constructor
  · simpa only [he, Function.comp_apply, smul_eq_mul] using hi'
  · conv_rhs => rw [← hmap, integral_map hφ.aemeasurable hf.aestronglyMeasurable,
      hμ, integral_withDensity_eq_integral_toReal_smul hτ ht]
    simp only [he, smul_eq_mul]

end Lieb.Shift
