/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.Incoh.DominatedFourierMixture

/-!
# Joint integrability from an actual uniform physical L¹ bound

This conditional transport lemma discharges the Fubini typing obligation
from measurable spectral amplitudes and physical kernel L¹ control.
-/

public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace WaveTurbulence.Incoh

/-- A finite physical L¹ envelope makes the amplitude-weighted family jointly integrable. -/
theorem integrable_amplitude_mul_family_of_uniformL1 {r : ℕ} {U : Type*} [MeasurableSpace U]
    (μ : Measure U) [SFinite μ] (A : U → ℂ) (hA : StronglyMeasurable A) (hiA : Integrable A μ)
    (K : (Fin r → ℝ) → U → ℂ)
    (hK : StronglyMeasurable (fun z : (Fin r → ℝ) × U => K z.1 z.2))
    (hiK : ∀ u, Integrable (fun t => K t u))
    {M : ℝ≥0∞} (hM : M < ⊤) (hb : ∀ u, eLpNorm (fun t => K t u) 1 ≤ M) :
    Integrable (fun z : (Fin r → ℝ) × U => A z.2 * K z.1 z.2) (volume.prod μ) := by
  have hm : StronglyMeasurable (fun z : (Fin r → ℝ) × U => A z.2 * K z.1 z.2) :=
    (hA.comp_measurable measurable_snd).mul hK
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [lintegral_prod _ hm.eNorm.aemeasurable,
    lintegral_lintegral_swap hm.eNorm.aemeasurable]
  have hinner (u : U) : (∫⁻ t : Fin r → ℝ, ‖A u * K t u‖ₑ) ≤ ‖A u‖ₑ * M := by
    simp only [eNorm_mul]
    have hKu : Measurable (fun t : Fin r → ℝ => ‖K t u‖ₑ) :=
      (hK.comp_measurable (g := fun t : Fin r → ℝ => (t, u))
        (measurable_id.prodMk measurable_const)).measurable.eNorm
    rw [lintegral_const_mul _ hKu]
    apply mul_le_mul' le_rfl
    rw [← eLpNorm_one_eq_lintegral_eNorm (hiK u).aestronglyMeasurable]
    exact hb u
  apply (lintegral_mono hinner).trans_lt
  rw [lintegral_mul_const _ hA.measurable.eNorm]
  exact ENNReal.mul_lt_top (hasFiniteIntegral_iff_eNorm.mp hiA.hasFiniteIntegral) hM

end WaveTurbulence.Incoh
