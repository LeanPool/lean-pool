/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Transporting a density under an interval reparametrization

Source: §2.3, lines 243–249 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This is the measure-theoretic change-of-variables step in the source edge comparison.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Hilbert16

/-- A differentiable bijection of the open unit interval transports the arc density by the
absolute Jacobian. Neither endpoint values nor boundedness of the density are needed.

Source: §2.3, lines 243–249, expanded using Mathlib's one-dimensional Jacobian formula.
Proof: test the two measures on an arbitrary measurable nonnegative function. Expand each
pushforward integral and each density integral. Apply change of variables to the product of
rho with the test function along g. The curve identity identifies the two resulting integrands.
-/
theorem map_arc_density_reparametrization
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {f g : ℝ → E} {ρ φ : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1)) (hg : ContinuousOn g (Ioo 0 1))
    (hρ : ContinuousOn ρ (Ioo 0 1))
    (hφ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (deriv φ r) r)
    (hφbij : BijOn φ (Ioo 0 1) (Ioo 0 1))
    (hw : ContinuousOn (fun r ↦ ρ (φ r) * |deriv φ r|) (Ioo 0 1))
    (hcurve : ∀ r ∈ Ioo (0 : ℝ) 1, f r = g (φ r)) :
    Measure.map f ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun r ↦ ENNReal.ofReal (ρ (φ r) * |deriv φ r|))) =
    Measure.map g ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun r ↦ ENNReal.ofReal (ρ r))) := by
  have hfm := hf.aemeasurable (μ := volume) measurableSet_Ioo
  have hgm := hg.aemeasurable (μ := volume) measurableSet_Ioo
  have hρm := hρ.aemeasurable (μ := volume) measurableSet_Ioo
  have hwm := hw.aemeasurable (μ := volume) measurableSet_Ioo
  apply Measure.ext_of_lintegral
  intro k hk
  rw [lintegral_map' hk.aemeasurable
      (hfm.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_map' hk.aemeasurable
      (hgm.mono_ac (withDensity_absolutelyContinuous _ _))]
  erw [lintegral_withDensity_eq_lintegral_mul₀ hwm.ennreal_ofReal (hk.comp_aemeasurable hfm),
    lintegral_withDensity_eq_lintegral_mul₀ hρm.ennreal_ofReal (hk.comp_aemeasurable hgm)]
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r hr ↦ (hφ r hr).hasDerivWithinAt) hφbij.injOn
    (fun r ↦ ENNReal.ofReal (ρ r) * k (g r))
  rw [hφbij.image_eq] at hcov
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hcov]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  simp only [hcurve r hr]
  rw [mul_comm (ρ (φ r)), ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

end Hilbert16
