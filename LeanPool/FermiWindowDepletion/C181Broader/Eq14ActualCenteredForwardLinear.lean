/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualCenteredForwardSpread
import all LeanPool.FermiWindowDepletion.C181Broader.ForwardSincSpectrum
import Mathlib.Tactic.Ring

/-! # Eq14 Actual Centered Forward Linear -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal FourierTransform

namespace C181Broader

private theorem eq14_centered_density_add {d : ℕ} (b R h q L : ℝ)
    (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a a' : (Fin d → ℤ) → ℂ)
    (x : PhysicalSpace d) :
    eq14ActualCenteredForwardDensity b R h q L k K (a + a') x =
      eq14ActualCenteredForwardDensity b R h q L k K a x +
        eq14ActualCenteredForwardDensity b R h q L k K a' x := by
  simp only [eq14ActualCenteredForwardDensity, forwardSpreadDensity, physicalForwardCoefficients,
    Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem eq14_centered_density_smul {d : ℕ} (b R h q L : ℝ)
    (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (α : ℂ) (a : (Fin d → ℤ) → ℂ)
    (x : PhysicalSpace d) :
    eq14ActualCenteredForwardDensity b R h q L k K (α • a) x =
      α * eq14ActualCenteredForwardDensity b R h q L k K a x := by
  simp only [eq14ActualCenteredForwardDensity, forwardSpreadDensity, physicalForwardCoefficients,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The original centered forward waves form a genuine linear map of
their physical mode coefficients, with no projection after construction. -/
@[expose] def eq14ActualCenteredForwardLinear {d : ℕ} (b R h q L : ℝ)
    (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) : ((Fin d → ℤ) → ℂ) →ₗ[ℂ] PhysicalL2 d where
  toFun := eq14ActualCenteredForwardWave b R h q L k K
  map_add' a a' := by
    apply (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [eq14_actual_centered_forward_wave_frequency b R h q L k K (a + a'),
      eq14_actual_centered_forward_wave_frequency b R h q L k K a,
      eq14_actual_centered_forward_wave_frequency b R h q L k K a',
      Lp.coeFn_add ((Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ)
        (eq14ActualCenteredForwardWave b R h q L k K a))
        ((Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ)
          (eq14ActualCenteredForwardWave b R h q L k K a'))] with x hx hy hz hh
    rw [hx, hh, Pi.add_apply, hy, hz]
    exact eq14_centered_density_add b R h q L k K a a' x
  map_smul' α a := by
    apply (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).injective
    rw [map_smul]
    apply Lp.ext
    filter_upwards [eq14_actual_centered_forward_wave_frequency b R h q L k K (α • a),
      eq14_actual_centered_forward_wave_frequency b R h q L k K a,
      Lp.coeFn_smul α ((Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ)
        (eq14ActualCenteredForwardWave b R h q L k K a))] with x hx hy hh
    simp only [RingHom.id_apply]
    rw [hx, hh, Pi.smul_apply, smul_eq_mul, hy]
    exact eq14_centered_density_smul b R h q L k K α a x

/-- Linear coefficient insertion from the actual finite selected frequency
set; outside the set the coefficient is identically zero. -/
@[expose] def eq14FiniteForwardCoefficients {d : ℕ} (K : Finset (Fin d → ℤ)) :
    (K → ℂ) →ₗ[ℂ] ((Fin d → ℤ) → ℂ) where
  toFun a j := if hj : j ∈ K then a ⟨j, hj⟩ else 0
  map_add' a a' := by
    funext j
    by_cases hj : j ∈ K <;> simp [hj]
  map_smul' t a := by
    funext j
    by_cases hj : j ∈ K <;> simp [hj]

/-- The original physical Gram coefficients read back exactly at each
selected mode, with no change to the coefficient normalization. -/
theorem eq14_finite_forward_coefficients_read {d : ℕ} (K : Finset (Fin d → ℤ)) (a : K → ℂ)
    (j : K) : eq14FiniteForwardCoefficients K a j = a j := by
  change (if hj : (j : Fin d → ℤ) ∈ K then a ⟨j, hj⟩ else 0) = a j
  exact dite_eq_left j.property

end C181Broader
