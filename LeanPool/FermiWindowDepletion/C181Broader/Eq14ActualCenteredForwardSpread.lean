/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualForwardWindowIdentity
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalWindowReadback
import all LeanPool.FermiWindowDepletion.C181Broader.ForwardSincSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Eq14 Actual Centered Forward Spread -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace C181Broader

/-- The exact Fourier multiplier corresponding to a physical translation
of the original spread by c. Its magnitude is one, so support is unchanged. -/
@[expose] def eq14CenterPhase {d : ℕ} (c p : PhysicalSpace d) : ℂ :=
  Complex.exp (↑(-(2 * Real.pi * inner ℝ p c)) * Complex.I)

private theorem eq14_center_phase_cont {d : ℕ} (c : PhysicalSpace d) :
    Continuous (eq14CenterPhase c) := by unfold eq14CenterPhase; fun_prop

private theorem eq14_center_phase_norm {d : ℕ} (c p : PhysicalSpace d) :
    ‖eq14CenterPhase c p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem eq14_center_phase_integrable {d : ℕ} (c : PhysicalSpace d)
    {f : PhysicalSpace d → ℂ} (hf : Integrable f) :
    Integrable (fun p => eq14CenterPhase c p * f p) := by
  refine hf.mono ((eq14_center_phase_cont c).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by rw [norm_mul, eq14_center_phase_norm, one_mul]

private theorem eq14_center_phase_memLp {d : ℕ} (c : PhysicalSpace d)
    {f : PhysicalSpace d → ℂ} (hf : MemLp f 2) :
    MemLp (fun p => eq14CenterPhase c p * f p) 2 := by
  refine hf.of_le ((eq14_center_phase_cont c).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by rw [norm_mul, eq14_center_phase_norm, one_mul]

private theorem eq14_center_phase_inverse {d : ℕ} (c x : PhysicalSpace d)
    (f : PhysicalSpace d → ℂ) :
    (𝓕⁻ (fun p => eq14CenterPhase c p * f p) : PhysicalSpace d → ℂ) x =
      (𝓕⁻ f : PhysicalSpace d → ℂ) (x-c) := by
  simp only [Real.fourierInv_eq', smul_eq_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I) * (eq14CenterPhase c p * f p) =
    Complex.exp (↑(2 * Real.pi * inner ℝ p (x-c)) * Complex.I) * f p
  rw [← mul_assoc]
  unfold eq14CenterPhase
  rw [← Complex.exp_add]
  congr 2
  rw [inner_sub_right]
  push_cast
  ring

/-- Same original forward spread with physically shifted center:
only the authentic translated spectrum is supplied to the unitary inverse. -/
@[expose] def eq14ActualCenteredForwardDensity {d : ℕ} (b R h q L : ℝ)
    (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (p : PhysicalSpace d) : ℂ :=
  eq14CenterPhase (eq14PhysicalPeriodTranslate h k) p *
    forwardSpreadDensity (2 * q * h) L⁻¹ (eq14ForwardSincA b R)
      (eq14ForwardSincIndex R) (eq14ForwardSincNormalizer b R) K
      (physicalForwardCoefficients L⁻¹ a) p

theorem eq14_actual_centered_forward_density_integrable {d : ℕ}
    (b R h q L : ℝ) (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    Integrable (eq14ActualCenteredForwardDensity b R h q L k K a) :=
  eq14_center_phase_integrable _ (forwardSpreadDensity_integrable _ _ _ _ _ _ _)

theorem eq14_actual_centered_forward_density_memLp {d : ℕ}
    (b R h q L : ℝ) (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    MemLp (eq14ActualCenteredForwardDensity b R h q L k K a) 2 :=
  eq14_center_phase_memLp _ (forwardSpreadDensity_memLp _ _ _ _ _ _ _)

/-- The exactly translated, actual frequency spread is the chosen L² trial
vector. It is not obtained by projecting a windowed proxy after the fact. -/
@[expose] def eq14ActualCenteredForwardWave {d : ℕ} (b R h q L : ℝ)
    (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) : PhysicalL2 d :=
  (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).symm
    ((eq14_actual_centered_forward_density_memLp b R h q L k K a).toLp
      (eq14ActualCenteredForwardDensity b R h q L k K a))

/-- On this exact trial vector, the native unitary Fourier coefficient is
the translated actual density, with no secondary synthesis model. -/
theorem eq14_actual_centered_forward_wave_frequency {d : ℕ}
    (b R h q L : ℝ) (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ⇑((Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ)
      (eq14ActualCenteredForwardWave b R h q L k K a)) =ᵐ[volume]
      eq14ActualCenteredForwardDensity b R h q L k K a := by
  unfold eq14ActualCenteredForwardWave
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (eq14_actual_centered_forward_density_memLp b R h q L k K a).coeFn_toLp

/-- If the zero-centered mode grid lies in the eroded true angular band
and its exact padding cube is inside F, translating the physical window
still produces a vector in the true cycle-frequency band of F. -/
theorem eq14_actual_centered_forward_density_support {d : ℕ}
    {b R h q L δ : ℝ} (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (Fminus F : Set (PhysicalSpace d)) (hr : 2 * Real.pi * b ≤ δ)
    (hBand : ∀ j ∈ K, (2 * Real.pi) • forwardCycleMode L⁻¹ j ∈ Fminus)
    (hPad : ∀ u ∈ Fminus, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ δ) → u + v ∈ F) :
    Function.support (eq14ActualCenteredForwardDensity b R h q L k K a) ⊆ eq10CycleBand F := by
  have hN : (0 : ℝ) < ((2*⌊R⌋₊+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*⌊R⌋₊+2)
  have he : ((eq14ForwardSincIndex R : ℝ) + 1) * eq14ForwardSincA b R = b := by
    unfold eq14ForwardSincIndex eq14ForwardSincA
    push_cast at hN ⊢
    field_simp [hN.ne']
    ring
  have hSupp := forwardSpreadDensity_angularSupport (2 * q * h) L⁻¹
    (eq14ForwardSincIndex R) (eq14ForwardSincNormalizer b R) K
    (physicalForwardCoefficients L⁻¹ a) Fminus F δ (by rwa [he]) hBand hPad
  intro p hp
  apply hSupp
  intro hp'
  apply hp
  rw [eq14ActualCenteredForwardDensity, hp', mul_zero]

/-- Actual L² trial and exact physical window energy agree almost
everywhere, at the unchanged center and with the unchanged Gram measure. -/
theorem eq14_actual_centered_forward_wave_energy {d : ℕ}
    {b R h q L : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (k : Fin d → ℤ) (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    (fun x => ENNReal.ofReal (‖eq14ActualCenteredForwardWave b R h q L k K a x‖^2)) =ᵐ[volume]
      eq14WideWindowPhysicalEnergy L (eq14PhysicalPeriodTranslate h k) K a
        (eq14ConcentricPhysicalSubcube h k q)
        (fun y => ENNReal.ofReal (eq14RealRadiusSincTensor b R y)) := by
  have ha : 0 < eq14ForwardSincA b R := by unfold eq14ForwardSincA; positivity
  have he := C182Rank.unitary_eq_classical_inverse_ae
    (eq14_actual_centered_forward_density_integrable b R h q L k K a)
    (eq14_actual_centered_forward_density_memLp b R h q L k K a)
  have hAE : ⇑(eq14ActualCenteredForwardWave b R h q L k K a) =ᵐ[volume]
      (𝓕⁻ (eq14ActualCenteredForwardDensity b R h q L k K a) : PhysicalSpace d → ℂ) := he
  filter_upwards [hAE] with x hx
  rw [hx]
  let G := forwardSpreadDensity (2 * q * h) L⁻¹ (eq14ForwardSincA b R)
    (eq14ForwardSincIndex R) (eq14ForwardSincNormalizer b R) K
    (physicalForwardCoefficients L⁻¹ a)
  let c := eq14PhysicalPeriodTranslate h k
  change ENNReal.ofReal (‖(𝓕⁻ (fun p => eq14CenterPhase c p * G p) : PhysicalSpace d → ℂ) x‖^2) = _
  rw [eq14_center_phase_inverse]
  have hOrig := forwardSpreadDensity_inverse (2 * q * h) L⁻¹ ha (eq14ForwardSincIndex R)
    (eq14ForwardSincNormalizer b R) K (physicalForwardCoefficients L⁻¹ a) (x-c)
  rw [show (𝓕⁻ G : PhysicalSpace d → ℂ) (x-c) = _ from hOrig]
  unfold eq14WideWindowPhysicalEnergy
  rw [eq14_native_positive_window_forward_readback hb hR, norm_mul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
  rfl

end C181Broader
