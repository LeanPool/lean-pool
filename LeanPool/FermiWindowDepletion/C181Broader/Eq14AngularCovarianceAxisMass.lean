/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCountKernel
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalForwardShift
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Eq14 Angular Covariance Axis Mass -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace

namespace C181Broader

/-- Global characteristic coefficient of the true native cycle band. -/
@[expose] def eq14CycleBandIndicator {d : ℕ} (F : Set (PhysicalSpace d)) :
    PhysicalSpace d → ℂ :=
  (eq10CycleBand F).indicator (fun _ => 1)

/-- Literal angular covariance depends on the actual signed spatial difference. -/
theorem eq14_angular_count_covariance_sub {d : ℕ} (F : Set (PhysicalSpace d))
    (x y : PhysicalSpace d) :
    eq10AngularCountKernel F x y = eq10AngularCountKernel F 0 (y - x) := by
  simp only [eq10AngularCountKernel, zero_sub, neg_sub]

private theorem eq14_cycle_band_indicator_inverse {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : MeasurableSet F) (y : PhysicalSpace d) :
    (𝓕⁻ (eq14CycleBandIndicator F) : PhysicalSpace d → ℂ) y =
      ∫ p in eq10CycleBand F, (eq10PhysicalSynthesis d).amp p y := by
  rw [Real.fourierInv_eq', ← integral_indicator (eq10CycleBand_measurable_native hF)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change (eq10PhysicalSynthesis d).amp p y * eq14CycleBandIndicator F p =
    (eq10CycleBand F).indicator (fun q => (eq10PhysicalSynthesis d).amp q y) p
  by_cases hp : p ∈ eq10CycleBand F
  · simp [eq14CycleBandIndicator, hp]
  · simp [eq14CycleBandIndicator, hp]

/-- The signed zero-axis angular covariance is the conjugate of the ordinary
positive inverse Fourier wave of the actual cycle-band indicator. -/
theorem eq14_angular_covariance_axis_fourier {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : MeasurableSet F) (y : PhysicalSpace d) :
    eq10AngularCountKernel F 0 y =
      conj ((𝓕⁻ (eq14CycleBandIndicator F) : PhysicalSpace d → ℂ) y) := by
  rw [← eq10True_observation_angular, eq14_cycle_band_indicator_inverse F hF y, ← integral_conj]
  unfold C182TriadOp.Kernel.observationKernel
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  have h : (eq10PhysicalSynthesis d).amp p 0 = 1 := by
    change Complex.exp (↑(2 * Real.pi * inner ℝ p (0 : PhysicalSpace d)) * Complex.I) = 1
    simp
  change (eq10PhysicalSynthesis d).amp p 0 * conj ((eq10PhysicalSynthesis d).amp p y) =
    conj ((eq10PhysicalSynthesis d).amp p y)
  rw [h, one_mul]

/-- Singular covariance energy on the whole plane is exactly the true
cycle-band volume. This gives the integrable dominating function in Eq. (48). -/
theorem eq14_angular_covariance_axis_mass {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : MeasurableSet F) [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] :
    Integrable (fun y => ‖eq10AngularCountKernel F 0 y‖ ^ 2) volume ∧
      (∫ y, ‖eq10AngularCountKernel F 0 y‖ ^ 2) = volume.real (eq10CycleBand F) := by
  let Q := eq10CycleBand F
  let f := eq14CycleBandIndicator F
  have hQ : MeasurableSet Q := eq10CycleBand_measurable_native hF
  have hi : Integrable f (volume : Measure (PhysicalSpace d)) :=
    (integrable_indicator_iff hQ).2 (integrable_const _)
  have h2 : MemLp f 2 (volume : Measure (PhysicalSpace d)) :=
    (memLp_indicator_iff_restrict hQ.nullMeasurableSet).2 (memLp_const 1)
  have hAxis (y : PhysicalSpace d) :
      ‖eq10AngularCountKernel F 0 y‖ ^ 2 = ‖(𝓕⁻ f : PhysicalSpace d → ℂ) y‖ ^ 2 := by
    rw [eq14_angular_covariance_axis_fourier F hF, Complex.norm_conj]
  have hInv : MemLp (𝓕⁻ f : PhysicalSpace d → ℂ) 2 volume := by
    let u := h2.toLp f
    have hu : Integrable (⇑u) volume := hi.congr h2.coeFn_toLp.symm
    have hMem : MemLp (𝓕⁻ (⇑u) : PhysicalSpace d → ℂ) 2 volume :=
      (eq10Classical_inverse_global_mass u hu).1
    have he : (𝓕⁻ (⇑u) : PhysicalSpace d → ℂ) = 𝓕⁻ f :=
      funext (fun y => Real.fourierInv_congr_ae h2.coeFn_toLp y)
    rw [← he]
    exact hMem
  refine ⟨(hInv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr
    (Eventually.of_forall fun y => (hAxis y).symm), ?_⟩
  calc
    _ = ∫ y, ‖(𝓕⁻ f : PhysicalSpace d → ℂ) y‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall hAxis)
    _ = ∫ p, ‖f p‖ ^ 2 := eq10RawPlancherel_sq hi h2
    _ = ∫ p, Q.indicator (fun _ => (1 : ℝ)) p := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro p
      by_cases hp : p ∈ Q
      · simp [f, Q, eq14CycleBandIndicator, hp]
      · simp [f, Q, eq14CycleBandIndicator, hp]
    _ = _ := by
      rw [integral_indicator hQ, integral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply_univ]

end C181Broader
