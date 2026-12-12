/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativePhysicalTrialCut
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SynthesisConcentration
import Mathlib.Tactic.Linarith

/-! # Eq14 Actual Physical Band Trial Capture -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal FourierTransform Pointwise

namespace C181Broader

/-- The actual restricted frequency density of a global physical trial
coefficient. This is the input to the original plane synthesis operator. -/
@[expose] def eq14PhysicalBandRestriction {d : ℕ} (F : Set (PhysicalSpace d))
    (f : PhysicalL2 d) : Lp ℂ 2 (volume.restrict (eq10CycleBand F)) :=
  LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 (eq10CycleBand F) f

private theorem eq14_cut_norm_eq_restriction {d : ℕ}
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H) (u : PhysicalL2 d) :
    ‖eq14PhysicalCut H hH u‖ = ‖LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H u‖ := by
  unfold eq14PhysicalCut
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hH.nullMeasurableSet]
  rw [eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ H u)]

/-- Exact native G capture and defect for the true whole-plane L² trial:
the band-supported global Fourier coefficient is restricted to the
original F, and the original space mask is used on the physical inverse.
No independent operator or supplied defect model is introduced. -/
theorem eq14_actual_physical_band_trial_capture {d : ℕ} (F A : Set (PhysicalSpace d))
    (hF : MeasurableSet F) (hA : MeasurableSet A)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict A)]
    (f : PhysicalL2 d) (hf : ∀ᵐ y ∂volume, y ∉ eq10CycleBand F → f y = 0) :
    let u := (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).symm f
    let w := eq14PhysicalBandRestriction F f
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict A)
    ‖w‖^2 = ‖u‖^2 ∧ ‖w‖^2 - ‖G w‖^2 = ‖eq14PhysicalCut Aᶜ hA.compl u‖^2 := by
  intro u w G
  let Q := eq10CycleBand F
  have hQ : MeasurableSet Q := eq10CycleBand_measurable_native hF
  have hT : (LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Qᶜ f) = 0 := by
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ Qᶜ f,
      Lp.coeFn_zero ℂ 2 (volume.restrict Qᶜ), ae_restrict_of_ae hf, ae_restrict_mem hQ.compl]
        with x h₁ h₂ hf' hx
    change (0 : Lp ℂ 2 (volume.restrict Qᶜ)) x = (0 : ℂ) at h₂
    rw [h₁, h₂, hf' hx]
  have hn := physicalPlane_aperture_sq_split Q hQ f
  rw [hT, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_eq_zero] at hn
  have hNormInv : ‖u‖ = ‖f‖ := (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).symm.norm_map _
  have hnuw : ‖w‖^2 = ‖u‖^2 := by
    rw [hNormInv]
    exact hn.symm
  have hu : ⇑u =ᵐ[volume] (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) := by
    have ht : (Lp.memLp f).toLp (⇑f) = f := Lp.ext (Lp.memLp f).coeFn_toLp
    change ⇑(𝓕⁻ f : PhysicalL2 d) =ᵐ[volume] (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ)
    simpa only [ht] using C182Rank.unitary_eq_classical_inverse_ae
      (eq10Supported_integrable hF f hf) (Lp.memLp f)
  have hRep : ⇑(G w) =ᵐ[volume.restrict A] (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) :=
    eq10Supported_inverse_readback hF A f hf
  have hCapture : G w = LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 A u := by
    apply Lp.ext
    have huA : ⇑u =ᵐ[volume.restrict A] (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) :=
      ae_restrict_of_ae hu
    exact hRep.trans (huA.symm.trans (LpToLpRestrictCLM_coeFn ℂ A u).symm)
  refine ⟨hnuw, ?_⟩
  rw [hnuw, hCapture, eq14_cut_norm_eq_restriction Aᶜ hA.compl u]
  exact physicalPlane_aperture_sq_split A hA u

end C181Broader
