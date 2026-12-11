/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10NamedNativeFullFourierEquality
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SameGasBandAction
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10UnitaryBandAperture

/-! Identify the actual count with the paper’s native Fourier-band restriction.
Exact historical exterior, band, membership, inside; shared Euclidean aliases supplied once. -/
public section
noncomputable section
open MeasureTheory Set Filter Function ContinuousLinearMap C182Fredholm
open scoped ENNReal FourierTransform InnerProductSpace Pointwise
namespace C181Broader

theorem eq10Original_band_eq {d : ℕ} (F : Set (PhysicalSpace d)) :
    eq10PlaneBand F = UnitaryWindow.band F := by
  let O := (eq10CycleBand F)ᶜ
  let S := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 O
  change (S.comp (Lp.fourierTransformₗᵢ (PhysicalSpace d)
    ℂ).toLinearIsometry.toContinuousLinearMap).ker =
    (S.comp (ClassicalSynthesis.unitary (PhysicalSpace
      d)).toLinearIsometry.toContinuousLinearMap).ker
  rw [ClassicalSynthesis.named_native_eq]

private theorem action_congr {d : ℕ} (A : Set (PhysicalSpace d))
    {S T : Submodule ℂ (PhysicalL2 d)} [CompleteSpace S] [CompleteSpace T]
    (h : S = T) (z J : ℝ) :
    IsPhysicalWindowAction ((LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 A).comp S.subtypeL)
      z J ↔
      IsPhysicalWindowAction ((LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 A).comp
        T.subtypeL) z J := by
  subst T
  rfl

theorem eq10Original_action_iff {d : ℕ} (F A : Set (PhysicalSpace d)) (z J : ℝ) :
    IsPhysicalWindowAction (eq10PlaneInside F A) z J ↔ IsPhysicalWindowAction
      (UnitaryWindow.inside F A) z J :=
  action_congr A (eq10Original_band_eq F) z J

theorem eq10Original_actual_count_action {d : ℕ} (hd : 0 < d) {M L R : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict (R •
      A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L)
    (ρ : Measure ℕ) (law : ∀ n : ℕ, Integrable (fun k : ℕ => (k.choose n : ℝ)) ρ ∧
      (∫ k : ℕ, (k.choose n : ℝ) ∂ρ) = coefficient (volume.restrict (R • A))
        (eq10AngularCountKernel F) n) :
    (∀ z ∈ Icc (0 : ℝ) 1, 0 < (∫ k : ℕ, z^k ∂ρ) ∧
      IsPhysicalWindowAction (eq10PlaneInside F (R • A)) z (-Real.log (∫ k : ℕ, z^k ∂ρ))) ∧
      0 < ρ.real {0} ∧ IsPhysicalWindowAction (eq10PlaneInside F (R • A)) 0 (-Real.log (ρ.real
        {0})) := by
  simpa only [eq10Original_action_iff] using (UnitaryWindow.actual_count_action hd hM hL hR hF hH
    hP hA ρ law)

end C181Broader
