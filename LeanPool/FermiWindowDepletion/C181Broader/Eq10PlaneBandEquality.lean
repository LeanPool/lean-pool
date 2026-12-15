/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10UnitaryBandAperture
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10UnitaryBandAperture
import LeanPool.FermiWindowDepletion.C181Broader.Eq10NamedNativeFullFourierEquality

/-! # Equality of the native and classical Fourier bands -/

public section
noncomputable section

open MeasureTheory Set
open scoped FourierTransform

namespace C181Broader

/-- The native and classical Fourier unitaries have the same band subspace. -/
theorem eq10Original_band_eq {d : ℕ} (F : Set (PhysicalSpace d)) :
    eq10PlaneBand F = UnitaryWindow.band F := by
  let O := (eq10CycleBand F)ᶜ
  let S := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 O
  change (S.comp (Lp.fourierTransformₗᵢ (PhysicalSpace d)
    ℂ).toLinearIsometry.toContinuousLinearMap).ker =
    (S.comp (ClassicalSynthesis.unitary (PhysicalSpace
      d)).toLinearIsometry.toContinuousLinearMap).ker
  rw [ClassicalSynthesis.named_native_eq]

/-- The two band realizations induce the same spatial aperture discount. -/
theorem eq10Original_discount_eq {d : ℕ} (F A : Set (PhysicalSpace d)) (z : ℝ) :
    eq10SpatialDiscount (eq10PlaneInside F A) z =
      eq10SpatialDiscount (UnitaryWindow.inside F A) z := by
  have congruence {S T : Submodule ℂ (PhysicalL2 d)} [CompleteSpace S] [CompleteSpace T]
      (h : S = T) :
      eq10SpatialDiscount ((LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 A).comp S.subtypeL) z =
      eq10SpatialDiscount
        ((LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 A).comp T.subtypeL) z := by
    subst T
    rfl
  exact congruence (eq10Original_band_eq F)

end C181Broader
