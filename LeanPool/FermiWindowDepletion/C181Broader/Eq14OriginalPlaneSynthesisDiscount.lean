/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalSpatialDeterminant
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalWindowReadback
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10UnitaryBandAperture
import LeanPool.FermiWindowDepletion.C181Broader.Eq10NamedNativeFullFourierEquality

/-! # Eq14 Original Plane Synthesis Discount -/

public section
noncomputable section
open Filter Set Function MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal FourierTransform InnerProductSpace Topology

namespace C181Broader

-- This is the original Eq10NativeGasWindow.eq10Original_band_eq proof,
-- factored away from that module's unrelated measured-count imports.
private theorem eq14_original_plane_band_eq {d : ℕ} (F : Set (PhysicalSpace d)) :
    eq10PlaneBand F = UnitaryWindow.band F := by
  let O := (eq10CycleBand F)ᶜ
  let S := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 O
  change (S.comp (Lp.fourierTransformₗᵢ (PhysicalSpace d)
    ℂ).toLinearIsometry.toContinuousLinearMap).ker =
    (S.comp (ClassicalSynthesis.unitary (PhysicalSpace
      d)).toLinearIsometry.toContinuousLinearMap).ker
  rw [ClassicalSynthesis.named_native_eq]

private theorem eq14_discount_eq_of_bands {d : ℕ} (A : Set (PhysicalSpace d))
    {S T : Submodule ℂ (PhysicalL2 d)} [CompleteSpace S] [CompleteSpace T]
    (h : S = T) (z : ℝ) :
    PhysicalKernelDeterminant.eq10SpatialDiscount
      ((LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 A).comp S.subtypeL) z =
    PhysicalKernelDeterminant.eq10SpatialDiscount
      ((LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 A).comp T.subtypeL) z := by
  subst T
  rfl

-- This is the original Eq10UnitaryBandFredholm transport proof, using
-- precisely the same aperture-space discount rather than band spectra.
private theorem eq14_discount_transport {X E Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : E →L[ℂ] Y) (e : X ≃ₗᵢ[ℂ] E) (z : ℝ) :
    PhysicalKernelDeterminant.eq10SpatialDiscount (G.comp
      e.toLinearIsometry.toContinuousLinearMap) z =
      PhysicalKernelDeterminant.eq10SpatialDiscount G z := by
  have h : (G ∘L (e : X →L[ℂ] E)) ∘L (G ∘L (e : X →L[ℂ] E)).adjoint = G ∘L G.adjoint := by
    rw [adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm]
    apply ContinuousLinearMap.ext
    intro y
    change G (e (e.symm (G.adjoint y))) = G (G.adjoint y)
    rw [e.apply_symm_apply]
  exact congrArg (fun Q : Y →L[ℂ] Y => ContinuousLinearMap.id ℂ Y - ((1-z : ℝ) : ℂ) • Q) h

/-- Equality of the original theorem's plane-band and native measured
synthesis discounts, as operators on the same physical aperture L².
The change on the input side is the existing true Fourier coefficient isometry. -/
theorem eq14_original_plane_synthesis_discount {d : ℕ} {F : Set (PhysicalSpace d)}
    (hF : MeasurableSet F) (A : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict A)]
    (z : ℝ) :
    PhysicalKernelDeterminant.eq10SpatialDiscount (eq10PlaneInside F A) z =
    PhysicalKernelDeterminant.eq10SpatialDiscount
      ((eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F)) (volume.restrict
        A)) z :=
  (eq14_discount_eq_of_bands A (eq14_original_plane_band_eq F) z).trans
    (by
      change PhysicalKernelDeterminant.eq10SpatialDiscount (UnitaryWindow.inside F A) z = _
      rw [UnitaryWindow.aperture_eq hF A]
      exact eq14_discount_transport _ _ _)

/-- Compare the original deterministic hard action with a computed convergence
on one exact spatial basis. There is no stochastic/count identity in this step. -/
theorem eq14_original_hard_action_unique_on_synthesis_basis {d : ℕ} {I : Type}
    (F A : Set (PhysicalSpace d)) (hF : MeasurableSet F)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict A)]
    [DecidableEq I] (v : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict A)))
    (act cost : ℝ) (hAct : IsEq10SpatialAction (eq10PlaneInside F A) 0 act)
    (hCost :
      let G := (eq10PhysicalSynthesis d).operator
        (volume.restrict (eq10CycleBand F)) (volume.restrict A)
      Tendsto (fun s : Finset I => -Real.log ((C182Fredholm.compression
        (PhysicalKernelDeterminant.eq10SpatialDiscount G 0) v s).det.re))
        atTop (𝓝 cost)) :
    act = cost := by
  have hOrig : Tendsto (fun s : Finset I => -Real.log ((C182Fredholm.compression
      (PhysicalKernelDeterminant.eq10SpatialDiscount (eq10PlaneInside F A) 0) v s).det.re))
      atTop (𝓝 act) := hAct v
  simp_rw [eq14_original_plane_synthesis_discount hF A 0] at hOrig
  exact tendsto_nhds_unique hOrig hCost

end C181Broader
