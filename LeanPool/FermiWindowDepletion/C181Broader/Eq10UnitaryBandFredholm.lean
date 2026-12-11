/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10UnitaryBandAperture
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularHardSoftAction

/-! The whole Fermi band on the plane, with the two-sign Fourier transform constructed from the
actual integrals, has the same discounted aperture operator as the continuous angular correlation
series. This makes the eventual native named Fourier crosswalk a single unitary identity. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology
namespace C181Broader.UnitaryWindow
open PhysicalKernelDeterminant
private theorem transport {X E Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (G : E →L[ℂ] Y) (e : X ≃ₗᵢ[ℂ] E) (z : ℝ) :
    eq10SpatialDiscount (G.comp e.toLinearIsometry.toContinuousLinearMap) z = eq10SpatialDiscount
      G z := by
  have h : (G ∘L (e : X →L[ℂ] E)) ∘L (G ∘L (e : X →L[ℂ] E)).adjoint = G ∘L G.adjoint := by
    rw [adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm]
    apply ContinuousLinearMap.ext
    intro y
    change G (e (e.symm (G.adjoint y))) = G (G.adjoint y)
    rw [e.apply_symm_apply]
  exact congrArg (fun Q : Y →L[ℂ] Y => ContinuousLinearMap.id ℂ Y - ((1-z : ℝ) : ℂ) • Q) h

theorem true_discount_eq {d : ℕ} {F : Set (PhysicalSpace d)} (hF : MeasurableSet F)
    (A : Set (PhysicalSpace d)) [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict A)] (z : ℝ) :
    eq10SpatialDiscount (inside F A) z = eq10SpatialDiscount
      ((eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F)) (volume.restrict
        A)) z := by
  rw [aperture_eq hF A]
  exact transport _ _ _

theorem true_action {d : ℕ} (hd : 0 < d) {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict (R •
      A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    IsPhysicalWindowAction (inside F (R • A)) z (-Real.log (eq10AngularSeries F (R • A) z)) := by
  intro I _ e
  simp_rw [true_discount_eq hF (R • A) z]
  exact ((eq10Angular_series_saturation hd hM hL hR hF hH hP hA).1 z hz).2 I e

end C181Broader.UnitaryWindow
