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
theorem true_action {d : ℕ} (hd : 0 < d) {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict (R •
      A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    IsPhysicalWindowAction (inside F (R • A)) z (-Real.log (eq10AngularSeries F (R • A) z)) := by
  intro I _ e
  simp only [eq10SpatialActionLimit, true_discount_eq hF (R • A) z]
  exact ((eq10Angular_series_saturation hd hM hL hR hF hH hP hA).1 z hz).2 I e

end C181Broader.UnitaryWindow
