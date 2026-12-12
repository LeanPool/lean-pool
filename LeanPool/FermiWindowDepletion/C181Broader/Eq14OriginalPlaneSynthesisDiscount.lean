/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalSpatialDeterminant
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalWindowReadback
import LeanPool.FermiWindowDepletion.C181Broader.Eq10PlaneBandEquality

/-! # Eq14 Original Plane Synthesis Discount -/

public section
noncomputable section
open Filter Set Function MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal FourierTransform InnerProductSpace Topology

namespace C181Broader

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
  (eq10Original_discount_eq F A z).trans (UnitaryWindow.true_discount_eq hF A z)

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
