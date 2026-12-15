/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module

public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularHardSoftAction
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14OriginalPlaneSynthesisDiscount

/-! The compact-window angular hard series and the corresponding spatial action. -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Pointwise Topology

namespace C181Broader

/-- At a fixed radius the angular hard series is positive and gives the original spatial action. -/
theorem compact_angular_hard_action {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R : ℝ} (hR : 1 ≤ R) :
    0 < eq10AngularSeries F (R • A) 0 ∧
      IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (-Real.log (eq10AngularSeries F (R • A)
        0)) := by
  classical
  obtain ⟨M, L, hM, hL, fB, aB⟩ := eq10_compact_body_norm_bounds hA hF
  let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq10CycleBand_restrict_finite hF
  let : IsFiniteMeasure (volume.restrict (R • A)) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hPos, hNative⟩ := (eq10Angular_series_saturation hd hM (zero_le_one.trans hL) hR
    hF.measurableSet (hA.smul R).measurableSet fB aB).1 0 hz
  refine ⟨hPos, ?_⟩
  intro I _ u
  change Tendsto (fun s : Finset I => -Real.log ((C182Fredholm.compression
    (PhysicalKernelDeterminant.eq10SpatialDiscount (eq10PlaneInside F (R • A)) 0) u s).det.re))
    atTop (𝓝 (-Real.log (eq10AngularSeries F (R • A) 0)))
  simp_rw [eq14_original_plane_synthesis_discount hF.measurableSet (R • A) 0]
  exact hNative I u

end C181Broader
