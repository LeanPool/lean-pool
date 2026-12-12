/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NearFullSpatialMeshGeometry
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! # Eq14 Near Full Interior Mesh Family -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace C181Broader

/-- The mesh subcollection must be genuinely interior, including the
closure of every chosen coordinate cube. -/
abbrev Eq14InteriorMeshIndex {d : ℕ} (A : Set (PhysicalSpace d)) (h : ℝ) :=
  {k : Fin d → ℤ // eq14ClosedPhysicalMeshCell h k ⊆ interior A}

/-- Choose finitely many equal genuine half-open physical mesh cubes, each
with its closed cube in the aperture interior, with total union measure
arbitrarily close to |A|. This supplies the native spatial part of Eq. (49),
before the positive nested collars and analytic leakage construction. -/
theorem eq14_near_full_interior_mesh_family {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (hc : Convex ℝ A) (b : ℝ≥0∞) (hb : b < volume A) :
    ∃ (h : ℝ), 0 < h ∧ ∃ J : Finset (Eq14InteriorMeshIndex A h),
      b < volume (⋃ k ∈ J, frequencyCell h k.val) := by
  classical
  have hVol : volume (interior A) = volume A :=
    measure_interior_of_null_frontier (hc.addHaar_frontier volume)
  obtain ⟨B, hBA, hB, hBvol⟩ := isOpen_interior.measurableSet.exists_lt_isCompact_of_ne_top
    (by rw [hVol]; exact hA.measure_lt_top.ne) (hVol.symm ▸ hb)
  obtain ⟨r, hr, hR⟩ := hB.exists_thickening_subset_open isOpen_interior hBA
  let D := Real.sqrt (d : ℝ)
  let h := r / (2 * (D + 1))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hden : 0 < 2 * (D + 1) := mul_pos two_pos (by linarith only [hD])
  have hh : 0 < h := div_pos hr hden
  have hr' : D * h < r := by
    change D * (r / (2 * (D + 1))) < r
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).2
    nlinarith only [hr, mul_nonneg hD hr.le]
  let V (J : Finset (Eq14InteriorMeshIndex A h)) :=
    ⋃ k ∈ J, frequencyCell h k.val
  have hMono : Monotone V := by
    intro J K hJK x hx
    rcases mem_iUnion.1 hx with ⟨k, hk⟩
    rcases mem_iUnion.1 hk with ⟨hk, hx'⟩
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hJK hk, hx'⟩⟩
  have hCover : B ⊆ ⋃ J, V J := by
    intro x hx
    obtain ⟨hCell, hClosed⟩ := eq14_native_centered_mesh_closed_subset_ball hh x hr'
    let k : Eq14InteriorMeshIndex A h :=
      ⟨eq14PhysicalMeshFloor h x, hClosed.trans ((Metric.ball_subset_thickening hx r).trans hR)⟩
    exact mem_iUnion.2 ⟨{k}, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨Finset.mem_singleton_self _, hCell⟩⟩⟩
  have hV : b < volume (⋃ J, V J) := hBvol.trans_le (measure_mono hCover)
  rw [hMono.measure_iUnion] at hV
  obtain ⟨J, hJ⟩ := lt_iSup_iff.1 hV
  exact ⟨h, hh, J, hJ⟩

end C181Broader
