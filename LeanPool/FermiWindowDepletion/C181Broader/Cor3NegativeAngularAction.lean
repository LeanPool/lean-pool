/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianPowerAngularSeries
public import LeanPool.FermiWindowDepletion.C181Broader.TrueAngularTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Same native angular series for the compact-plane soft action -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory C182Fredholm
open scoped Pointwise Topology
namespace C181Broader

/-- The actual physical Fredholm angular series at every discount z∈[0,1]
gives the plane spatial-action predicate at that same z. This generalizes
the checked canonical hard readback without changing a kernel or basis. -/
theorem cor3_actual_compact_angular_action {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R z : ℝ} (hR : 1 ≤ R) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < eq10AngularSeries F (R • A) z ∧
      IsEq10SpatialAction (eq10PlaneInside F (R • A)) z (-Real.log (eq10AngularSeries F (R • A)
        z)) := by
  classical
  obtain ⟨MA, hMA⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  obtain ⟨MF, hMF⟩ := hF.isBounded.subset_closedBall (0 : PhysicalSpace d)
  have hp : 0 < 2 * Real.pi := by positivity
  let L := max 1 MA
  let M := max 1 (MF / (2 * Real.pi))
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hM : 1 ≤ M := le_max_left _ _
  have aB (x : PhysicalSpace d) (hx : x ∈ A) : ‖x‖ ≤ L := by
    have h : ‖x‖ ≤ MA := by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMA hx
    exact h.trans (le_max_right _ _)
  have fB (p : PhysicalSpace d) (hpF : p ∈ eq10CycleBand F) : ‖p‖ ≤ M := by
    have h : ‖(2 * Real.pi) • p‖ ≤ MF := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMF hpF
    rw [norm_smul, Real.norm_of_nonneg hp.le] at h
    exact ((le_div_iff₀ hp).2 (by linarith only [h])).trans (le_max_right _ _)
  let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F hF
  let : IsFiniteMeasure (volume.restrict (R • A)) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  obtain ⟨hPos, hNative⟩ := (eq10Angular_series_saturation hd hM hL hR hF.measurableSet
    (hA.smul R).measurableSet fB aB).1 z hz
  refine ⟨hPos, ?_⟩
  intro I _ basis
  change Tendsto (fun s : Finset I => -Real.log ((C182Fredholm.compression
    (PhysicalKernelDeterminant.eq10SpatialDiscount (eq10PlaneInside F (R • A)) z) basis s).det.re))
    atTop (𝓝 (-Real.log (eq10AngularSeries F (R • A) z)))
  simp_rw [eq14_original_plane_synthesis_discount hF.measurableSet (R • A) z]
  exact hNative I basis

/-- The exact original angular Fredholm series is invariant under a sea
translation and an aperture translation, retaining every z coefficient.
The spatial shift scales with the same physical radius as the aperture. -/
theorem cor3_actual_angular_series_translate {d : ℕ}
    (a b : PhysicalSpace d) (A F : Set (PhysicalSpace d)) (R z : ℝ) :
    eq10AngularSeries (physicalTranslate b F) (R • physicalTranslate a A) z =
      eq10AngularSeries F (R • A) z := by
  have e : R • physicalTranslate a A = physicalTranslate (R • a) (R • A) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨R • y, ⟨y, hy, rfl⟩, (smul_add R a y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨a + y, ⟨y, hy, rfl⟩, smul_add R a y⟩
  rw [e]
  unfold eq10AngularSeries
  exact tsum_congr (fun n ↦
    congrArg ((z-1)^n * ·) (true_angular_coefficient_translate (R • a) b (R • A) F n))

end C181Broader
