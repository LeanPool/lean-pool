/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianPowerRealRadius
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularHardSoftAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq14 Native Cartesian Power Angular Series -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal InnerProductSpace Pointwise Topology

namespace C181Broader

/-- The actual positive angular hard series supplies the original spatial
hard-action predicate on compact apertures. This is the fixed-window part
of the accepted canonical hard-hole construction; it uses the direct
checked plane/synthesis discount equality in place of its longer unitary route. -/
theorem eq14_actual_compact_angular_hard_action {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R : ℝ} (hR : 1 ≤ R) :
    0 < eq10AngularSeries F (R • A) 0 ∧
      IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (-Real.log (eq10AngularSeries F (R • A)
        0)) := by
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
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hPos, hNative⟩ := (eq10Angular_series_saturation hd hM hL hR hF.measurableSet
    (hA.smul R).measurableSet fB aB).1 0 hz
  refine ⟨hPos, ?_⟩
  intro I _ u
  change Tendsto (fun s : Finset I => -Real.log ((C182Fredholm.compression
    (PhysicalKernelDeterminant.eq10SpatialDiscount (eq10PlaneInside F (R • A)) 0) u s).det.re))
    atTop (𝓝 (-Real.log (eq10AngularSeries F (R • A) 0)))
  simp_rw [eq14_original_plane_synthesis_discount hF.measurableSet (R • A) 0]
  exact hNative I u

/-- Every exact physical Cartesian power has the actual positive angular
hard series and its hard cost is the log sum of ordered products of one
native occupation family at the same R. The family is chosen before n.
No profile limit, stochastic substitution, or uniform-in-n estimate appears. -/
theorem eq14_native_power_actual_angular_hard_factor {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite
      F hf
    let _ : IsFiniteMeasure (volume.restrict (R • A)) :=
      isFiniteMeasure_restrict.mpr (ha.smul R).measure_lt_top.ne
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    ∃ (I : Type) (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A)))) (ell : I → ℝ),
      (∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) ∧
      (∀ i, 0 ≤ ell i ∧ Real.exp (-(eq10EscapeRate M L) * R) ≤ 1 - ell i) ∧
      Summable ell ∧ (∑' i, ell i) ≤ (volume.real A * volume.real F / (2 * Real.pi)^d) * R^d ∧
      ∀ n : ℕ, let H := eq14NativePowerBody A n
        let P := eq14NativePowerBody F n
        0 < eq10AngularSeries P (R • H) 0 ∧
          -Real.log (eq10AngularSeries P (R • H) 0) =
            ∑' p : Fin (n + 1) → I, -Real.log (1 - ∏ j, ell (p j)) := by
  intro _ _ G
  obtain ⟨I, u, ell, he, hg, hs, ht, hAll⟩ :=
    eq14_native_power_real_radius_hard_factor hd A F ha hf ca cf ia ifreq hM hL hR hP hA
  refine ⟨I, u, ell, he, hg, hs, ht, fun n => ?_⟩
  have hDim : 0 < eq14NativePowerDim d n := by
    rw [eq14_native_power_dimension]
    exact Nat.mul_pos (Nat.succ_pos n) hd
  have hCompactA := (eq14_native_power_convex_body A ha ca ia n).1
  have hCompactF := (eq14_native_power_convex_body F hf cf ifreq n).1
  obtain ⟨hp, hAction⟩ := eq14_actual_compact_angular_hard_action hDim _ _ hCompactA hCompactF hR
  exact ⟨hp, hAll n _ hAction⟩

end C181Broader
