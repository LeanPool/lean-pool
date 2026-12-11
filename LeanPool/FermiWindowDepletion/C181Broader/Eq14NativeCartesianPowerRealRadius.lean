/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianPowerHardAction
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativePhysicalSpatialSpectrumAtRadius
import Mathlib.Tactic.Positivity

/-! # Eq14 Native Cartesian Power Real Radius -/

public section
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal InnerProductSpace Pointwise

namespace C181Broader

/-- The cycle-frequency measure of an actual compact angular band is
finite, using the original radius-independent (2π)⁻¹ scale. -/
theorem eq14_compact_cycle_band_finite {d : ℕ} (F : Set (PhysicalSpace d)) (hF : IsCompact F) :
    IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hEq : eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
    ext p
    change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hp.ne'), inv_inv]
  rw [hEq]
  exact isFiniteMeasure_restrict.mpr (hF.smul _).measure_lt_top.ne

/-- At each true real radius R≥1 there is one native factor occupation
family, chosen before the positive power index. Every original spatial
hard action of the same-R Cartesian power is its ordered-tuple log sum.
The factor retains the true physical trace and explicit defect floor. -/
theorem eq14_native_power_real_radius_hard_factor {d : ℕ} (hd : 0 < d)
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
      ∀ (n : ℕ) (act : ℝ),
        IsEq10SpatialAction
          (eq10PlaneInside (eq14NativePowerBody F n) (R • eq14NativePowerBody A n)) 0 act →
        act = ∑' p : Fin (n + 1) → I, -Real.log (1 - ∏ j, ell (p j)) := by
  intro _ _ G
  let fF (n : ℕ) : IsFiniteMeasure (volume.restrict (eq10CycleBand (eq14NativePowerBody F n))) :=
    eq14_compact_cycle_band_finite _ (eq14_native_power_convex_body F hf cf ifreq n).1
  let fA (n : ℕ) : IsFiniteMeasure (volume.restrict (eq14NativePowerBody (R • A) n)) := by
    rw [eq14_native_power_dilate]
    exact isFiniteMeasure_restrict.mpr
      ((eq14_native_power_convex_body A ha ca ia n).1.smul R).measure_lt_top.ne
  obtain ⟨I, u, ell, he, hg, hs, htr⟩ := eq14_native_physical_spatial_spectrum_at_radius
    hd hM hL hR hf.measurableSet (ha.smul R).measurableSet hP hA
  refine ⟨I, u, ell, he, hg, hs, htr, ?_⟩
  intro n act hAct
  let : IsFiniteMeasure (volume.restrict (eq10CycleBand (eq14NativePowerBody F n))) := fF n
  let : IsFiniteMeasure (volume.restrict (eq14NativePowerBody (R • A) n)) := fA n
  have hFmeas : MeasurableSet (eq14NativePowerBody F n) :=
    (eq14_native_power_convex_body F hf cf ifreq n).1.measurableSet
  have Hact : IsEq10SpatialAction
      (eq10PlaneInside (eq14NativePowerBody F n) (eq14NativePowerBody (R • A) n)) 0 act := by
    rw [eq14_native_power_dilate]
    exact hAct
  have hSpec := eq14_native_power_spatial_spectrum (R • A) F u ell fF fA he n
  exact eq14_native_power_hard_action_of_spectrum (R • A) F ell n hFmeas hSpec
    (Real.exp_pos _) (fun i => (hg i).1) (fun i => (hg i).2) hs act Hact

end C181Broader
