/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10SpatialDeterminant
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10NativeGasWindow
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalSpatialDeterminant
/-! Original spatial determinant and every measured compact count on the manuscript operator.
The original discount and the legible same-basis action are copied from their historical owners. -/
public section
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap C182Fredholm
open scoped ENNReal Pointwise InnerProductSpace Topology
namespace C181Broader
private theorem to_original_action {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (G : X →L[ℂ] Y) (z J : ℝ)
    (h : IsPhysicalWindowAction G z J) : IsEq10SpatialAction G z J := fun {I} _ e => h I e

theorem eq10Original_compact_count {d : ℕ} (hd : 0 < d) (A F : Set (PhysicalSpace d))
    (hA : IsCompact A) (hF : IsCompact F) {R : ℝ} (hR : 1 ≤ R)
    (ρ : Measure ℕ) (law : ∀ n : ℕ, Integrable (fun k : ℕ => (k.choose n : ℝ)) ρ ∧
      (∫ k : ℕ, (k.choose n : ℝ) ∂ρ) = coefficient (volume.restrict (R • A))
        (eq10AngularCountKernel F) n) :
    (∀ z ∈ Icc (0 : ℝ) 1, 0 < (∫ k : ℕ, z^k ∂ρ) ∧
      IsEq10SpatialAction (eq10PlaneInside F (R • A)) z (-Real.log (∫ k : ℕ, z^k ∂ρ))) ∧
      0 < ρ.real {0} ∧ IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (-Real.log (ρ.real {0}))
        := by
  classical
  obtain ⟨MA, hMA⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  obtain ⟨MF, hMF⟩ := hF.isBounded.subset_closedBall (0 : PhysicalSpace d)
  have pi₂ : 0 < 2 * Real.pi := by positivity
  let Amax := max 1 MA
  let M := max 1 (MF / (2 * Real.pi))
  have Apos : 0 < Amax := zero_lt_one.trans_le (le_max_left _ _)
  have Abound (x : PhysicalSpace d) (hx : x ∈ A) : ‖x‖ ≤ Amax := by
    have h : ‖x‖ ≤ MA := by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMA hx
    exact h.trans (le_max_right _ _)
  have Fbound (p : PhysicalSpace d) (hp : p ∈ eq10CycleBand F) : ‖p‖ ≤ M := by
    have h : ‖(2 * Real.pi) • p‖ ≤ MF := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMF hp
    rw [norm_smul, Real.norm_of_nonneg pi₂.le] at h
    exact ((le_div_iff₀ pi₂).2 (by linarith only [h])).trans (le_max_right _ _)
  have fF : volume (eq10CycleBand F) ≠ ⊤ := by
    have he : eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
      ext p
      change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
      rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero pi₂.ne'), inv_inv]
    rw [he]
    exact (hF.smul ((2 * Real.pi)⁻¹ : ℝ)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := isFiniteMeasure_restrict.mpr fF
  let : IsFiniteMeasure (volume.restrict (R • A)) := isFiniteMeasure_restrict.mpr (hA.smul
    R).measure_lt_top.ne
  have r := eq10Original_actual_count_action hd (le_max_left 1 _) Apos.le hR
    hF.measurableSet (hA.smul R).measurableSet Fbound Abound ρ law
  exact ⟨fun z hz => ⟨(r.1 z hz).1, to_original_action _ _ _ (r.1 z hz).2⟩,
    r.2.1, to_original_action _ _ _ r.2.2⟩

end C181Broader
