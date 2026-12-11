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
  obtain ⟨M, L, hM, hL, Fbound, Abound⟩ := eq10_compact_body_norm_bounds hA hF
  let : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq10CycleBand_restrict_finite hF
  let : IsFiniteMeasure (volume.restrict (R • A)) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  have r := eq10Original_actual_count_action hd hM (zero_le_one.trans hL) hR
    hF.measurableSet (hA.smul R).measurableSet Fbound Abound ρ law
  exact ⟨fun z hz => ⟨(r.1 z hz).1, to_original_action _ _ _ (r.1 z hz).2⟩,
    r.2.1, to_original_action _ _ _ r.2.2⟩

end C181Broader
