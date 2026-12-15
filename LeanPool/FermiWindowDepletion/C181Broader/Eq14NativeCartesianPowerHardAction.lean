/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianPowerSpectrum
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ExactTupleOccupationTrace
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14OriginalPlaneSynthesisDiscount

/-! # Eq14 Native Cartesian Power Hard Action -/

public section
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace C181Broader

/-- Exact fixed-window original hard determinant of each positive
physical power, from its actual tuple basis and the same original
factor spectrum. It is an identity of the original deterministic action,
not a limit of profiles or a supplied alternate stochastic law. -/
theorem eq14_native_power_hard_action_of_spectrum {d : ℕ} {I : Type}
    (A F : Set (PhysicalSpace d)) (ell : I → ℝ) (n : ℕ)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand (eq14NativePowerBody F n)))]
    [IsFiniteMeasure (volume.restrict (eq14NativePowerBody A n))]
    (hF : MeasurableSet (eq14NativePowerBody F n))
    (spec : HasEq14NativePowerSpectrum A F ell n)
    {δ : ℝ} (hδ : 0 < δ) (hn : ∀ i, 0 ≤ ell i) (hg : ∀ i, δ ≤ 1 - ell i)
    (hs : Summable ell) (act : ℝ)
    (hAct : IsEq10SpatialAction
      (eq10PlaneInside (eq14NativePowerBody F n) (eq14NativePowerBody A n)) 0 act) :
    act = ∑' p : Fin (n + 1) → I, -Real.log (1 - ∏ j, ell (p j)) := by
  classical
  let H := eq14NativePowerBody A n
  let P := eq14NativePowerBody F n
  let G := (eq10PhysicalSynthesis (eq14NativePowerDim d n)).operator
    (volume.restrict (eq10CycleBand P)) (volume.restrict H)
  let m (p : Fin (n + 1) → I) : ℝ := ∏ j, ell (p j)
  obtain ⟨u, he⟩ := spec
  obtain ⟨hm, hm0, hmg, -⟩ := eq14_tuple_occupation_trace_gap ell hδ hn hg hs n
  have hCost := eq14_hard_spatial_compression_limit G u m he hδ hm0 hmg hm
  exact eq14_original_hard_action_unique_on_synthesis_basis P H hF u act _ hAct hCost

end C181Broader
