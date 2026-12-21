/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryDomain
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Z boundary -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

/-- The boundary partition function, with the integrability certificate at its terminal time. -/
noncomputable def zBoundary (B : Environment) (β : InverseTemperature) (n : ℤ) (f : ℝ → ℝ)
    (y : ℝ) (h : boundaryDomain B β n f y) :
    {z : ℝ // (n = -1 → z = f y) ∧ ∀ hn : 0 ≤ n,
      Integrable (boundaryWeight B β n hn f y)
        (volume.comap (Subtype.val : Set.Iic y → ℝ)) ∧
      z = ∫ x : Set.Iic y, boundaryWeight B β n hn f y x
        ∂(volume.comap (Subtype.val : Set.Iic y → ℝ))} := by
  classical
  by_cases hbase : n = -1
  · refine ⟨f y, fun _ => rfl, ?_⟩
    intro hn
    omega
  · have hn : 0 ≤ n := by
      have := h.1
      omega
    refine ⟨∫ x : Set.Iic y, boundaryWeight B β n hn f y x
      ∂(volume.comap (Subtype.val : Set.Iic y → ℝ)), ?_, ?_⟩
    · intro heq
      exact (hbase heq).elim
    · intro hn'
      exact ⟨h.2 hn', rfl⟩

end PathLaws.Polymer.SemiDiscrete

end
