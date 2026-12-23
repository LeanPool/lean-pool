/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Narrow convergence of finite measures indexed by heights

This file proves `PLaplace.DMOP.tendsto_iff_forall_integral_tendsto`: for finite positive
measures on the carrier `↥(Problem.dirichlet.carrier Ω)` indexed by real heights, narrow
convergence as `k → ∞` is equivalent to convergence of the integrals of every bounded continuous
real test function. It is Mathlib's
`MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto` at the index type `ℝ`, the
filter `atTop` and the carrier subtype.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction

namespace PLaplace.DMOP

/-- Mathlib's `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto` for finite positive
measures on `Ω` indexed by real heights: narrow convergence as `k → ∞` is convergence of the
integrals of every bounded continuous test. -/
theorem tendsto_iff_forall_integral_tendsto {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (β : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
    Tendsto β atTop (𝓝 m) ↔
      ∀ φ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ,
        Tendsto (fun k => ∫ x, φ x ∂(β k : Measure ↥(Problem.dirichlet.carrier Ω))) atTop
          (𝓝 (∫ x, φ x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
  exact MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto

end PLaplace.DMOP

end
