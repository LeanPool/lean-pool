/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Definitions for the boundary trace

This file defines the boundary surface measure and the trace-operator predicate.

* `surfaceMeasure Ω`: the spec's `σ`, the normalized Euclidean `(n-1)`-dimensional Hausdorff
  measure of `EuclideanSpace ℝ (Fin n)`, pushed to coordinates by `WithLp.ofLp` and restricted to
  `frontier Ω`.
* `IsTraceOperator hn Ω hb hΩ s T`: the spec's `Agrees T` on a bounded Lipschitz domain with
  `n ≥ 2`: `T u = f` `σ`-a.e. for every class `u` and every `f` continuous on `closure Ω` that
  represents `u` a.e. on `Ω`. The domain hypotheses are arguments.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- The surface measure of `Ω`: the normalized Euclidean `(n-1)`-dimensional Hausdorff measure
`μHE[n-1]`, transported to coordinates and restricted to the frontier of `Ω` (spec `σ`). -/
noncomputable def surfaceMeasure {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    Measure (Fin n → ℝ) :=
  ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).map
    WithLp.ofLp).restrict (frontier (Ω : Set (Fin n → ℝ)))

/-- On a bounded Lipschitz domain `Ω`, `n ≥ 2`, `T : W^{1,s}(Ω) → Lˢ(∂Ω)` is a trace operator: it
agrees `σ`-a.e. with the restriction to the frontier of every representative continuous on
`closure Ω` (spec `Agrees`). The domain hypotheses are arguments, as for the frozen `TraceSpace`,
so the predicate is only formed where the spec's standing assumptions hold. -/
def IsTraceOperator {n : ℕ} (_hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω)) : Prop :=
  ∀ (u : SobolevSpace Ω s) (f : (Fin n → ℝ) → ℝ),
    ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) →
    u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
    T u =ᵐ[surfaceMeasure Ω] f

end PLaplace

end
