/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import LeanPool.CriticalPolymerMoments.Definitions.HeatKernel
public import LeanPool.CriticalPolymerMoments.Definitions.Plane
public import LeanPool.CriticalKPZ.Definitions.ShfPairing

/-! The mollified log heat flow with its arguments in reverse time order. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- Reversed regularised log-SHF `ℋ^{(δ)}_{t,T}(x, h₀) = log 𝒵_{t+δ,T}(g_δ^{(x)}, e^{h₀})
− E log 𝒵_{t+δ,T}(g_δ^{(0)}, 1)` (§5). -/
def kpzRegularizedReversed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)) (t T δ : ℝ) (h₀ : Plane →ᵇ ℝ) (x : Plane) (ω : Ω) :
    ℝ :=
  Real.log (shfPairing Z (t + δ) T (fun y => heatKernel δ (y - x)) (fun y => Real.exp (h₀ y)) ω) -
    ∫ ω', Real.log (shfPairing Z (t + δ) T (fun y => heatKernel δ y) (fun _ => 1) ω') ∂P

end Critical2DKPZ

end

end
