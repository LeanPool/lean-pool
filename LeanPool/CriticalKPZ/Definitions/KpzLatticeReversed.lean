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
public import LeanPool.CriticalPolymerMoments.Definitions.CellAverage
public import LeanPool.CriticalPolymerMoments.Definitions.CriticalBeta
public import LeanPool.CriticalPolymerMoments.Definitions.Disorder
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLaw
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLawIsProbabilityMeasure
public import LeanPool.CriticalPolymerMoments.Definitions.EvenCeil
public import LeanPool.CriticalPolymerMoments.Definitions.LatticePoint
public import LeanPool.CriticalPolymerMoments.Definitions.Plane
public import LeanPool.CriticalPolymerMoments.Definitions.ProfileP2Fun

/-! The centered lattice field under time reversal. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- Reversed lattice field `ℋ^{(N)}_{t,T}(x, h₀) = log Z_{[Nt],[NT]}(x_N, f_N) − E log
Z_{[Nt],[NT]}(x_N, 1)`
(§5). -/
def kpzLatticeReversed (ϑ : ℝ) (N : ℕ) (t T : ℝ) (h₀ : Plane →ᵇ ℝ) (x : Plane) (ω : Disorder) : ℝ :=
  Real.log (profileP2Fun (criticalBeta ϑ N) (evenCeil (N * t)) (evenCeil (N * T))
      (fun w => if w = latticePoint N x then 1 else 0) (cellAverage N fun y => Real.exp (h₀ y)) ω) -
    ∫ ω', Real.log (profileP2Fun (criticalBeta ϑ N) (evenCeil (N * t)) (evenCeil (N * T))
      (fun w => if w = latticePoint N x then 1 else 0) (fun _ => 1) ω') ∂disorderLaw

end Critical2DKPZ

end

end
