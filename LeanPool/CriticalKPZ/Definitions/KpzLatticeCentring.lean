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
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLaw
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLawIsProbabilityMeasure
public import LeanPool.CriticalPolymerMoments.Definitions.RescaledP2P

/-! The deterministic centering for the critical lattice field. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- The centring constant `c^{ϑ,(N)}_t = E log 𝒵^{(N)}_t(1, 0)` (§1.2); it does not depend on the
endpoint (§1.2), and is taken at `x = 0`. -/
def kpzLatticeCentring (ϑ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, Real.log (∫ y, rescaledP2P ϑ N 0 t (y, 0) ω) ∂disorderLaw

end Critical2DKPZ

end

end
