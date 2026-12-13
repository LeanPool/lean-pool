/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Definitions.Distr
public import LeanPool.CriticalKPZ.Definitions.LocalNegSobolevSq
public import LeanPool.CriticalPolymerMoments.Definitions.TestFn

/-! Membership in the negative Sobolev class after every test localization. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- `T ∈ H^{-s}_loc(ℝ²)`: `χ T ∈ H^{-s}` for every test function `χ` (§6). -/
def MemLocalNegSobolev (s : ℝ) (T : Distr) : Prop :=
  ∀ χ : TestFn, localNegSobolevSq s T χ < ⊤

end Critical2DKPZ

end

end
