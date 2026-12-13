/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Definitions.Distr
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTop

/-! The underlying distributions of the local negative Sobolev space. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- The underlying distribution. -/
def LocNegSobolevTop.toDistr {s : ℝ} (S : LocNegSobolevTop s) : Distr := S

end Critical2DKPZ

end

end
