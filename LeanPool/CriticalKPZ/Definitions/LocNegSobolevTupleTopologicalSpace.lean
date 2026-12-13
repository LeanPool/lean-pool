/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTopTopologicalSpace
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTuple

/-! The product topology on finite local Sobolev tuples. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

@[reducible, instance] def LocNegSobolevTuple.topologicalSpace (s : ℝ) (k : ℕ) : TopologicalSpace
  (LocNegSobolevTuple s k) := Pi.topologicalSpace

end Critical2DKPZ

end

end
