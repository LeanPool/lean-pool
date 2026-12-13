/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Definitions.Distr
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTuple
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTupleBorelSpace
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTupleMeasurableSpace
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTupleTopologicalSpace

/-! View a tuple of distributions in the local negative Sobolev topology. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- A `k`-tuple of distributions, viewed in `LocNegSobolevTuple s k`. -/
def toLocNegSobolevTuple (s : ℝ) {k : ℕ} (T : Fin k → Distr) : LocNegSobolevTuple s k := T

end Critical2DKPZ

end

end
