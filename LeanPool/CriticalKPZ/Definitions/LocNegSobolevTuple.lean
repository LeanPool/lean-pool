/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTop

/-! Finite tuples with the product local negative Sobolev topology. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- `k`-tuples of distributions with the product of the `H^{-s}_loc` topologies and the Borel
σ-algebra of that product topology. -/
def LocNegSobolevTuple (s : ℝ) (k : ℕ) : Type := Fin k → LocNegSobolevTop s

end Critical2DKPZ

end

end
