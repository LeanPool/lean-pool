/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTuple
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTupleMeasurableSpace
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTupleTopologicalSpace

/-! The Borel property of finite local negative Sobolev tuples. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

instance LocNegSobolevTuple.borelSpace (s : ℝ) (k : ℕ) : BorelSpace (LocNegSobolevTuple s k) :=
  ⟨rfl⟩

end Critical2DKPZ

end

end
