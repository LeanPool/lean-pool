/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Profile coordinate -/

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

/-- Extract one coordinate of a continuous product-valued path. -/
def profileCoordinate {ι : Type*} (i : ι) (f : C(ℝ, ι → ℝ)) : C(ℝ, ℝ) :=
  (ContinuousMap.eval i).comp f

end PathLaws.WholeLine

end
