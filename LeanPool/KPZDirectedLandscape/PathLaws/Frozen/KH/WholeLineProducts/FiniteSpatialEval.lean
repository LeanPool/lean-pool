/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Finite spatial eval -/

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

/-- Evaluate a continuous path at every point of the finite set `A`. -/
def finiteSpatialEval {E : Type*} [TopologicalSpace E]
    (A : Finset ℝ) (f : C(ℝ, E)) : A → E :=
  fun x => f x.val

end PathLaws.WholeLine

end
