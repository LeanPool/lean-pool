/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Basic.NNReal.Defs

/-! # Brownian vector eval -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- Read the vector of Brownian coordinates at time `u`. -/
def brownianVectorEval {ι : Type*} (u : ℝ≥0)
    (w : ι → C(ℝ≥0, ℝ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => w i u)

end PathLaws

end
