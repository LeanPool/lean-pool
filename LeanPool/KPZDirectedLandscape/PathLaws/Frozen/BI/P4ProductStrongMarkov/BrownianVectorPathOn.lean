/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Brownian vector path on -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- Restrict each coordinate path to the time interval ending at `L`. -/
def brownianVectorPathOn {ι : Type*} (L : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) :
    ι → C(Set.Iic L, ℝ) :=
  fun i => (w i).restrict (Set.Iic L)

end PathLaws

end
