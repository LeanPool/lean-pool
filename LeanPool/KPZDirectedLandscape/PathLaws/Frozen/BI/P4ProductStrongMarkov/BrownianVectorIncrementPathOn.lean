/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianIncrementPath

/-! # Brownian vector increment path on -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- The vector of reanchored future paths, restricted to duration `L`. -/
def brownianVectorIncrementPathOn {ι : Type*} (L r : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) :
    ι → C(Set.Iic L, ℝ) :=
  fun i => (brownianIncrementPath r (w i)).restrict (Set.Iic L)

end PathLaws

end
