/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic

/-! # Coordinate domain -/

@[expose] public section

open Set

namespace PathLaws

/-- The set of vectors with each coordinate in its prescribed domain. -/
def coordinateDomain {ι : Type*} (U : ι → Set ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ U i}

end PathLaws

end
