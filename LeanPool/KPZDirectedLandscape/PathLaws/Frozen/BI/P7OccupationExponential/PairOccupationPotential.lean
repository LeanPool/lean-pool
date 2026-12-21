/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Pair occupation potential -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- Sum a pair potential over the differences of coordinates specified by the edges. -/
def pairOccupationPotential {ι : Type*} (V : ℝ → ℝ≥0) (edges : Finset (ι × ι))
    (x : ι → ℝ) : ℝ≥0 :=
  ∑ e ∈ edges, V (x e.2 - x e.1)

end PathLaws

end
