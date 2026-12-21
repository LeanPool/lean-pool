/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.NNReal.Basic

/-! # Hit before -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- The event of hitting `S` at a time strictly before `v`. -/
def hitBefore {Ω : Type*} {E : Type*} (X : ℝ≥0 → Ω → E) (S : Set E) (v : ℝ≥0) : Set Ω :=
  {ω | ∃ u < v, X u ω ∈ S}

end PathLaws

end
