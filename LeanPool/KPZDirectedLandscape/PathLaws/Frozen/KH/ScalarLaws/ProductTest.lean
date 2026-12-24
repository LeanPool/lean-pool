/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! # Product test -/

@[expose] public section

open Set BigOperators

namespace PathLaws

/-- The product of the scalar tests evaluated at their respective coordinates. -/
noncomputable def productTest {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i, f i (x i)

end PathLaws

end
