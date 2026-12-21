/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support

/-! # Is compact C1 test -/

@[expose] public section

open Set

namespace PathLaws

/-- A continuously differentiable compactly supported test with support contained in `U`. -/
def isCompactC1Test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (f : E → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

end PathLaws

end
