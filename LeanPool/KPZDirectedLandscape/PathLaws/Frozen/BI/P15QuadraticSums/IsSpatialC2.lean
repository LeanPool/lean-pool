/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Is spatial C2 -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- Twice continuous spatial differentiability, with the function and derivatives jointly
continuous. -/
def IsSpatialC2 {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : Set.Iic T → EuclideanSpace ℝ ι → ℝ) : Prop :=
  (∀ u, ContDiff ℝ 2 (F u)) ∧
  Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
    fderiv ℝ (fderiv ℝ (F z.1)) z.2)

end PathLaws

end
