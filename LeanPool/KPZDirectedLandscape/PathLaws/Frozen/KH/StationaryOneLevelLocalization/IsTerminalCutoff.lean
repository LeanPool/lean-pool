/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Is terminal cutoff -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- A smooth terminal cutoff taking values in `[0, 1]`, equal to one on the required region. -/
def isTerminalCutoff (A : ℝ≥0) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
    (HasCompactSupport χ ∨ χ = fun _ => 1) ∧
    ∀ a ∈ Icc (-(A : ℝ)) A, ∀ t ∈ Ioo (0 : ℝ) 1, χ (a + t) = 1

end PathLaws.StationaryOneLevel

end
