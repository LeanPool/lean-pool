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

/-! # Is cutoff profile -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- A smooth, even cutoff profile taking values in `[0, 1]` and equal to one near zero. -/
def isCutoffProfile (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ Function.Even χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
    (∀ r, |r| ≤ 1 → χ r = 1) ∧ (∀ r, 2 ≤ |r| → χ r = 0) ∧
    AntitoneOn χ (Ici 0)

end PathLaws.StationaryOneLevel

end
