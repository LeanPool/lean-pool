/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.CellEnvelope

/-! # CellSeries

Part of the certified ternary Goldbach development. -/

@[expose] public section

open Real Complex Finset
noncomputable section
namespace GoldbachEnergy

/-- Each fixed angle and step requires two exponential evaluations for the entire mesh. -/
theorem scaledCell_series (a h : ℝ) (j : ℕ) :
    scaledCell a (j * h) ((j + 1 : ℕ) * h) =
      min (Real.sqrt (2 * π) * Real.exp (-((π / 2 - a) * h)) ^ j)
        (Real.sqrt (π / Real.cosh (π * ((j : ℝ) * h))) * Real.exp (a * h) ^ (j + 1)) := by
  unfold scaledCell
  have hl : -((π / 2 - a) * ((j : ℝ) * h)) = (j : ℝ) * (-((π / 2 - a) * h)) := by ring
  have hr : a * ((j + 1 : ℕ) * h) = ((j + 1 : ℕ) : ℝ) * (a * h) := by ring
  rw [hl, hr, Real.exp_natCast_mul, Real.exp_natCast_mul]

end GoldbachEnergy
