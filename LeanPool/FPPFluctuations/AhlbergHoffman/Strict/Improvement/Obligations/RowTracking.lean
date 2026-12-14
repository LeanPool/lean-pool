/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowTrackingAux

/-!
# The row kept along the fine polygon

Source: Part V, Section 8.3: "Start the fine polygon on row zero at the origin. Keep its current row
until it leaves the central
sub-band of half-width `b_band/4`, then choose the nearest row. Since `σ < b_band/10`, each change
except possibly the first
consumes at least `b_band/10` of transverse variation. The row-index variation is bounded by a
constant times that variation divided
by `σ`, plus a constant times the number of changes." Deterministic and generic: `y t` is the
transverse coordinate of the polygon at
the `t`-th breakpoint (`y 0 = 0`), `b = b_band`, the rows are `kσ`. The rule (the row `k t` is kept
until `|y - k σ| > b/4`, then the
nearest row) is described by its properties, which determine it up to ties between two nearest rows:
row zero at the start, tracking
`|y t - k t σ| ≤ b/4` at every time, a change from `k t` to `k (t+1)` exactly when `|y (t+1) - k t
σ| > b/4`, after which
`|y (t+1) - k (t+1) σ| ≤ σ/2`. With `V = ∑ |y (t+1) - y t|` the conclusion is: at most `5 V / b`
changes (each change after
the first consumes at least `b/4 - σ/2 ≥ b/5` of variation; the first at least `b/4`) and row
variation at most `5 V / (2 σ)` (a change at
step `t` moves the row by `≤ (b/4 + |y (t+1) - y t| + σ/2)/σ`, summed: `≤ (5V/b)(b/4 + σ/2)/σ + V/σ
≤ 5 V / (2σ)` for `σ ≤ b/10`).
Used by `extraction` (rows and regular links, Part V, Section 8.3 and Part V, (8.12)). No
dependencies.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Existence of the kept rows with at most `5V/b` changes and row variation at most `5V/(2σ)` (Part
V, Section 8.3).
-/
theorem row_tracking (σ b : ℝ) (hσ : 0 < σ) (hσb : 10 * σ ≤ b) (T : ℕ) (y : ℕ → ℝ) (hy0 : y 0 = 0) :
    ∃ k : ℕ → ℤ, k 0 = 0 ∧
      (∀ t ≤ T, |y t - (k t : ℝ) * σ| ≤ b / 4) ∧
      (∀ t < T, (k (t + 1) ≠ k t ↔ b / 4 < |y (t + 1) - (k t : ℝ) * σ|)) ∧
      (∀ t < T, k (t + 1) ≠ k t → |y (t + 1) - (k (t + 1) : ℝ) * σ| ≤ σ / 2) ∧
      ((((Finset.range T).filter (fun t => k (t + 1) ≠ k t)).card : ℕ) : ℝ) ≤
        5 / b * ∑ t ∈ Finset.range T, |y (t + 1) - y t| ∧
      (((∑ t ∈ Finset.range T, |k (t + 1) - k t| : ℤ)) : ℝ) ≤
        5 / (2 * σ) * ∑ t ∈ Finset.range T, |y (t + 1) - y t| := by
  exact RowTrackingAux.exists_rows σ b hσ hσb T y hy0

end AhlbergHoffman.Strict.Improvement
