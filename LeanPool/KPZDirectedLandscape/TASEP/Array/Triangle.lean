/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Int.Init
public import Mathlib.Order.Fin.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# Coordinates of triangular TASEP arrays

Rows are indexed from the singleton row to the terminal row, in the order of
BFPS Figure 1. Within each row the coordinates run from left to right.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- A triangular array of integer positions, with `n + 1` positions in row `n`. -/
abbrev ParticleArray (N : ℕ) := (n : Fin N) → Fin (n.val + 1) → ℤ

open Classical in
/-- The leftmost coordinate of each row. -/
def arrayEdge {N : ℕ} (A : ParticleArray N) (n : Fin N) : ℤ := A n 0

open Classical in
/-- The terminal row, indexed by the total number of rows. -/
def arrayTop {N : ℕ} (A : ParticleArray N) (i : Fin N) : ℤ :=
  have hi : i.val < N := i.isLt
  A ⟨N - 1, by omega⟩ ⟨i.val, show i.val < N - 1 + 1 by omega⟩

open Classical in
theorem arrayTop_eq_lastRow {N : ℕ} (A : ParticleArray (N + 1)) (i : Fin (N + 1)) :
    arrayTop A i = A (Fin.last N) i :=
  rfl

end KPZDirectedLandscape.TASEP
