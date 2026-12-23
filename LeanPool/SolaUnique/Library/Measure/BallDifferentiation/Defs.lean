/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Sets.Opens

/-!
# Definitions for ball differentiation in an open set

The file defines the relative copy `closedBallIn Q x r` in the open subtype `↥Q` of the closed
Euclidean
ball `{y | |y - x| ≤ r}` (frozen `PLaplace.len`), the good radii `GoodClosedBallRadius` (positive
radius, positive finite `m`-mass, finite `ν`-mass), and the real ratio `closedBallRatio` on them.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Radon

/-- The relative copy in `↥Q` of the closed Euclidean ball `{y | |y - x| ≤ r}` (spec `closedIn`). -/
def closedBallIn {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (x : Q) (r : ℝ) : Set Q :=
  Subtype.val ⁻¹' {y | len (y - (x : Fin n → ℝ)) ≤ r}

/-- A good radius at `x` for the pair `m, ν`: `r > 0`, and the relative closed ball
`B̄(x, r) ∩ Q` has positive finite `m`-mass and finite `ν`-mass. -/
def GoodClosedBallRadius {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (m ν : Measure Q) (x : Q) (r : ℝ) : Prop :=
  0 < r ∧ 0 < m (Radon.closedBallIn Q x r) ∧
  m (Radon.closedBallIn Q x r) < ⊤ ∧ ν (Radon.closedBallIn Q x r) < ⊤

/-- The real ratio `ν(B̄(x, r) ∩ Q) / m(B̄(x, r) ∩ Q)` on good radii `r` (spec `ratio`). -/
noncomputable def closedBallRatio {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (m ν : Measure Q) (x : Q) (r : {r : ℝ // GoodClosedBallRadius Q m ν x r}) : ℝ :=
  ν.real (Radon.closedBallIn Q x r) / m.real (Radon.closedBallIn Q x r)

end PLaplace.Radon

end
