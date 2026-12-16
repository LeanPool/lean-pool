/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs

/-!
# Secant coordinates in the planar slope chart

These definitions give the slope and reduced cost in the coordinates of
`intrinsic.tex`, lines 199–216.
-/

@[expose] public section

namespace FPPLattice

open CurvatureVariance

/-- The symmetric secant slope `p = (g(t+u) − g(t−u))/(2u)` (intrinsic.tex l.199, eq. `coords`). -/
noncomputable def symmSecant (μ : PtNorm 1) (t u : ℝ) : ℝ :=
  (slopeCost μ (t + u) - slopeCost μ (t - u)) / (2 * u)

/-- The reduced slope cost `f(v) = (g(t+uv) − g(t) − p u v)/d_t(u)` (intrinsic.tex l.212–216,
with `n/Q = 1/d_t(u)` by `n d_t(w/n) = Q`, `u = w/n`). -/
noncomputable def reducedSlopeCost (μ : PtNorm 1) (t u v : ℝ) : ℝ :=
  (slopeCost μ (t + u * v) - slopeCost μ t - symmSecant μ t u * (u * v)) / secondDiff μ t u

end FPPLattice
