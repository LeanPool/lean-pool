/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs

/-!
# Coordinates and linear centering for scale cells

These are the scaled chart and the linear cost from the coordinates of
`scales.tex`.
-/

public section

namespace FPPLattice

open CurvatureVariance

/-- Linear approximation to the norm with the specified slope and transverse coefficient. -/
@[expose] noncomputable def scLinear (μ : PtNorm 1) (t b : ℝ) (z : Vertex 1) : ℝ :=
  (z.1 : ℝ) * slopeCost μ t + b * ((z.2 0 : ℝ) - t * z.1)

/-- Longitudinal coordinate normalized by the reference length. -/
@[expose] noncomputable def scCoordR (n : ℝ) (z : Vertex 1) : ℝ := (z.1 : ℝ) / n

/-- Transverse deviation from the line of slope `t`, normalized by the width `w`. -/
@[expose] noncomputable def scCoordY (t w : ℝ) (z : Vertex 1) : ℝ :=
  ((z.2 0 : ℝ) - t * z.1) / w

end FPPLattice
