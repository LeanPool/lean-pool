/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
public import Mathlib.Data.PNat.Defs
public import Mathlib.Analysis.Real.Sqrt

/-! Physical spatial and height coordinates for the scaled MQR contour factors. -/

@[expose] public section

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Position difference on the spatial mesh of width `ε / 2`. -/
noncomputable def airySpatialCoord (ε : TASEP.Positive) (y p : ℤ) : ℝ :=
  ε.val * ((p - y : ℤ) : ℝ) / 2

/-- Height difference on the mesh of width `√ε`, with the time drift removed. -/
noncomputable def airyHeightCoord (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ) : ℝ :=
  Real.sqrt ε.val * (2 * (n.val : ℝ) + ((p - y : ℤ) : ℝ) -
    r.val / (ε.val * Real.sqrt ε.val))

end KPZDirectedLandscape.KPZFixedPoint
