/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.SpatialHessian

/-! # Spatial taylor remainder -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The spatial Taylor error after subtracting the linear and quadratic terms. -/
noncomputable def spatialTaylorRemainder {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : {F : Set.Iic T → EuclideanSpace ℝ ι → ℝ // IsSpatialC2 F})
    (u : Set.Iic T) (x h : EuclideanSpace ℝ ι) : ℝ :=
  F.val u (x + h) - F.val u x - fderiv ℝ (F.val u) x h -
    (1 / 2 : ℝ) * spatialHessian F u x h h

end PathLaws

end
