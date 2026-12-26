/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.IsSpatialC2

/-! # Spatial hessian -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The second spatial Fréchet derivative at a specified time and point. -/
noncomputable def spatialHessian {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : {F : Set.Iic T → EuclideanSpace ℝ ι → ℝ // IsSpatialC2 F})
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (F.val u)) x

end PathLaws

end
