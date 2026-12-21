/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12Function
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.SpatialHessian

/-! # C12 function generator -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The time derivative plus half the contraction of the covariance with the spatial Hessian. -/
noncomputable def C12Function.generator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ≥0} (F : C12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℝ :=
  F.timeDeriv (u.val : ℝ) x + (1 / 2 : ℝ) *
    ∑ i, ∑ j, a i j * spatialHessian
      ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end PathLaws

end
