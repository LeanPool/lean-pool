/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.IsSpatialC2
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # C12 function -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- A real function with one continuous time derivative and two continuous spatial derivatives. -/
structure C12Function (ι : Type*) [Fintype ι] (T : ℝ≥0) where
  /-- The value of the time-dependent function at a spatial point. -/
  toFun : ℝ → EuclideanSpace ℝ ι → ℝ
  /-- The specified time derivative of the function. -/
  timeDeriv : ℝ → EuclideanSpace ℝ ι → ℝ
  spatialC2 : IsSpatialC2 (fun u : Set.Iic T => toFun (u.val : ℝ))
  continuous : Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
    toFun (z.1.val : ℝ) z.2)
  continuous_gradient : Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
    fderiv ℝ (toFun (z.1.val : ℝ)) z.2)
  continuous_timeDeriv : Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
    timeDeriv (z.1.val : ℝ) z.2)
  hasDerivWithinAt : ∀ (u : Set.Iic T) (x : EuclideanSpace ℝ ι),
    HasDerivWithinAt (fun t => toFun t x) (timeDeriv (u.val : ℝ) x)
      (Set.Icc (0 : ℝ) (T : ℝ)) (u.val : ℝ)

end PathLaws

end
