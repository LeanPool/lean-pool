/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionGradient
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionGenerator

/-! # C12 function product generator -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The generator of the product, including the covariance pairing of the spatial gradients. -/
noncomputable def C12Function.productGenerator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F G : C12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℝ :=
  F.toFun (u.val : ℝ) x * G.generator a u x +
    G.toFun (u.val : ℝ) x * F.generator a u x +
    ∑ i, ∑ j, a i j * F.gradient u x (EuclideanSpace.single i 1) *
      G.gradient u x (EuclideanSpace.single j 1)

end PathLaws

end
