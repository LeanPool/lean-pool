/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionGradient

/-! # C12 function product gradient -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The spatial derivative of a product, computed by the product rule. -/
noncomputable def C12Function.productGradient {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F G : C12Function ι T) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  F.toFun (u.val : ℝ) x • G.gradient u x + G.toFun (u.val : ℝ) x • F.gradient u x

end PathLaws

end
