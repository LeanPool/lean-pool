/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionEval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionGradient

/-! # Complex C12 function product gradient -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The complex spatial derivative of the product of two tests. -/
noncomputable def ComplexC12Function.productGradient
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : ComplexC12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
  F.eval u x • G.gradient u x + G.eval u x • F.gradient u x

end PathLaws

end
