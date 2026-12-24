/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionEval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionGradient
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12FunctionGenerator

/-! # Complex C12 function product generator -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The generator applied to the product of two complex tests. -/
noncomputable def ComplexC12Function.productGenerator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F G : ComplexC12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℂ :=
  F.eval u x * G.generator a u x + G.eval u x * F.generator a u x +
    ∑ i, ∑ j, (a i j : ℂ) * F.gradient u x (EuclideanSpace.single i 1) *
      G.gradient u x (EuclideanSpace.single j 1)

end PathLaws

end
