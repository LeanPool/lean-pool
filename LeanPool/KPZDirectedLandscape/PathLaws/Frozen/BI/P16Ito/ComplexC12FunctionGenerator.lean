/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12Function
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionGenerator
public import Mathlib.Basic.Complex.Basic

/-! # Complex C12 function generator -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The complex generator obtained by applying the real generator to each component. -/
noncomputable def ComplexC12Function.generator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F : ComplexC12Function ι T) (a : Matrix ι ι ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℂ :=
  (F.re.generator a u x : ℂ) + Complex.I * (F.im.generator a u x : ℂ)

end PathLaws

end
