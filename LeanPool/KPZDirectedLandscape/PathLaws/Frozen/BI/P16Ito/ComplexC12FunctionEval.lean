/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12Function
public import Mathlib.Basic.Complex.Basic

/-! # Complex C12 function eval -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- Evaluate a complex test by combining its real and imaginary components. -/
noncomputable def ComplexC12Function.eval {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : ComplexC12Function ι T) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) : ℂ :=
  (F.re.toFun (u.val : ℝ) x : ℂ) + Complex.I * (F.im.toFun (u.val : ℝ) x : ℂ)

end PathLaws

end
