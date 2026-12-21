/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.ComplexC12Function
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12FunctionGradient
public import Mathlib.Analysis.CStarAlgebra.Classes

/-! # Complex C12 function gradient -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The complex spatial derivative with respect to the real Euclidean coordinates. -/
noncomputable def ComplexC12Function.gradient {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : ComplexC12Function ι T) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (F.re.gradient u x) +
    Complex.I • (Complex.ofRealCLM.comp (F.im.gradient u x))

end PathLaws

end
