/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12Function

/-! # C12 function gradient -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The spatial derivative of the real test function as a continuous linear map. -/
noncomputable def C12Function.gradient {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (F : C12Function ι T) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  fderiv ℝ (F.toFun (u.val : ℝ)) x

end PathLaws

end
