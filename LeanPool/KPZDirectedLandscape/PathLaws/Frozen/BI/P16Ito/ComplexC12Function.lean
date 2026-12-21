/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.C12Function

/-! # Complex C12 function -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

structure ComplexC12Function (ι : Type*) [Fintype ι] (T : ℝ≥0) where
  re : C12Function ι T
  im : C12Function ι T

end PathLaws

end
