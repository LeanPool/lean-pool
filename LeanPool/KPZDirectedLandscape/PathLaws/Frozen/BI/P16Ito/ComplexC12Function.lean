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

/-- A complex test function given by real and imaginary `C¹,²` components. -/
structure ComplexC12Function (ι : Type*) [Fintype ι] (T : ℝ≥0) where
  /-- The real component of the complex test function. -/
  re : C12Function ι T
  /-- The imaginary component of the complex test function. -/
  im : C12Function ι T

end PathLaws

end
