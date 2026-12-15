/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- This file extracts the shared real-arithmetic lemmas.

module

public import LeanPool.YuHalfStability.QStab.Stage2.PairExpr
public import Mathlib.Analysis.Real.Sqrt

/-! # The real interpretation of the pair-certificate arithmetic -/

@[expose] public section

namespace QStab.Sec9

/-- The real arithmetic `Arith ℝ` instantiating `QStab.Sec9.Arith` with standard real operations and
`Real.sqrt`. -/
noncomputable def realArith : Arith ℝ where
  ofRat n d := (n : ℝ) / (d : ℝ)
  add a b := a + b
  neg a := -a
  mul a b := a * b
  inv a := a⁻¹
  sqrt a := Real.sqrt a
  sq a := a * a

end QStab.Sec9
