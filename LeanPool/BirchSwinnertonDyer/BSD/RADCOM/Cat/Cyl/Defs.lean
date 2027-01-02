/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Extra

/-! # Cylinder definitions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Sum of two cylinders; dual operation to the rectangle `U * V`. Synonym for `Ob.cross`; prefer
`X.cross Y U V`. -/
abbrev cyl (C : Sheet) [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  X.cross Y U V

end OAI.NumberTheory.BSD.RADCOM.Sheet
