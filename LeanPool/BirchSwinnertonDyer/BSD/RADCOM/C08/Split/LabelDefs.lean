/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Slot
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Label.SheetDefs

/-! # Labels and slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Slot

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked]
  {X Y : C.Ob} {G : Type*} [MeasurableSpace G]

/-- Extension of a label along a slot. Use with product length. -/
def lab (s : Slot X Y) (L : Label X.End G) : Label Y.End G := L.post s.op

end OAI.NumberTheory.BSD.RADCOM.Split.Slot
