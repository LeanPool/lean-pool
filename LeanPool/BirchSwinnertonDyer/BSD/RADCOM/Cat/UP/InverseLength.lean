/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Inverse
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Map

/-!
# Inverse preserves length
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} [C.Length] [D.Length] (F : C.Map D)

instance [F.Total] [F.ObBijective] [F.PP] [F.Embeds] [F.LengthPreserving] :
    F.inverse.LengthPreserving where
  len_cut d u := by
    rw [← F.len_cut (F.dom_all _) (F.inverse.cut_le_full d u), cut_inverse]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
