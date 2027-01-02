/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Pad.Defs

/-! # Distinguished cuts: regular cuts at probe zero -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Words

/-- The distinguished cuts of `X`: those regular for the word chart at the zero probe. -/
def distinguish {C : Sheet} [C.Tensor] {X : C.Ob} {P : Type} [Zero P]
    (w : Words X P) : Realize.Distinguish X :=
  fun _ _ _ _ => (w.chart 0).Reg

end OAI.NumberTheory.BSD.RADCOM.C11.Words
