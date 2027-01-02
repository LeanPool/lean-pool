/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs

/-! # Product length definitions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

/-- Rectangle lengths are multiplicative on fibers. -/
class ProductLength (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] : Prop where
  len_one : len (1 : C.Cut) = 1
  len_mul {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → len (U * V) = len U * len V

end OAI.NumberTheory.BSD.RADCOM.Sheet
