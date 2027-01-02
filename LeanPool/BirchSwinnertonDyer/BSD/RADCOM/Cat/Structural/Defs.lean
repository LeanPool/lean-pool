/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs

/-! Structural arrows for biproducts and tensor distributivity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet}

/-- The swap arrow `X ⊞ Y → Y ⊞ X` of the biproduct. -/
def plusSwap (X Y : C.Ob) : C.Arr :=
  (X.snd Y).pair (X.fst Y)

/-- The associator arrow `(X ⊞ Y) ⊞ Z → X ⊞ (Y ⊞ Z)` of biproducts. -/
def plusAssoc (X Y Z : C.Ob) : C.Arr :=
  (X.fst Y ⊚ (X ⊞ Y).fst Z).pair
    ((X.snd Y ⊚ (X ⊞ Y).fst Z).pair ((X ⊞ Y).snd Z))

variable [C.Tensor]

/-- The distributivity arrow `(X ⊞ Y) * Z → (X * Z) ⊞ (Y * Z)`. -/
def plusMul (X Y Z : C.Ob) : C.Arr :=
  (X.fst Y * Z.id).pair (X.snd Y * Z.id)

/-- The distributivity arrow `X * (Y ⊞ Z) → (X * Y) ⊞ (X * Z)`. -/
def mulPlus (X Y Z : C.Ob) : C.Arr :=
  (X.id * Y.fst Z).pair (X.id * Y.snd Z)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
