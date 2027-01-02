/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Defs

/-! Projectors (idempotents), complements and signs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
variable {C : Sheet}

/-- An idempotent endomorphism `p` of the object `X`. -/
structure Proj (p : C.Arr) (X : C.Ob) : Prop extends p.On X X where
  idem : p ⊚ p = p

/-- A projector on `X` whose image is the cut `U`. -/
structure ProjOn (p : C.Arr) (X : C.Ob) (U : C.Cut) : Prop extends p.Proj X where
  im : p.im = U

/-- The complementary projector `1 - p`. -/
def rest (p : C.Arr) : C.Arr := p.src.id - p
/-- The sign operator `1 - 2p` associated with `p`. -/
def sign (p : C.Arr) : C.Arr := p.src.id - (p + p)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
