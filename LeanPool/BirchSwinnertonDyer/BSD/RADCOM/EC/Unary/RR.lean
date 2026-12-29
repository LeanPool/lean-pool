/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Module

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

namespace AG.Line.HasDiv

def hq (d : ℤ) (a : E.Point F) : ℕ → ℕ
  | 0 => h0 d a
  | 1 => h0 (-d) a
  | _ + 2 => 0

end AG.Line.HasDiv
open Line.HasDiv

class UnaryRR : Prop where
  table : ∀ {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F}, L.HasDiv d a →
    ∀ q, Module.Finite F (L.H q) ∧ finrank F (L.H q) = hq d a q

namespace AG.Line.HasDiv

variable {L : Line (E.X F)} {d : ℤ} {a : E.Point F} (h : L.HasDiv d a)
include h

end AG.Line.HasDiv
end OAI.NumberTheory.BSD.RADCOM
