/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Defs

/-! # Section dimensions and uniqueness of divisor data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Module

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

namespace AG.Line.HasDiv

open Classical in
/-- The Riemann–Roch number in degree zero cohomology. -/
def h0 (d : ℤ) (a : E.Point F) : ℕ :=
  if d = 0 ∧ a = 0 then 1 else d.toNat

end AG.Line.HasDiv

open Line.HasDiv

/-- Hypothesis class: sections of a line with data `(d, a)` have dimension `h0 d a`, and the data
`(d, a)` of a line are unique. -/
class Unary : Prop where
  sections : ∀ {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F}, L.HasDiv d a →
    Module.Finite F L.sects ∧ finrank F L.sects = h0 d a
  unique : ∀ {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d e : ℤ} {a b : E.Point F},
    L.HasDiv d a → L.HasDiv e b → d = e ∧ a = b

namespace AG.Line.HasDiv

variable {L : Line (E.X F)} {d e : ℤ} {a b : E.Point F}
  (h : L.HasDiv d a)

include h

end AG.Line.HasDiv
end OAI.NumberTheory.BSD.RADCOM
