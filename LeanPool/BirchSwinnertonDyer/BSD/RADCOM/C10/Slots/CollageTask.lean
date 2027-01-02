/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Collage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.AtomLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Law

/-! # Existence of natural collages -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- The hypothesis that all good islands admit a natural collage. -/
class HasCollages : Prop where
  exists_collage {s : Kit} [s.AtomLaw] [s.PPLaw]
      {Ω : Samples} {g : Prog s Ω} {ι : Type} [Fintype ι]
      {A : Islands g ι} :
    A.Good → ∃ D : Collage A, D.Natural

end OAI.NumberTheory.BSD.RADCOM.C10
