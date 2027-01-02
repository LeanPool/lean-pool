/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Degree.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Defs

/-! # Energy inequality service for sections -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11

/-- Theorem interface stating that the grid lattice `g.dLat A` satisfies `EIGood` with the Euler
term `g.euler A`. -/
class SectionEI : Prop where
  good
    {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
    {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (g : Grid V I Λ) (A : Atlas I Λ) :
    (g.dLat A).EIGood (g.euler A)

end OAI.NumberTheory.BSD.RADCOM.C11
