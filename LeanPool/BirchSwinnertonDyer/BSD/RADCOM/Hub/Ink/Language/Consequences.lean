/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Ink.Page
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Positive.Signature
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Ink.Language
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Ink.Compact

/-! # Consequences of `PageCompactness` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

variable {X Y Z : Type 1} {W V : Coh}

/-- The positive theory of pages: consistency of diagrams, closed under renaming and compact. -/
def theory : Positive.Theory language where
  Consistent := Consistent
  maps := by
    rintro X Y f D E m ⟨W,s,R,h⟩
    exact ⟨W,s,R.pull f,fun d hd => (R.pull_holds f _).mpr (h (m hd))⟩
  compact := PageCompactness.consistent

end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
