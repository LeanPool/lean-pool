/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Radio.Universal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Goal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Sane

/-!
# Printer band in an outer venue
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT

open C02 Stamp Print

variable {P τ : Type} {ν : P → ℝ}
  {R : Rhythm ν} {D : Decor τ}

/-- Family of working printers realizing a venue. -/
structure Concert (V : Venue R Coord D) where
  /-- The towers of the venue. -/
  tower : V.Towers
  /-- The family of printers in the outer venue. -/
  U : Band R.outer V.w D
  works (a) : (U a).Works
  sane (a) : (U a).Sane
  tested (a : R.outer.Beat) : (U a).Tested (tower a.i a.v a.j)

attribute [instance] Concert.works Concert.sane

end OAI.NumberTheory.BSD.RADCOM.CT
