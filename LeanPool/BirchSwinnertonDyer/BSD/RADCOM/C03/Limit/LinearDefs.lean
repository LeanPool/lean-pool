/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Ultra
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Extras
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Linear limits

Linearity of the bundle limit data over a field demands just
linearity of the generic comparison map. Together with linearity
of the input and output coherent categories this ensures that
bundle arrows transport linearly, too.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}

/-- Abbreviation for linearity of the generic comparison. -/
abbrev Linear (L : Ultra U W V) (K : Type*) [Field K]
    [∀ i, (W i).G.Linear K] [V.G.Linear K] :=
  L.g.Linear K

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
