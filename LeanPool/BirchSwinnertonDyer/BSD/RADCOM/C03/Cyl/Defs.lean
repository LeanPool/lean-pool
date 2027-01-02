/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Cyl.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Defs

/-! # Definitions for cylinders -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Sum of two cylinders on generic fibres of bundles. -/
abbrev cyl (W : Coh) (A B : W.C.Ob) : W.G.Cut → W.G.Cut → W.G.Cut :=
  (W.η.ob A).cross (W.η.ob B)

end OAI.NumberTheory.BSD.RADCOM.Coh
