/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Flags

/-! # Strict cuts of flags -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

/-- Strict level (`x > t`). Compare HW.AR.cut for weak levels. -/
def strictCut {X : Type*} [Flags X] (x : X) (t : ℝ) : Obj X :=
  ⨆ s > t, cut x s

end OAI.NumberTheory.BSD.RADCOM
