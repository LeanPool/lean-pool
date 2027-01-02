/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Defs

/-! # Definitions of panels at places -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

/-- Specialization as a lattice in the chosen window. -/
noncomputable def panel {W : Coh} (v : W.Place) (l u : ℝ)
    (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob :=
  v.latticeOf l u A (v.winSpec l u A X)

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
