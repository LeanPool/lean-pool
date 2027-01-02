/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.ActionDefs

/-! # Pad supply condition -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.CoreAction
open OAI.NumberTheory.HeckeWeil.AR

/-- Some unit-rank neutral object has codes of length near `1` with arbitrarily small pricing error
at every slope `-b`. -/
def PadSupply {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop :=
  ∃ A : W.C.Ob, W.Neutral A ∧ W.r A = 1 ∧
    ∀ b : ℝ, 0 ≤ b → ∀ ε : ℝ, 0 < ε →
      ∃ X, Φ.Code A X ∧ 1 - ε < len X ∧
        (W.slope (W.pre A X)).call (-b) + (W.slope (W.pre A X)).put (-b) ≤ ε

end OAI.NumberTheory.BSD.RADCOM.CoreAction
