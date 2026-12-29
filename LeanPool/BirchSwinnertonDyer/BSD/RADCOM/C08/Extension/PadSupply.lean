/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.ActionDefs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.CoreAction
open OAI.NumberTheory.HeckeWeil.AR

def PadSupply {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop :=
  ∃ A : W.C.Ob, W.Neutral A ∧ W.r A = 1 ∧
    ∀ b : ℝ, 0 ≤ b → ∀ ε : ℝ, 0 < ε →
      ∃ X, Φ.Code A X ∧ 1 - ε < len X ∧
        (W.slope (W.pre A X)).call (-b) + (W.slope (W.pre A X)).put (-b) ≤ ε

end OAI.NumberTheory.BSD.RADCOM.CoreAction
