/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import Mathlib.Logic.Equiv.Prod

/-! # Swapping the last two coordinates of a triple -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable (A B C : Type*)

/-- Flip the last two coordinates. -/
def prodRightComm : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)

lemma prodRightComm_symm : (prodRightComm A B C).symm = prodRightComm A C B := rfl

lemma prodRightComm_apply (x : (A × B) × C) :
    prodRightComm A B C x = ((x.1.1, x.2), x.1.2) := rfl

end OAI.NumberTheory.Transcendence
