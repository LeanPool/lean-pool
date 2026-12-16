/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Data

/-! A convenient combined task for a finite type. -/

namespace OAI.NumberTheory.Transcendence.Effective

/-- A joint task for deciding equality and computing a list of all elements. -/
@[expose] public noncomputable def finData (α : Type*) [ERep α] : ETask := decEqE α ∧ₑ listAll α

end OAI.NumberTheory.Transcendence.Effective
