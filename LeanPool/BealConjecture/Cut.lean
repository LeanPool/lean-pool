/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Cone.Sector

/-! # Truncation parameters for the spectral estimates -/

@[expose] public section
namespace OAI.NumberTheory.Beal
open Cone

/-- A reading has input type `I`, and is asked for across `J`. -/
@[ext] structure Cut where
  /-- The i of `Cut`, of type `Sector`. -/
  I : Sector
  /-- The j of `Cut`, of type `Sector`. -/
  J : Sector
  le : J ≤ I

/-- The full of type `Cut` used in the cut construction. -/
@[simps] def Cut.full (I : Sector) : Cut := ⟨I,I,le_rfl⟩

end OAI.NumberTheory.Beal
