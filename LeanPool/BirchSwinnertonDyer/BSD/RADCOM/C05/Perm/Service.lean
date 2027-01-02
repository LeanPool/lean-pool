/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat

/-! # Separating permutations service -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- The statement that categorical separation implies `HasPerm` for suitable sheets. -/
class PermService : Prop where
  hasPerm {C : Sheet} [C.Length] [C.Complete] [C.Linear ℚ] {D₀ : ℕ → ℕ} :
    Sep.CatSep D₀ C → HasPerm C

end OAI.NumberTheory.BSD.RADCOM
