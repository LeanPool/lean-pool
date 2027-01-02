/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Builder.Whiskering
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length

/-! # Whiskering extension task -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open OAI.NumberTheory.HeckeWeil.AR

/-- Presentation of pure tensor on the generators by wires. -/
class Whiskering.Available : Prop where
  hasExtension {C : Sheet} [C.Length] [C.Ranked]
    {t : Whiskering C} {w : Wires C} :
    t.Laws w → t.RankTest len → t.HasExtension w

end OAI.NumberTheory.BSD.RADCOM.Builder
