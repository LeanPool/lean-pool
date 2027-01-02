/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Statement
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical

/-! # The required search statement -/

namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

/-- The search `Statement` holds. -/
public class Required : Prop where
  holds : Statement

end OAI.NumberTheory.BSD.RADCOM.Find.Search
