/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.Statement

/-! # Assembly of the BSD development -/

namespace OAI.NumberTheory.BSD

/-- The two rank bounds suffice. Supply both proofs at final assembly. -/
public theorem of_bounds (upper : EllipticRank.Upper) (lower : Lower) : MainStatement := by
  intro E hE
  obtain ⟨unique, bound⟩ := upper E hE
  refine ⟨unique, ?_⟩
  intro L hL
  obtain ⟨a, ha, hr⟩ := (bound L hL).2
  exact ⟨a, ha, le_antisymm hr (lower E hE L hL a (le_of_eq ha.symm))⟩

end OAI.NumberTheory.BSD
