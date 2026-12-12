/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Construction.OcEpsilon

/-! The cell length `ℓ = e/√ν`. -/

@[expose] public section

namespace AVRegularity

/-- `ℓ = e/√ν`, `e = ε_m`. -/
noncomputable def ocEll (q : ℝ) (Λ m : ℕ) (ν : ℝ) : ℝ := ocEpsilon q Λ m / Real.sqrt ν

end AVRegularity
