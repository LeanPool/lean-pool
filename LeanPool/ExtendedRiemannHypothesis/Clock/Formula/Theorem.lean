/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Clock.Formula.API
import LeanPool.ExtendedRiemannHypothesis.Clock.Window.Template
import LeanPool.ExtendedRiemannHypothesis.Clock.Formula.Assemble

/-!
# The clock correction formula

Combine the algebraic construction of the correction template with its efficient realization.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Existence of the correction formula (one job at the formal level). -/
public theorem formulaThm : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
