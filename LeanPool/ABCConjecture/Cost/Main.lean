/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Cost.FinalAssembly
import LeanPool.ABCConjecture.HeightPrice.Close
import LeanPool.ABCConjecture.Cost.UpperRecovery
import LeanPool.ABCConjecture.Cost.StackBoundApply
import LeanPool.ABCConjecture.Cost.MarkedResult
import LeanPool.ABCConjecture.Cost.TailResult
import LeanPool.ABCConjecture.Cost.RestoreResult
import LeanPool.ABCConjecture.Cost.FocusResult

/-!
# Price obstruction (ABC §§9–12)

Statement: `ABC.Cost.Data`.
Assembly by component interfaces: `ABC.Cost.FinalAssembly`.
Here we discharge those interfaces.
-/

namespace OAI.NumberTheory.ABC.Cost

/-- Price with menu and recovery. -/
public theorem prices (K : Type) [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  exact ⟨H, menu, recovery_of_productFormulaAt H pf⟩

/-- Price jump at a single winning label
This version uses the stacked form of the tensor comparison. -/
public theorem price_jump : PriceJump :=
  price_jump_of boundSpec markedBound (testSpec tailSpec) activation

/-- Transport and saving are incompatible (`assembly:impossible`). -/
public theorem no_transport : NoTransport :=
  noTransport_of prices boundSpec price_jump

end OAI.NumberTheory.ABC.Cost
