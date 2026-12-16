/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.Gauss.Core
import LeanPool.BealConjecture.Gauss.MeanFormula
import LeanPool.BealConjecture.Gauss.Extend
import LeanPool.ExtendedRiemannHypothesis.Price.Global

/-!
## A Gauss system satisfying product formula on constant tensors
-/

namespace OAI.NumberTheory.Beal.Gauss

public theorem exists_core {A K : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A]
    (i : K →+* A) : ∃ S : System i, Core S := by
  obtain ⟨H,h⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf A
  obtain ⟨B,_,_,a,e⟩ := exists_extending A
  exact core_of_prices h e i

end OAI.NumberTheory.Beal.Gauss
