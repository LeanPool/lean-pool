/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The logarithmic root discriminant -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField Real

/-- The logarithmic root discriminant. -/
def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K

variable (K : Type*) [Field K] [NumberField K]

lemma logRootDiscriminant_nonneg : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  refine div_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end OAI.NumberTheory.ABC
