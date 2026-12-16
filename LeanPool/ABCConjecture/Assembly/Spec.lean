/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Obstruction
public import LeanPool.ABCConjecture.Cost.Data

/-!
# Assembly specification

End result of §8: probes and certificates give transport data at any
required height relative to log dimensions. Compare Proposition
'Assembly'.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Assembly

/-- Probes with polynomial certificates give transport data. -/
def Spec : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    seed.GivesProbes K → ∀ h₀ : ℝ, ∃ d : Cost.Data K σ, (∀ i, d.Wins i) ∧ d.Tall h₀ ∧ d.Decodable

end OAI.NumberTheory.ABC.Assembly
