/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Statements
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Base-field cost and relative ramification -/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Vojta.Unbounded

/-- Base-field cost Bᵤ(F). -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification T(E/F). -/
def charge (F E : Type) [Field F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded
