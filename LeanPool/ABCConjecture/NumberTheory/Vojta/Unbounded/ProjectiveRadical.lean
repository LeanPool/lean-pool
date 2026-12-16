/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import Mathlib.NumberTheory.Height.NumberField

/-! # The projective height and radical of a tuple -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
open NumberField IsDedekindDomain

variable {ι E : Type} [Field E] [NumberField E]

/-- Absolute logarithmic projective height of a tuple. -/
def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- Logarithmic radical: primes where the orders aren't all the same,
counted with log norm / absolute degree. -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded
