/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import LeanPool.ExtendedRiemannHypothesis.Comparison.Gain
public import LeanPool.ExtendedRiemannHypothesis.DigitSum.UnboundedGain
public import LeanPool.ExtendedRiemannHypothesis.Read.FreeCost
public import LeanPool.ExtendedRiemannHypothesis.Clock.Digit
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Pulse
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Theorem

/-!
# Geometric side of the finite comparison

Here we integrate the digit theorem (pulse construction plus high-digit
upgrade) and the assembly theorem.
-/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Primes

attribute [local instance] readKnowledge

/-- Digit theorem for the comparison with arbitrary cold plane prices. -/
theorem hasDigitCircuits {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J :=
  Clock.digit finiteRead Fan.splitting Resonance.pulse Q hq sa H J

/-- Geometric construction: any desired lower bound on gain can be
achieved by admissible examples at sufficiently large regular scales.
See `GainLowerBound` for the quantifiers. -/
theorem gainLowerBound : GainLowerBound := by
  intro K _ _ Q hq sa H J
  exact DigitSum.unboundedGain_of_digitCircuits (hasDigitCircuits Q hq sa H J)

end OAI.NumberTheory.ExtendedRiemannHypothesis
