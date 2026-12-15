/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import LeanPool.ExtendedRiemannHypothesis.Read.FiniteRead
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Contract

import LeanPool.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
import LeanPool.ExtendedRiemannHypothesis.Clock.JobTheorem
import LeanPool.ExtendedRiemannHypothesis.Clock.Bits.Result

/-!
# Full digits

Putting together all the pieces of the clock upgrade: given the split theorem, the pulse theorem
and read results, get full digits at all indices.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Primes

/-- Full digit theorem (given splitting, pulse and read results). -/
theorem digit (read : FiniteRead) (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo, seeds⟩ := pulse Q hq sa H J
  exact Upgrade.digit read bits_thm (jobThm split) hq lo seeds

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
