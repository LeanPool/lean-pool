/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Primes.Scale
public import LeanPool.ExtendedRiemannHypothesis.Primes.Frob

/-!
# Prime excess
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Prime excess at a regular scale (equation a:excess).
`h` is the *inverse* of the selected arithmetic Frobenius.
The weight already includes `(p-1)/p^2 * log p`. -/
def Scale.Excess {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (h : Gal(K/ℚ)) : Prop :=
  BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (primeWeight h⁻¹)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
