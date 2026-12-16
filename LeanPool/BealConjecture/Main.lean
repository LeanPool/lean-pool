/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

/-
This formalization uses Lean and the work of the mathlib Community,
“The Lean Mathematical Library” (CPP 2020), https://doi.org/10.1145/3372885.3373824.
The original computations used Python, NumPy and SymPy. Lean checks the finite computations here.
-/
module

public import LeanPool.BealConjecture.Signatures
public import LeanPool.BealConjecture.SpectralBound.Inequality
public import LeanPool.BealConjecture.Cyclic.LocalEstimate
public import LeanPool.BealConjecture.Cyclic.Bridge
public import LeanPool.BealConjecture.Cyclic.DegreeSixBound
public import LeanPool.BealConjecture.Cyclic.DegreeTwelveEstimate
public import LeanPool.BealConjecture.Cyclic.Rational
public import LeanPool.BealConjecture.Pair
public import LeanPool.BealConjecture.TwoCubes.Main
public import LeanPool.BealConjecture.Edwards.Main
public import LeanPool.BealConjecture.Mordell.Signature34
public import LeanPool.BealConjecture.Klein.Signature347

/-!
# Beal's conjecture

The spectral inequality bounds primitive sums. The signature split combines
these bounds with descent and finite exclusions for the small exponents.
-/

@[expose] public section

namespace OAI.NumberTheory.Beal

open Cyclic

/-- Every positive solution with all three exponents at least three has a common prime. -/
theorem conjecture :
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  have height := global_of_spectral @Spectral.inequality localBridge
  have rationalHeightBound := rationalBounds height
  have degreeSixBound := degreeSix_of_global height
  have degreeTwelveBound := Cyclic.degreeTwelve_of_global height
  exact conjecture_of_signature_families
    (Pair.exclude rationalHeightBound degreeSixBound degreeTwelveBound)
    (exclude33k height)
    (Edwards.exclude345 degreeSixBound degreeTwelveBound)
    (Mordell.exclude34 rationalHeightBound degreeSixBound degreeTwelveBound Klein.finite347)

end OAI.NumberTheory.Beal
