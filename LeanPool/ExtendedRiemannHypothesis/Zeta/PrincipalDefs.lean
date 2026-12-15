/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Principal prime ideals used in the zeta argument -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open IsDedekindDomain NumberField

/-- There are principal primes of absolute local degree one over arbitrarily large
rational primes, in any number field. (In the Galois case these rational primes
split completely.) This supplies the digit prime in the regular data in
Chapter 2. -/
def HasPrincipalPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.IsPrincipal ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      Nat.Prime v.asIdeal.absNorm ∧ n < v.asIdeal.absNorm

end OAI.NumberTheory.ExtendedRiemannHypothesis
