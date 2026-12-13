/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Activation.Sensor.Defs
public import LeanPool.ExtendedRiemannHypothesis.Activation.Gain.VTag
public import LeanPool.ExtendedRiemannHypothesis.Activation.Low.Local
public import LeanPool.ExtendedRiemannHypothesis.Primes.Frob
public import LeanPool.ExtendedRiemannHypothesis.Primes.Scale

/-!
# Tag eligibility from the low sensors
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

/-- The low sensors provide tag-`m` certificates for a signal at the core band,
at primes with specified Frobenius `g`.

Quantify also over systems with additional sensors, to have this predicate
ready to use after each stage of the high sensor construction.
Radius need only be uniform in the place and horizontal coordinate. -/
def Eligible (s : Scale q P) (g : Gal(K/ℚ)) (V : View Plane L)
    (S : Sensors (𝓞 K) L) (z : L → 𝓞 K) : Prop :=
  ∀ T : Sensors (𝓞 K) L, (∀ ⦃w t⦄, S.Has w t → T.Has w t) →
    ∃ ρ > 0, ∀ v : FinPlace K, IsFrob v g → s.m < v.resPrime.val →
      ∀ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier →
        ((T.map v.toWhole).bose V).VTag v.resPrime.val s.m (v.toWhole ∘ z)
          (fun f => ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
