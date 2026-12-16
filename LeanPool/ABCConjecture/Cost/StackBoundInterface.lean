/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ExtendedRiemannHypothesis.Price.Defs
public import LeanPool.ABCConjecture.Cost.Stack

/-!
# Uniform price bounds for stacks: interface

Corollary of StackBound.Spec, specialized to the parameters actually used.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Cost

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Data
variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-- Benchmark interval condition for a stack over the ring of integers. -/
structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P

end Data

/-- Uniform price bound for stacks.
Probe ranks are needed here; we use `Decodable` to obtain them. -/
def BoundSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K), d.Decodable →
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i)

end OAI.NumberTheory.ABC.Cost
