/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Leaf.Channel
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Real

/-!
Hyper counterparts of Leaf channels. Basic definitions only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf

open NSA

/-- The internal type of probability distributions on `P`. -/
@[internal] def HProb (P : Obj) : Obj := ★(Prob P)
/-- The internal type of channels with input `P`. -/
@[internal] def HChannel (P : Obj.{0}) : Obj := ★(Channel P)

namespace HChannel

variable {P Q : Obj.{0}}

/-- The output type of an internal channel. -/
@[internal] def out (K : HChannel P) : Obj := ★(K.Out)

instance (K : HChannel P) : HFinite (out K) := by standardize; infer_instance

/-- The output distribution of the channel at input `p`. -/
@[internal] def k (K : HChannel P) (p : P) : HProb (out K) := ★(K.k p)

/-- The deterministic channel of the function `x`. -/
@[internal] def delta [f : HFinite Q] (x : P ⟶ᵢ Q) : HChannel P :=
  ★(letI := f; Channel.delta x)

/-- The channel precomposed with `f`. -/
@[internal] def pull (K : HChannel P) (f : Q ⟶ᵢ P) : HChannel Q := ★(K.pull f)

/-- The product of two channels on a common input. -/
@[internal] def prod (K L : HChannel P) : HChannel P := ★(K.prod L)

end HChannel

end OAI.NumberTheory.RankCircuits.Leaf
