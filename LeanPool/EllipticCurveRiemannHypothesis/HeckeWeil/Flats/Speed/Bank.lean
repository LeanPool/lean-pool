/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Wire

/-! Bundle a guess type and its encoding. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

structure Bank where
  α : Type
  [bus : Bus α]
  [pins : Finite (Pin α)]
  [fin : Fintype α]
  [ready : Ready α]

attribute [instance] Bank.bus Bank.pins Bank.fin Bank.ready

end OAI.NumberTheory.HeckeWeil.Flats.Speed
