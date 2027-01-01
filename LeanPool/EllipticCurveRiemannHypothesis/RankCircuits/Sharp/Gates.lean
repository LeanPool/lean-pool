/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Test.Transmission
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Realize.Console
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Flowering
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Gates from layers and digit supplies -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Encoder

/-- Gates from payload/layouts and local API. -/
theorem gates (layers : Local) (digits : DigitSupply)
    (layouts : Layouts) : GateStep := by
  have games : ConsoleSupply := by
    intro F _ _ S T P _ K _ _ _
    exact Console.supply K T P
  obtain ⟨C,hC,h⟩ := transmission layers digits layouts games
  exact ⟨C,hC,fun F _ _ _ => h F⟩

end OAI.NumberTheory.RankCircuits.Sharp
