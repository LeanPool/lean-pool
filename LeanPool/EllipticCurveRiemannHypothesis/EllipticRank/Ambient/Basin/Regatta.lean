/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Basin.Fair
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Basin.Hoist
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Gauges
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Regatta -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

/-- Sweep target: complete the printing on every fair boat.
See OAI.NumberTheory.RankCircuits/Rectangle/Install/Bind. -/
def Regatta : Prop :=
  ∀ z : Boat, Fair z →
    ∃ h : Printing z.toSheets, Pages (z.hoist h) ∧ Gauges (z.hoist h) ∧
      ∃ a : Air (z.hoist h), AirPage a

end OAI.NumberTheory.RankCircuits.Square
