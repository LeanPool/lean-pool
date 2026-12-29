/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.TripSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Euc.Frame

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Flats

open Euc (Flat)

-- Feedback goal: see Press.FeedbackAPI.

class SpeedAPI : Prop where
  speed (k : ℕ) : 2 ≤ k → ¬Flat (k + 1) → Scale.Large k Scale.Speed

class DiagonalAPI : Prop where
  diagonal (k : ℕ) : 2 ≤ k →
    Scale.Large k fun c => c.Feedback → c.Speed → c.Trip

class BarrierAPI : Prop where
  barrier (k : ℕ) : 2 ≤ k → Flat k → Scale.Large k fun c => ¬c.Trip

end OAI.NumberTheory.HeckeWeil.Flats
