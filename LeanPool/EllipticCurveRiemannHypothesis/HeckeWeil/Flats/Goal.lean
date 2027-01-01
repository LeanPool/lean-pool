/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.TripSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Euc.Frame

/-! # Target statements for speed, diagonalization and barrier -/

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Flats

open Euc (Flat)

-- Feedback goal: see Press.FeedbackAPI.

/-- The speed statement: for `k ≥ 2`, if flats fail at `k + 1` then `Scale.Speed` holds at all large
scales. -/
class SpeedAPI : Prop where
  speed (k : ℕ) : 2 ≤ k → ¬Flat (k + 1) → Scale.Large k Scale.Speed

/-- The diagonalization statement: for `k ≥ 2`, at all large scales `Feedback` and `Speed` together
imply `Trip`. -/
class DiagonalAPI : Prop where
  diagonal (k : ℕ) : 2 ≤ k →
    Scale.Large k fun c => c.Feedback → c.Speed → c.Trip

/-- The barrier statement: for `k ≥ 2`, if `Flat k` holds then `Trip` fails at all large scales. -/
class BarrierAPI : Prop where
  barrier (k : ℕ) : 2 ≤ k → Flat k → Scale.Large k fun c => ¬c.Trip

end OAI.NumberTheory.HeckeWeil.Flats
