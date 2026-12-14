/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Clock.Pitch
public import LeanPool.ExtendedRiemannHypothesis.Clock.Tag.Speed
public import LeanPool.ExtendedRiemannHypothesis.Clock.Geometry.Rigid
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Seed.Endpoint
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Tree

/-!
# Scene of a fan for a clock pitch

This specializes `Tag.Scene`. Given bin times and end bins and a wall per bin,
we take the cones given by the closed fan and spectral bounds via rigid approximation.
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch

open Fan (Bin)

variable {p : Params}

/-- Geometric regions and spectral bounds for a clock pitch, given a timed fan
and its walls. -/
def scene (j : Pitch p) {n} (fan : Fan n)
    (time : Bin n → ℝ) (ends : Finset (Bin n)) (walls : Bin n → Cell) :
    Tag.Scene (Bin n) where
  time := time
  ends := ends
  cone i := {P | ∀ v ∈ fan.sides i, 0 ≤ P.coord v}
  safe i := {P | ∀ᶠ x in P.rigid, (walls i).support x ≤ 3 / 4}
  anchor := {P | ∀ᶠ x in P.rigid, j.Uy.support x ≤ 3 / 4}
  letter := {P | ∀ᶠ x in P.rigid, j.Ux.support x ≤ 3 / 4}
  endpoint := {P | j.Iw.Endpoint P}
  rest := {P | P.ClockHoriz ∧ ¬ j.Iw.Endpoint P}

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
