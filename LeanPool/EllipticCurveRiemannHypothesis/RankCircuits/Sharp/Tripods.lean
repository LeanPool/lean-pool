/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectrum.Action

/-! # Tripods -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum

/-- Axes for the gates. -/
abbrev Axis := Fin 7

/-- Ray data: line apartments for each ray pair and compatibility
between any choices on *distinct* axes. -/
structure Tripods (S : Scene) where
  /-- The chosen ray in `S.Y` for each axis and each index in `Fin 3`. -/
  ray : Axis → Fin 3 → S.Y
  line : ∀ (i : Axis) (r s : Fin 3), r ≠ s →
    ∃ a : S.Apt ℝ, a.y 1 = ray i r ∧ a.y (-1) = ray i s
  pair : ∀ (i j : Axis), i ≠ j → ∀ (r s r' s' : Fin 3), r ≠ s → r' ≠ s' →
    ∃ (G : Frame S) (x y : G.E), x ≠ 0 ∧ y ≠ 0 ∧
      G.apt.y x = ray i r ∧ G.apt.y (-x) = ray i s ∧
      G.apt.y y = ray j r' ∧ G.apt.y (-y) = ray j s'

end OAI.NumberTheory.RankCircuits.Sharp
