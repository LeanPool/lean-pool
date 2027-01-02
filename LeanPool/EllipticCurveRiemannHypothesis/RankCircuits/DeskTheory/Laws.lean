/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Crown
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Sensors
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Existence of laws -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Spectrum

/-- Conditional on arena costs and local W rules. -/
theorem exists_laws {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {C : Config.Costs S K} (A : Arenas C) :
    ∃ P : Setup K S, Laws P := by
  obtain ⟨k, ⟨E⟩⟩ := exists_estate A
  exact ⟨k.setup, @Laws.mk _ _ _ _ _ E.probing E.grading E.angular E.sensors⟩

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
