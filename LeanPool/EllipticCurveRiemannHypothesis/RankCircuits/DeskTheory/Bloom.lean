/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Laws
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Soil
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Graft
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Harvest and bloom under the prime number theorem -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Spectrum

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {S : Scene}

theorem harvest (pnt : PNT.Basic) (P : Setup K S) [Laws P] :
    Harvest P := by
  exact {
    high := fun _ _ s _ t => Fieldwork.high pnt s t
    highSub := Fieldwork.highSub pnt
    low := fun _ _ s _ t _ h => Fieldwork.low pnt s t h
  }

/-- Conditional on arena costs, local prism theory and PNT. -/
theorem bloom (pnt : PNT.Basic)
    {C : Config.Costs S K} (A : Arenas C) :
    ∃ P : Setup K S, Laws P ∧ Harvest P := by
  obtain ⟨P,l⟩ := exists_laws A
  exact ⟨P,l,harvest pnt P⟩

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
