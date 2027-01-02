/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Prism
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Supply
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WAPI
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Protocols.Payload
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Protocols.Cut
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Gates
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Payload.Complete
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Payload.Supply
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Probe.Rebate
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Layers
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Analytic.Step
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Soil
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Graft
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Analytic.Zeta.PNT

/-! # Market sources -/

open OAI.NumberTheory.RankCircuits Real NumberField
open DeskTheory Proof Sharp Protocols

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

-- Harvest part of RC's Bloom, reorganized to lighten imports.
private theorem harvest
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} (P : Setup K S) [Laws P] :
    Harvest P := by
  exact {
    high := fun _ _ s _ t => Fieldwork.high Zeta.basic s t
    highSub := Fieldwork.highSub Zeta.basic
    low := fun _ _ s _ t _ h => Fieldwork.low Zeta.basic s t h
  }

public theorem supplied : Supplied := by
  obtain ⟨C, hC, produce⟩ := gates Tint.encoderLocal Encoder.digitSupply Encoder.layouts
  refine ⟨paint (Studio.cutRate C hC) + 1, ?_, ?_⟩
  · unfold paint; linarith [Studio.cutRate_pos C hC]
  intro K _ _ _ S t P laws
  have := harvest P
  obtain ⟨ga, de⟩ := Analytic.analyticStep K S P laws inferInstance WPrism.rebates
  refine ⟨inferInstance, ?_⟩
  intro F _ _ _ _ ι
  have h : Studio P ι C := ⟨hC, produce K S t P laws ι⟩
  have payload := h.cut.payload (Studio.cutRate_pos ..) le_rfl
  refine ⟨HR.rad F, ?_⟩
  intro b narrow m pos w hw B ne small g hg
  have wide : HR.rad F ≤ exp w := hw.trans (by linarith [add_one_le_exp w])
  obtain ⟨x, tag, uses, e, bound⟩ := payload b narrow m pos w wide B ne small g hg
  refine ⟨x, tag, uses, e, bound.trans ?_⟩
  have := b.mu_pos
  unfold load
  gcongr 5
  nlinarith only [(disc m).2, rdLog_nonneg F]

end OAI.NumberTheory.BSD.RADCOM.Rostrum
