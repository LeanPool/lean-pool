/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGauge
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.LocalFrames

/-!
# Criterion data for the deck-sign calculation
-/

namespace ExoticFourSphere

@[expose] public section

namespace Yamabe.TorusCap.Deck

open Monopole Manifolds

variable {X : Type}

/-- Canonical form of the combined bundle and the deck gauge. -/
structure Witness (P : Bundle X SO4) (B : Bundle X SpinGaugeGroup) (h : X → SpinGaugeGroup) :
    Prop where
  push : B = P.push SpinGaugeGroup.split
  conj : ∀ x, ∃ r, h x = SpinGaugeGroup.split r *
    SpinGaugeGroup.gauge (GaugeGroup.proj (CoveringGaugeGroup.mk ![-1, Sp1.i, Sp1.i] 1))
      * (SpinGaugeGroup.split r)⁻¹

end Yamabe.TorusCap.Deck

end

end ExoticFourSphere
