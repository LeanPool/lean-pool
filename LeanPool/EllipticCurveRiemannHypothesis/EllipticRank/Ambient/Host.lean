/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.House
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Tripods
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Concert hosts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Spectrum

/-- A host for the number field `K` of degree parameter `d`: a scene, costs, desk kit, chart,
tripods and estate, together with spirit data. -/
structure ConcertHost (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (d : ℕ) where
  /-- The scene of the concert host. -/
  scene : Scene
  /-- The configuration costs for the host's `scene` over `K`. -/
  costs : Config.Costs scene K
  /-- The desk kit built on the host's `costs`. -/
  desk : DeskTheory.Proof.Kit costs
  /-- The chart of the host's `scene` with axes `Housing.Axis d`. -/
  chart : Wind.Chart scene (Housing.Axis d)
  /-- The tripods data on the host's `scene`. -/
  tripods : Sharp.Tripods scene
  /-- The estate attached to the desk kit `desk`. -/
  estate : DeskTheory.Proof.Estate desk
  spirit {D Z : ℝ} (h : 0 < D) (k : 0 < Z) :
    Apex.Spirit (ι := Housing.Axis d) {
      K := K
      S := scene
      C := costs
      kit := desk
      a := chart
      D := D
      D_pos := h
      Z := Z
      Z_pos := k }

/-- Pressure hosts available; input to the Ambient construction. -/
def Hospitality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], (∃ i : K, i^2 = -1) →
    ∀ d, Nonempty (ConcertHost K d)

end OAI.NumberTheory.EllipticRank.Casting
