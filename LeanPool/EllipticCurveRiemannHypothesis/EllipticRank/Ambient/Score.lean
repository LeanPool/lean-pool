/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Host
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Harvest
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Target
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Scores of setups -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory

/-- The proposition that the setup `P` satisfies the laws, harvest and sharp packets at scale `K0 /
100000000`. -/
structure Score {K : Type} [Field K] [NumberField K] {S}
    (P : Setup K S) (K0 : ℝ) : Prop where
  laws : Laws P
  harvest : Harvest P
  packets : Sharp.Packets P (K0 / 100000000)

/-- A uniform constant: `K0 / 10^8` works in the packet theorem at
all such hosts. See Fees. -/
def Uniform (K0 : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], (∃ i : K, i^2 = -1) →
    ∀ {d} (h : ConcertHost K d), Score h.desk.setup K0

end OAI.NumberTheory.EllipticRank.Casting
