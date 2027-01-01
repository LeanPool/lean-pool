/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Premiere
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Gauges

/-! # The delivered statement -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth

/-- The proposition that there is `K0` at least `10^12` such that every soundstage with this `K0`
and a square root of `-1` admits a playhouse and showpiece with premiere and gauges. -/
def Delivered : Prop :=
  ∃ K0 : ℝ, 10^12 ≤ K0 ∧ ∀ s : Soundstage,
    s.K0 = ★(K0) → ★[k := s.k](∃ i : k.K, i^2 = -1) →
    ∃ (z : Playhouse) (b : Showpiece z),
      z.sound = s ∧ b.Premiere ∧ Gauges (b.plates .mid .big)

end OAI.NumberTheory.EllipticRank.Casting
