/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Premises
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Production
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Run bits -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq

/-- The number `Ejbits 30 - 1`. -/
def runbits := Ejbits 30 - 1

theorem runbits_succ : runbits + 1 = Ejbits 30 := by
  have : 1 ≤ Ejbits 30 := by exact_mod_cast (show (1:ℝˢ) ≤ Ejbits 30 by trop)
  unfold runbits; standardize with this
  exact Nat.sub_add_cancel this

/-- Finite menu design. -/
def Choreography (P : Hy Program → Prop) : Prop :=
  ∀ s : Hy Scenery, Premises s →
    ∃ q : Hy Program, ★(q.toScenery) = s ∧ ★(q.bits) = runbits ∧ P q

end OAI.NumberTheory.EllipticRank.Casting
