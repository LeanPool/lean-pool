/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Run
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Mask.Initial
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Initial runs of a script -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum ANG

/-- Secure mask supplies and winners on common shards. -/
theorem Script.play {t : Script} (h : t.toTheater.House) :
    ∃ r, Nonempty (Play t r) := by
  obtain ⟨_,⟨m⟩⟩ := Mist.fill h.rolling (fun u => Mask.initial h (t.item u))
    (fun _ => ⟨_, t.fountain_e _, t.fountain_ht _⟩)
  exact m.play h.rolling

end OAI.NumberTheory.EllipticRank.Gate
