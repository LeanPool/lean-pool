/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Finale
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Roll

/-! # Exit rebase -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square

attribute [local implicit_reducible] Knobs.prod Knobs.pi

lemma rebase_done : RebaseDone :=
  fun z _ => ⟨roll z,roll_sound z,roll_soundScan z⟩

end OAI.NumberTheory.EllipticRank.Desk
