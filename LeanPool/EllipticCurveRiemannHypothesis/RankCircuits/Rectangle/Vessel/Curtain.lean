/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Engine.Prune
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Vessel.Carry
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.HotPage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Masking notes and carries -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX DeskTheory

namespace Boat
open Params
variable (z : Boat) [Fair z] {p : HPrime}

omit [Fair z] in
lemma note_mask (f : IPred (z.k.fin p)) (s) :
    z.Note s (z.prune (z.placeFlag f)) (z.mask f) := by
  have n := z.note_one (p := p) s
  have m := z.note_zero (p := p) s
  astd with n m
  intro c
  dsimp [Atlas.prune]
  split
  · exact n c
  · exact m c

variable {s t : Slot} {a b : Mode}

lemma carry_mask (hp : z.Has p) (hs : z.Live s) (ha : z.Valid a)
    (f : IPred (z.k.fin p)) (U) : (z.carry s p a a (z.mask f)).image U ≤ U := by
  have h := z.cruise_note hp hs ha ha (z.note_mask f s) (z.prune_sends ..)
  exact h.paints.prunes h.source U

end Boat
end OAI.NumberTheory.RankCircuits.Square
