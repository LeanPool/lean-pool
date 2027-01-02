/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Engine.MarksRoll
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Deck.Gust
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Which rhythms are played within given bounds -/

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
lemma plays_film (p) : z.Plays (p := p) (z.rhythm 2) (z.B/2) := by
  rw [show z.B/2 = z.G.res (z.bar/2) by rtrop]
  exact z.plays_of_beats (z.beats_film p) (by trop)

omit [Fair z] in
lemma plays_bar (p) : z.Plays (p := p) (z.rhythm 4) z.B :=
  z.plays_of_beats (z.beats_bar p) (by trop)

omit [Fair z] in
lemma plays_full (p) : z.Plays (p := p) (z.rhythm 8) (2*z.B) := by
  rw [show 2*z.B = z.G.res (2*z.bar) by rtrop]
  exact z.plays_of_beats (z.beats_full p) (by trop)

variable {z} {K L : z.soil p} {X : z.Stage} {t : z.G.R} {d : z.Pulse p}

lemma Model.wind (h : Model X K L) (hd : z.Plays d t) :
    Marks X (X.obj.rollIm t) (K ⊔ z.gust d ◃ L) := by
  rw [Wind.blow,gust_pen]; exact h.rollIm hd

end Boat
end OAI.NumberTheory.RankCircuits.Square
