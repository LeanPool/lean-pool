/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Vessel.Port
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Dock.Slack
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Wake lattices of winds and their marks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX DeskTheory

lemma rollIm_nonpos' {G : Scale} {σ : Sig G} {C : HX G σ} [C.Rolls] (X : C.Obj) {h : G.R}
    (l : h ≤ 0) :
    X.rollIm h = ⊤ := HX.Obj.Sub.roll_nonpos _ l

namespace Boat
open Params
variable (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

/-- The join of the berth scaled by `stroke 4` and by the wind `w`, then scaled by `stroke 2`. -/
@[internal] abbrev wake (s : Slot) (a : Mode) (w : z.Wind p) :=
  z.stroke 2 ◃ (z.stroke 4 ◃ z.berth s a ⊔ w ◃ z.berth s a)

omit [Fair z] in
lemma wake_eq (s a) (w : z.Wind p) :
    z.wake s a w = z.stern s a ⊔ w ◃ z.bowtop s a := by
  rw [wake, Wind.sup, stroke_two_four,Wind.swap _ w]

omit [Fair z] in
lemma wake_le {w u : z.Wind p} (h : w ◃ z.berth s a ≤ u ◃ z.berth s a) :
    z.wake s a w ≤ z.wake s a u :=
  Wind.mono _ (sup_le_sup le_rfl h)

variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha

lemma marks_power (e) :
    Marks (z.hull s p a) (z.rowPower s p a e).range (z.wake s a (z.ballast (p := p) e)) := by
  rw [wake_eq]
  have m := z.model_hull hp hs ha
  exact (z.cruise_power hp hs ha e).range m m

lemma marks_hull_roll {d : z.Pulse p} {h} (u : z.Plays d h) :
    Marks (z.hull s p a) ((z.hull s p a).obj.rollIm h) (z.wake s a (z.gust d)) := by
  rw [wake_eq]; exact (z.model_hull hp hs ha).wind u

lemma power_range_le {e : ℕˢ} {h} (mh : z.G.Mod h)
    (l : h * s.b ≤ₐ[z.G.v] z.fare p e - s.t * p.log * a.flag) :
    (z.rowPower s p a e).range ≤ (z.hull s p a).obj.rollIm (z.G.res h) := by
  rcases le_or_gt (z.G.res h) 0 with neg | pos
  · rw [rollIm_nonpos' (z.hull s p a).obj neg]; exact le_top
  obtain ⟨d,u,k⟩ := z.ballast_le_roll hp hs mh pos l
  exact (z.marks_power hp hs ha e).le (z.marks_hull_roll hp hs ha u) (z.wake_le k)

lemma le_power_range {e : ℕˢ} {h} (mh : z.G.Mod h)
    (l : z.fare p e + s.t * p.log * a.flag ≤ₐ[z.G.v] h * s.a) :
    (z.hull s p a).obj.rollIm (z.G.res h) ≤ (z.rowPower s p a e).range := by
  obtain ⟨d,u,k⟩ := z.roll_le_ballast hp hs mh l
  exact (z.marks_hull_roll hp hs ha u).le (z.marks_power hp hs ha e) (z.wake_le k)

end Boat
end OAI.NumberTheory.RankCircuits.Square
