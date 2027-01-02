/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Deck.Spool
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Dock.Moored
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Rescaled berth lattices bounding the hulls -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX DeskTheory

namespace Boat
open Params
variable (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

/-- The berth lattice of `s` in mode `a` scaled by `stroke 2`. -/
@[internal] abbrev bowtop (s : Slot) (a : Mode) : z.soil p := z.stroke 2 ◃ z.berth s a
/-- The berth lattice of `s` in mode `a` scaled by `stroke 6`. -/
@[internal] abbrev stern (s : Slot) (a : Mode) : z.soil p := z.stroke 6 ◃ z.berth s a
/-- The canonical berth lattice of `s` scaled by `stroke 8`. -/
@[internal] abbrev baseboard (s : Slot) : z.soil p := z.stroke 8 ◃ z.plain s

omit [Fair z] in
lemma ghost_for (s a) (w : z.Wind p) : z.ghost s ≤ w ◃ z.berth s a := by
  rw [← z.ghost_wind s w]; exact w.mono (z.ghost_le ..)

omit [Fair z] in
lemma ghost_stern (s a) : z.ghost s ≤ z.stern (p := p) s a := z.ghost_for ..

omit [Fair z] in
lemma stroke_four_two (K : z.soil p) : z.stroke 4 ◃ z.stroke 2 ◃ K = z.stroke 6 ◃ K := by
  rw [← Wind.mul, ← stroke_add]; norm_num

open scoped Classical in
/-- Double slot: canonical lattice window (strokes 0–8). -/
def hull₂ (s : Slot) (p : HPrime) : z.Stage :=
  z.theater (z.baseboard (p := p) s) (z.plain s)

omit [Fair z] in
open scoped Classical in
@[legal] lemma legal_hull₂ : Legal z.hull₂ := by unfold hull₂; legal

open scoped Classical in
lemma model_hull₂ (hp : z.Has p) (hs : z.Live s) :
    Model (z.hull₂ s p) (z.baseboard (p := p) s) (z.plain s) :=
  z.theater_model hp (z.sea_plain hp hs) (z.gust_le ..) (z.plain_roof (z.ghost_for ..))

open scoped Classical in
/-- Single slot: mode lattice window (strokes 2–6), with fallback
for modes via `stow`, and section replacement outside live range. -/
def hull (s : Slot) (p : HPrime) (a : Mode) : z.Stage :=
  if z.Live s then
    z.theater (z.stern (p := p) s (z.stow a)) (z.bowtop s (z.stow a))
  else z.stageY p s.mu

omit [Fair z] in
open scoped Classical in
@[legal] lemma legal_hull : Legal z.hull := by unfold hull; legal

omit [Fair z] in
open scoped Classical in
lemma hull_off (h : ¬ z.Live s) (p a) : z.hull s p a = z.stageY p s.mu := ite_eq_right h

open scoped Classical in
lemma model_hull_any (hp : z.Has p) (hs : z.Live s) (a) :
    Model (z.hull s p a) (z.stern (p := p) s (z.stow a)) (z.bowtop s (z.stow a)) := by
  rw [hull,ite_eq_left hs]
  exact z.theater_model hp
    (z.sea_berth hp hs (z.light_stow a) (by norm_num))
    (z.stroke_anti (by norm_num) _)
    ((z.stroke_le hp hs (z.light_stow a) (by trop) (by norm_num)).trans
      (z.plain_roof (z.ghost_stern ..)))

open scoped Classical in
lemma model_hull (hp : z.Has p) (hs : z.Live s) (ha : z.Valid a) :
    Model (z.hull s p a) (z.stern (p := p) s a) (z.bowtop s a) := by
  have := z.model_hull_any hp hs a; rwa [z.stow_valid ha] at this

end Boat
end OAI.NumberTheory.RankCircuits.Square
