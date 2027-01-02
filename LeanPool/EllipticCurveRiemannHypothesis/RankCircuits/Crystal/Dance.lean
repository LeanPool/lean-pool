/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Shuffle
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.ChaseWind
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Dance property of the archive -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX

variable (z : Archive)

open Arena Tunnel Crystal.Deck Hearth Dynamo Harp Stencil Crystal.Port

open Kick

lemma pin_split {b : FlareUp} (p o) (v : OreV b) (i) :
    v i = Kick.X p o i • Kick.pin o v + Kick.Y o i • puff p o v := by
  have e := Kick.split p o v i
  unfold α β at e
  generalize Kick.X .. = x, Kick.Y .. = y, Kick.pin .. = z, puff .. = w at *
  standardize with e
  rw [← star_star (v i),e]; simp

lemma kick_wind {P p o} (pair : Pairing P p o) {b ξ} (t : Tinsel ξ)
    {v : OreV b} (n : Pairing.Grazes p o ξ v) :
    Wind (run p o) (walk p o) (bulk (α o v)) (bulk (β p o v)) := by
  unfold Wind
  trop only [pair.bulk_α t n,pair.bulk_β t n]

lemma haul_breezy {s} (l : Low s) {a b} (h : Adjacent a b)
    {f c u d v} (tour : Tour f c u d v) (j : Legs) (w : Cols) :
    let p := pace z.E c d j
    let o := hcol (gait f c u d v) j
    z.Breezy (switchColor z.E b) (ribbon z.E a w (Kick.X p o)) (ribbon z.E a w (Kick.Y o))
      (oneRow z.E (duetRow b j) w) (run p o) (walk p o)
      (z.haul s h f u v * (z.poolPerm s (switcher z.E b))⁻¹) := by
  intro p o
  refine ⟨_, ((z.sticker_tractor l h ..).mul (z.sticker_poolPerm l _).inv).badge,?_⟩
  intro q hq
  have flashes := z.stop_flashes l hq
  refine ⟨_, _, kick_wind (tour.pairing _ _) (flashes.phase_tinsel f j)
      (tour.grazes flashes _ j),?_⟩
  rintro i rfl
  obtain ⟨r,pull,color⟩ := vane_haul h w i (z.pool_test l hq) s.a f u v _ _ _ _ j
    (fun k => (oreCol_apply ..).symm.trans (pin_split p o _ k))
  exact ⟨_,_,r,rfl,rfl,fun g => conjugate_pm (pull g),color⟩

variable [z.Ukulele] [z.Printer] [z.Weld] [z.Airtime]

theorem dance : z.Dance := by
  intro s l a b h f c u d v tour m p x hot fresh j w
  exact Node.backBeat l hot.output h fresh (z.haul_breezy l h tour j w)

/-- Deck step, assuming opacity (mask). -/
theorem ascent_of_opaque [z.RichHarp] (mask : z.Opaque) : z.Ascent :=
  z.ascent mask (Dance.haulage z.dance)

end OAI.NumberTheory.RankCircuits.Archive
