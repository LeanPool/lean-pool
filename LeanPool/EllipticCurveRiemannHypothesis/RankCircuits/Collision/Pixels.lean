/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Pickup
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.SlopeLens
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.SlopePane
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Pickup cells for panes and lenses -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs

variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

namespace Session
variable {R} {r : Grove} (S : Session R r)

variable {s t : Slot} {i j : ℤ} {w h : ℝˢ}

include S in
lemma paneMass (W : Size w ε) (H : Size h ε) :
    Size ((r.pane w h).chamber z.main).dim (ε*ε*ξ) := by
  rw [(S.zone.ok W H R.eps.2.1 z).dim]
  change Size (z.main.G.res (h * (w * (r.ell / r.p.log)))) _
  rtrop [S.well,R.tangent,R.arc,r.log]

/-- The pickup on slot `s` built from a pane cell and its shutter. -/
def cell (W : Size w ε) (H : Size h ε) (hs : r.Tag ε i s)
    (f : (r.pane w h).Fits z.main s) : Pickup S i s (S.paneCar W H) where
  tag := hs
  law := S.hot.chamber_law W H
  mass := S.paneMass W H
  h := h
  thick := H
  gate := (r.pane w h).shutter z.main s
  epi := f.shutter_surj
  kills := by
    have g := f.shutter_roll; rw [f.ok.depth] at g; exact g
  slope := Skylight.slope f.ok
  silent := S.paneSilent W H f.ok
  lag := Skylight.spill (r.pane w h) s + step z.main.G
  nn := by trop [Skylight.spill_bound f]
  limited := by trop [Skylight.spill_bound f]
  receives := S.hot.shutter hs H W H f _
  delay e := S.paneDelay H hs f _ e le_rfl _

variable (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j)

include S hs ht ij in
lemma lensMass : Size (z.main.Lens s t r.p).dim (ε*ε*ξ) := by
  rw [z.main.dim_Lens (S.pairing hs ht ij)]
  rtrop [S.sector hs,S.sector ht,R.arc,R.tangent,r.log]

/-- The pickup on slot `s` built from the low gate of a lens. -/
def lo : Pickup S i s (S.lensCar hs ht ij) where
  tag := hs
  law := S.hot.lens_law _ _ _
  mass := S.lensMass hs ht ij
  h := _
  thick := hs.lens_depth ht S.zone
  gate := z.main.lo s t r.p
  epi := z.main.lo_surj (S.pairing hs ht ij)
  kills := z.main.le_lo_ker (S.pairing hs ht ij)
  slope := S.loSlope hs ht ij
  silent := S.loSilent hs ht ij
  lag := 0
  nn := le_rfl
  limited := by trop
  receives e := S.hot.lo hs ht ij _ _ e
  delay e := by rw [Flag.shift_zero]; exact S.lo_slope_via hs ht ij _ _ e

/-- The pickup on slot `t` built from the high gate of a lens. -/
def hi : Pickup S j t (S.lensCar hs ht ij) where
  tag := ht
  law := S.hot.lens_law _ _ _
  mass := S.lensMass hs ht ij
  h := _
  thick := hs.lens_depth ht S.zone
  gate := z.main.hi s t r.p
  epi := z.main.hi_surj (S.pairing hs ht ij)
  kills := Por.hi_kill (S.pairing hs ht ij)
  slope := S.hiSlope hs ht ij
  silent := S.hiSilent hs ht ij
  lag := 0
  nn := le_rfl
  limited := by trop
  receives e := S.hot.hi hs ht ij _ _ e
  delay e := by rw [Flag.shift_zero]; exact S.hi_slope_via hs ht ij _ _ e

end Session
end OAI.NumberTheory.RankCircuits.Collision
