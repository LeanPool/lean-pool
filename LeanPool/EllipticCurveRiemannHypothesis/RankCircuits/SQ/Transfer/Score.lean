/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Slice
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Still

/-! # Trim subobjects and their strong cost bounds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

variable {z : Station}

open scoped Classical in
/-- Conditions on a subobject `U`: price bound `bronze` above `body`, read dimension matching radius
height, and a cost gap. -/
structure Trim (k : Setup z) (s : Slot) (x : ℝˢ) (U : (z.X s).Sub) : Prop where
  raw : k.W.Mod ((bronze k s x).d U)
  le : (k.body s x).d U ≤ₐ[k.f.v] (bronze k s x).d U
  dim : (k.read s U).dim.val / k.len =ₐ[k.f.v] (z.rad s).hl s U
  gap : k.f.Mod (k.cost s U - k.corr.c * (k.read s U).dim)

variable (k : Setup z) (s : Slot)

open scoped Classical in
theorem priced (U) :
    k.corr.c * (k.read s U).dim ≤ k.cost s U := (wheel k s).price_floor _

open scoped Classical in
theorem rents (U) :
    (k.corr.c * (k.read s U).dim).val =ₐ[z.r.v] k.W.v * ((k.read s U).dim.val / k.len) := by
  unfold len
  xtrop -triggers only [z.gaps,rated k (k.read s U).dim]

variable {k s} (hs : k.Sail s)
include hs

open scoped Classical in
/-- Cost equality for strongly stable cuts, through the pixel depth scale. -/
theorem cost_strong {U} (h : z.Stable s k.J U) :
    k.cost s U =ₐ[k.T.v] k.W.v * (z.rad s).hl s U := by
  have p := (hs.still_read h.scalar).price_eq (by xtrop only)
  rw [← cost_eq] at p
  have q : (k.read s U).dim.val =ₐ[k.T.v] (z.rad s).hl s U * k.len := hs.strong_dim h.split
  have q' : (k.read s U).dim.val / k.len =ₐ[k.T.v] (z.rad s).hl s U := by xtrop only [q]
  have p' : k.cost s U =ₐ[k.T.v] (k.corr.c * (k.read s U).dim).val := p
  xtrop only [p',rents k s U,q']

variable {x : ℝˢ} {U : (z.X s).Sub}

open scoped Classical in
/-- Cancellation in both directions for strongly stable cuts. -/
theorem strong (h : z.Stable s k.Ω U) (m : k.f.Mod ((bronze k s x).d U)) :
    (k.body s x).d U =ₐ[k.f.v] (bronze k s x).d U := by
  have roof := (hs.body_roof x U).mpr (by xtrop only [m])
  have b := hs.body_change roof
  dsimp only at b
  xtrop only [b,hs.cost_strong (h.weaken (by xtrop only)),
    h.split.hl'_eq hs.on (by xtrop only [hs])]

open scoped Classical in
/-- One-sided cancellation forces saturation for cuts with
corrected degree bounded below. -/
theorem trim (hx : k.f.Mod x)
    (m : k.f.Mod (min ((k.body s x).d U).val 0)) :
    Trim k s x U := by
  have roof : z.r.Mod ((k.body s x).d U) := by
    xrtrop only [m, (k.body s x).d_upper U]
  have ch := (hs.body_change roof).2
  have up := hs.low_upper hx U
  have calc₁ := priced k s U
  have calc₂ := rents k s U
  have pos := (k.read s U).dim_nonneg
  have raw : k.W.Mod ((bronze k s x).d U) := by
    xrtrop only [ch,up,m,calc₁,calc₂,pos,hs.mod_hl U]
  have lo := hs.read_lower hx raw
  constructor
  · exact raw
  · xrtrop only [ch,up,m,calc₁,calc₂,lo]
  · have g : k.f.Mod (k.W.v * ((k.read s U).dim.val / k.len - (z.rad s).hl s U)) := by
      xrtrop only [ch,up,m,calc₁,calc₂,lo]
    xtrop only [g]
  · xrtrop only [ch,up,m,calc₁,calc₂,lo]

open scoped Classical in
theorem smooth (hx : k.f.Mod x) (t : Trim k s x U) :
    (z.rad s).Split k.f U ∧
    ∀ {a b}, s.Cell a b →
    (z.rad s).hl s (((z.rad s).slice a b).image U) =ₐ[k.f.v] kettle k s U a b :=
  hs.saturated hx t.raw (by xtrop -triggers only [t.dim])

open scoped Classical in
theorem paid (h : k.Paid s U) : Trim k s 0 U :=
  hs.trim k.f.mod_zero (by xtrop only [h])

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
