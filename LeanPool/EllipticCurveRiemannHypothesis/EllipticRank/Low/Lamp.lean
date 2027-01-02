/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Band
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Pad

/-! # Lamps: banded rooms with low-scale echoes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open Obj Cable

/-- Data over a booth of a hall, a ready spool, bands `room a` compatible with products and arrows,
and comparison maps to the low complex. -/
structure Lamp (b : Booth) where
  /-- The hall over the reel of the booth. -/
  h : Hall b.reel
  /-- The spool on the hall `h`. -/
  s : Spool h
  [size : Sized h b.t]
  [ready : s.Ready b.t]
  /-- The band of the hall complex assigned to each wire `a`, compatible with products and arrows.
  -/
  room (a : b.W) : Band h.B (core a)
  prod_n (a c : b.W) : (room (Knobs.prod a c)).n = (room a).n.prod (room c).n
  prod_d (a c : b.W) : (room (Knobs.prod a c)).d = (room a).d.prod (room c).d
  desc {a c} (f : b.reel.sig.Arr a c) : Descends (room a).obj (room c).obj (up f)
  /-- The injective map from the tuned film of the room object into the box of the hall. -/
  pad (a) : b.tune.film (room a).obj ⟶ₕ h.box a
  mono (a) : (pad a).Injective
  natural {a c} (f : b.reel.sig.Arr a c) :
    (h.shift f).comp (pad a) = (pad c).comp (b.tune.shot (desc f).hom)
  /-- The film of `h` at wire `a` echoing a zone `U` of the hall complex. -/
  echo {a} (U : h.B.Zone (core a)) : Film h a
  montage {a} {U} (k : (room a).Has U) :
    (echo U).montage = (pad a).image (b.tune.cell (Band.box k))
  product {a c} {U V} (k : (room a).Has U) (w : (room c).Has V) :
    echo (a := Knobs.prod a c) (U.prod V) = (echo U).prod (echo V)

namespace Lamp
attribute [instance] size ready

variable {b : Booth} {a c : b.W}

/-- The complex of the hall of the lamp `ℓ`. -/
abbrev H (ℓ : Lamp b) := ℓ.h.B
/-- The low complex of the lamp's spool at the booth's tuning. -/
abbrev L (ℓ : Lamp b) := ℓ.s.low b.t

/-- The zone `U` lies in the room band and its echo film screens to the low zone `u`. -/
structure Hit (ℓ : Lamp b) (U : ℓ.H.Zone (core a)) (u : ℓ.L.Zone a) : Prop where
  has : (ℓ.room a).Has U
  screens : Screens (ℓ.echo U) u

/-- Both endpoints of the band `X` hit the corresponding endpoints of the band `x`. -/
structure Lit (ℓ : Lamp b) (X : Band ℓ.H (core a)) (x : Band ℓ.L a) : Prop where
  n : ℓ.Hit X.n x.n
  d : ℓ.Hit X.d x.d

variable {ℓ : Lamp b} {U : ℓ.H.Zone (core a)} {u : ℓ.L.Zone a}
variable {X : Band ℓ.H (core a)} {x : Band ℓ.L a}

theorem Hit.span (e : ℓ.Hit U u) :
    b.tune.Span (U.dim - (ℓ.room a).d.dim) u.dim := by
  have hd := e.screens.dim
  rw [ℓ.montage e.has,(ℓ.mono _).dim_image,Tune.cell,
    Sub.dim_pi (fun _ => Band.box e.has), b.s.sum_const] at hd
  exact (b.s.meter_span ..).mp hd

theorem has_prod {V : ℓ.H.Zone (core c)}
    (k : (ℓ.room a).Has U) (w : (ℓ.room c).Has V) :
    (ℓ.room (Knobs.prod a c)).Has (U.prod V) :=
  ⟨by rw [ℓ.prod_d]; exact Band.prod_mono k.1 w.1,
   by rw [ℓ.prod_n]; exact Band.prod_mono k.2 w.2⟩

theorem Hit.prod {V : ℓ.H.Zone (core c)} {v : ℓ.L.Zone c}
    (e : ℓ.Hit U u) (d : ℓ.Hit V v) :
    ℓ.Hit (U.prod V) (u.prod v) :=
  ⟨has_prod e.has d.has, by rw [ℓ.product e.has d.has]; exact e.screens.prod d.screens⟩

theorem Lit.prod {Y : Band ℓ.H (core c)} {y : Band ℓ.L c}
    (i : ℓ.Lit X x) (j : ℓ.Lit Y y) :
    ℓ.Lit (X.product Y) (x.product y) :=
  ⟨i.n.prod j.n, i.d.prod j.d⟩

theorem Lit.has (i : ℓ.Lit X x) (W : X.obj.Sub) : (ℓ.room a).Has W.zone :=
  ⟨i.d.has.1.trans W.lo,W.hi.trans i.n.has.2⟩

end Lamp

end OAI.NumberTheory.EllipticRank.Low
