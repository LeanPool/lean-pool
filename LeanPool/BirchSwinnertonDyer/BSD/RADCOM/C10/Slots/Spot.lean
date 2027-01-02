/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Geo.Word

/-!
# Fresh spot

Append a fresh probe anchor, unpinned and with the prescribed link
to old anchors. No requirement on its own variation row. Used
twice (V then H above that).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {Ω : Samples}

/-- A geometry extension adding one fresh unpinned anchor with prescribed links to the old anchors.
-/
structure Spot (g : SiteGeo Ω) where
  /-- The extended geometry containing the fresh anchor. -/
  new : SiteGeo Ω
  /-- The extension from `g` to the new geometry. -/
  step : g.Ext new
  /-- The fresh anchor, outside the image of the old anchors. -/
  anchor : new.I
  pins : Function.Surjective step.pe.pin
  fresh (i) : step.pe.anc i ≠ anchor
  cross (ω i) : (new.cov 0 ω).mat (step.pe.anc i) anchor = g.B i ()
  fixed (ω) : (new.cov 0 ω).mat anchor anchor = new.X.mat anchor anchor

/-- The two-spot telescope. -/
structure Telescope (g : SiteGeo Ω) where
  /-- The first fresh spot, added to `g`. -/
  first : Spot g
  /-- The second fresh spot, added above the first. -/
  second : Spot first.new

namespace Telescope

variable {g : SiteGeo Ω} (t : Telescope g)

/-- The geometry after appending both fresh spots of the telescope. -/
abbrev gazer : SiteGeo Ω := t.second.new
/-- The vertical anchor: the first spot carried into the final geometry. -/
def v : t.gazer.I := t.second.step.pe.anc t.first.anchor
/-- The horizontal anchor: the anchor of the second spot. -/
def h : t.gazer.I := t.second.anchor
/-- The composite extension from `g` to the telescope geometry. -/
def step : g.Ext t.gazer := t.first.step.trans t.second.step

end Telescope
end OAI.NumberTheory.BSD.RADCOM.C10
