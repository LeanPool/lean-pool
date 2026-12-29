/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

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

structure Spot (g : SiteGeo Ω) where
  new : SiteGeo Ω
  step : g.Ext new
  anchor : new.I
  pins : Function.Surjective step.pe.pin
  fresh (i) : step.pe.anc i ≠ anchor
  cross (ω i) : (new.cov 0 ω).mat (step.pe.anc i) anchor = g.B i ()
  fixed (ω) : (new.cov 0 ω).mat anchor anchor = new.X.mat anchor anchor

/-- The two-spot telescope. -/
structure Telescope (g : SiteGeo Ω) where
  first : Spot g
  second : Spot first.new

namespace Telescope

variable {g : SiteGeo Ω} (t : Telescope g)

abbrev gazer : SiteGeo Ω := t.second.new
def v : t.gazer.I := t.second.step.pe.anc t.first.anchor
def h : t.gazer.I := t.second.anchor
def step : g.Ext t.gazer := t.first.step.trans t.second.step

end Telescope
end OAI.NumberTheory.BSD.RADCOM.C10
