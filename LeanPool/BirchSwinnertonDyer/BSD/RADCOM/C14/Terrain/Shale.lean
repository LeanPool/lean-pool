/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Terrain.Climb
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Gadget.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Packets.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Stage.Grid

/-! # Cliff from vertical packets -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain
open OAI.NumberTheory.ShaFiniteness

/-- Proposition class: good packets for width `w` give a `Cliff` for the orbit relation and stage
sites. -/
class Shale : Prop where
  cliff {W : Coh} [W.Zonal] {p : Param} {E : Curve} {w : ℝ}
    (P : Packets W p.d E) (h : P.Good w) :
    Cliff P.vert (orbitRel p (E.grid p.D)) (E.stageSites p) P.D.p w

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
