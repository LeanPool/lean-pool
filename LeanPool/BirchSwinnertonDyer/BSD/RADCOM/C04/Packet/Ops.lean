/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Ops
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.MapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Action
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Strong
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Proof.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Strong.Consequences

/-!
# Operations on packet systems

This file defines the raw operations. Their universal properties are in
`Transport`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {W V : Coh} [W.Here] [V.Here]
  {P : GoodSet} [W.RRegular P] [V.RRegular P]
  {E : Curve}

namespace PacketRF

/-- Direct sum. -/
def plus (q q' : PacketRF W P E) : PacketRF W P E where
  toWallRep := q.toWallRep.plus q'.toWallRep
  cut A B w v g b :=
    (q.gS A B w).box (q'.gS A B w)
      (q.cut A B w v g b) (q'.cut A B w v g b)

/-- Tensoring on the right with a neutral bundle. -/
def right (q : PacketRF W P E) (Y : W.N.Ob) : PacketRF W P E where
  toWallRep := q.toWallRep.map ((W.ract P).right Y)
  cut A B w v g b := q.cut A B w v g b * (W.νη.ob Y).full

/-- Transport to a strong extension. -/
def map (q : PacketRF W P E) (F : W.Strong V) [F.Here] :
    PacketRF V P E where
  toWallRep := q.toWallRep.map (F.rf P)
  cut A B w v g b := F.g.cut (q.cut A B w v g b)

end PacketRF

/-- Action on the system tensored on the right with a neutral bundle. -/
abbrev MarkMap.right {T : Tower} (m : MarkMap T (W.R P)) (Y : W.N.Ob) :
    MarkMap T (W.R P) :=
  m.map ((W.ract P).right Y)

end OAI.NumberTheory.BSD.RADCOM
