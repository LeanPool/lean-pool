/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Kit

/-!
# Two joint pencil laws used by executions

Only the slot-level pens matter here. We build them in RF for
price reasons.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
namespace Kit
variable [T.CoreBridge] (k : Kit T W P)

/-- Pencil laws for the slot, field and bench pens of a batch. -/
structure Frame (L : Arena T W P) (D : Finset Draw) : Prop where
  vertical : (L.v.vertical L.B L.w).PD L.v.y
  slot : (L.v.slot (legs D) L.B L.w).PD (fieldAxes L.v.y D)
  joint : (L.v.slot (legs D) L.B L.w).Joint
    (L.v.vertical L.B L.w) (W.marker T (legs D))
  field : (L.fieldPen D).Fine
  bench : (k.bench L D).Fine
  product : (k.bench L D).Product (L.fieldPen D) (k.testPen D)

/-- The property that active arenas satisfy the batch `Frame` laws. -/
class FrameLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] {k : Kit T W P} {L D} :
    k.Active L D → k.Frame L D

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
