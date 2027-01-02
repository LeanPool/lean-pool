/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Provides
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.RoomGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.RoomLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Slot theory service class -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

/-- The hypothesis that a good room with lawful, cost-limit and recovery limit kit provides slots.
-/
class SlotTheory : Prop where
  provides
    {W V : Coh} [W.Here] [W.Scaled] [V.Here] [W.Linear KB] [V.Linear KB]
    {Uj : Ultrafilter ℕ} [FreeUl Uj]
    {J : Joint Uj W V} [Shifted J]
    (δ : J.Const) [δ.toStrong.Here] [δ.toStrong.Linear KB]
    {G : QGroup} (hG : G.Full) {a : ℕ} (r : Room W G a)
    [r.Good] [r.Φ.Optimal]
    [r.limit.Law] [r.limit.CostLimit] [r.limit.Recovery] :
    r.limit.ProvidesSlots δ.toStrong r.Φ

end OAI.NumberTheory.BSD.RADCOM.C10
