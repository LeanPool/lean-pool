/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Lens
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.RoomGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Outer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Deterministic lens from query realizations. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

/-- The hypothesis that a good room with lawful limit kit yields a deterministic lens. -/
class MakeLens : Prop where
  make
    {W V D : Coh} [W.Here] [W.Scaled] [V.Here] [D.Here]
    {Uj : Ultrafilter ℕ} [FreeUl Uj]
    {J : Joint Uj W V} [Shifted J]
    (δ : J.Const) [δ.toStrong.Here]
    {G : QGroup} (hG : G.Full) {a : ℕ} (r : Room W G a)
    [r.Good] [r.Φ.Optimal] [r.limit.Law]
    {L : Joint NW.ul V D} [Shifted L]
    (o : Outer δ.toStrong L) (N : Rig δ.toStrong L r.Φ) :
    Nonempty (Lens (s := r.limit) (Φ := o.g) o.realize N)

end OAI.NumberTheory.BSD.RADCOM.C10
