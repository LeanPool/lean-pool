/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HasOrder
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Trace
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.InputDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.RoomGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Room construction from rotations with ready phases -/

namespace OAI.NumberTheory.BSD.RADCOM.C09

/-- The hypothesis that a ready rotation whose trace is that of a curve of given order has tapes and
admits a room with matching action. -/
public class Spine : Prop where
  room {E : Curve} {a : ℕ} (ha : 0 < a) (hord : HasOrder E a)
      {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [W.Monster]
      [W.Scaled] [W.TorComplete]
      {P : GoodSet} {G : QGroup} (hG : G.Full)
      {R : Rotation (W.evalBase P) G}
      (htrace : R.Trace E.tr)
      (hready : ∃ F : PhaseRF W P G, F.Ready R) :
    R.rotor.HasTapes ∧
    ∃ r : C10.Room W G a, r.Φ = R.rotor.action ∧ r.Good

end OAI.NumberTheory.BSD.RADCOM.C09
