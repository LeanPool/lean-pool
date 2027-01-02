/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.RoomGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Seq
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FullScale
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Query service class -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

theorem Kit.fullScale (s : Kit) [s.PlugLaw] : s.N.FullScale where
  has_scale r hr := by
    exact ⟨_, (s.rk_plug_ind (.ind 0) (w := fun _ => r - 0) hr
      (fun _ => le_rfl)).trans (sub_zero _)⟩

/-- The hypothesis that a good room with optimal action has a lawful limit kit and satisfies the
sequential properties. -/
class QueryService : Prop where
  law {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
      {a : ℕ} (r : Room W G a) [r.Good] [r.Φ.Optimal] :
    r.limit.Law
  seq {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
      {a : ℕ} (r : Room W G a) [r.Good] [r.Φ.Optimal] :
    r.Seq

end OAI.NumberTheory.BSD.RADCOM.C10
