/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.PrSlot.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Phase
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.FlowCutDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.PrSlot.Task
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.PrSlot.Proof

/-! # Consequences of `PrSlotTheory` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Sheet Filter Topology

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

theorem Valid.ps {F : PhaseRF W S G} (h : F.Valid) : F.PrSlotLaw :=
  PrSlotTheory.law h

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
