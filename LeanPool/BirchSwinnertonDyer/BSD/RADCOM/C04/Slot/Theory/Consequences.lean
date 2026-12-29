/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.RFDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.Provider

/-! # Consequences of `SlotTheory` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh

namespace Sheet.Table.WeakRF

theorem maxEval {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) : F.MaxEval :=
  SlotTheory.maxEval h

end Sheet.Table.WeakRF
end OAI.NumberTheory.BSD.RADCOM
