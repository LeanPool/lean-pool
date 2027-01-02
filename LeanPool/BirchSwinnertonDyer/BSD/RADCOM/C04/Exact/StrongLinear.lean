/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Strong
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Linear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Proof.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Strong.Consequences

/-! # Strong maps and linear structure -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong

variable {W V : Coh} [W.Here] [V.Here]
    (F : W.Strong V) [F.Here] (P : GoodSet) [W.RRegular P] [V.RRegular P]
    {K : Type*} [Field K] [W.C.Linear K] [V.C.Linear K]

instance [F.c.Linear K] : (F.rf P).Linear K := by unfold rf; infer_instance

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
