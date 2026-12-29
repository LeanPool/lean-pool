/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Lift
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Trim.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Proof.Service

/-! # Restriction-category transport through trimming -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong

variable {W V : Coh} [W.Here] [V.Here] [W.Dense] [W.Trimmed]
    (F : W.Strong V) [F.Here] [F.Trim] (P : GoodSet) [W.RRegular P] [V.RRegular P]

theorem trim_rf_surjective : Function.Surjective (F.rf P).ob :=
  F.rf_surjective P (fun _ _ => Trim.surj _)

instance : (F.rf P).IsEquiv :=
  F.rf_equiv P (fun _ _ => Trim.surj _)

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
