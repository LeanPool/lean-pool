/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Volume.MiddleService
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Volume.LiftProbe
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Volume.LiftInternal

/-! # Proof of the middle volume inequalities -/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

public instance middleServiceProof : MiddleService where
  proveMiddle S _ := {
    center_proj := Lift.center_proj S
    loss_aug := Lift.loss_aug S
    center_three := Lift.center_three S
    center_internal := Lift.center_internal S
  }

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
