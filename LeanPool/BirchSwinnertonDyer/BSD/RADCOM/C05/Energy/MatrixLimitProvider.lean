/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.MatrixLimitService
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.MatrixLimit

/-! # Construction of the matrix limit service -/

namespace OAI.NumberTheory.BSD.RADCOM.Deg

public instance matrixLimitService : MatrixLimitService where
  vRelax C _ _ _ h := ⟨_, (h.limit C).relax⟩

end OAI.NumberTheory.BSD.RADCOM.Deg
