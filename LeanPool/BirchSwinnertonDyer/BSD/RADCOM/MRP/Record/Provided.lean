/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Statement
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Projection
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Estimate

/-!
# The record estimate
-/

namespace OAI.NumberTheory.BSD.RADCOM.MRP

public instance recordEstimate_provided : RecordEstimate :=
  MRP.recordEstimate MRP.projection.{0}

end OAI.NumberTheory.BSD.RADCOM.MRP
