/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.FestivalPlan
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Radio.Stage
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Calibrate
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Transfer

/-!
# The opening interface
-/

namespace OAI.NumberTheory.BSD.RADCOM.C02

public instance opening_provided : Opening :=
  CT.opening Stamp.transfer Stamp.readout

end OAI.NumberTheory.BSD.RADCOM.C02
