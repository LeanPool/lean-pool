/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Service
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Proof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.AdvancedProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Amplification
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Audit
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Balance
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Calibration
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Knot
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Pipeline
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Variational

/-!
# The assembly interface
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10

public instance assembly_provided : Assembly :=
  C10.assembly (Variation.matcher (Variation.auditBound (Variation.variational.{1}
    (Variation.knotTheorem.{1} Variation.finiteBalance.{1}))) Variation.calc_service
    (Variation.amplification (Variation.variational.{1} (Variation.knotTheorem.{1}
    Variation.finiteBalance.{1}))))

end OAI.NumberTheory.BSD.RADCOM.C10
