/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Path
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Arithmetic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Flight.LandingProof
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Backend
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Launch
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Sources
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Vat.Cellar
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Panorama
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Board
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Capacity
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Foundation
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Grow
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Parity
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Roll
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Seed
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Service
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Symmetry
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Table
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Warmup

/-!
# The arithmetic comparison
-/

namespace OAI.NumberTheory.BSD.RADCOM.CT

public instance arithmeticAPI_provided : ArithmeticAPI :=
  CT.arithmeticAPI (TPM.assemble (TPM.board_done TPM.Seed.done (TPM.grow (TPM.foundation
    (TPM.Shear.bonus TPM.Tile.capacity))) TPM.warmup TPM.symmetrize TPM.parity) TPM.table_done)
    TPM.LandingProof.provide (Rostrum.marketTheorem (Rostrum.backend Rostrum.Winery.provide)
    (Rostrum.Bureau.panorama Rostrum.supplied))

end OAI.NumberTheory.BSD.RADCOM.CT
