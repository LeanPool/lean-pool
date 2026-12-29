/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Rankin.Service
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Rankin.Provide
import LeanPool.EllipticCurveModularity.RankCircuits.LT.Coda

/-!
# The Rankin bound
-/

namespace OAI.NumberTheory.BSD.RADCOM.ST

public instance rankinService_provided : RankinService :=
  ST.provideRankinService RankCircuits.LT.modularity

end OAI.NumberTheory.BSD.RADCOM.ST
