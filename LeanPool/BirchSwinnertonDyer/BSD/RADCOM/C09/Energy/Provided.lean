/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Tasks
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Analytic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Heavy
import LeanPool.EllipticCurveModularity.RankCircuits.LT.Coda
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Main

/-!
# The analytic input of the energy estimates
-/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

public instance analyticInput_provided : AnalyticInput :=
  C09.Energy.provideAnalyticInput RankCircuits.LT.modularity EllipticRank.arithmetic
    pnt_effective

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
