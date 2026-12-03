/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology6
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.CuspFibre.CuspCentralHomology3
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology6 -- shake: keep

/-!
# Open quotient property of the source coordinate projection
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace

namespace Mathoverflow1973

public theorem CuspSpecialization.sourceCoordinateProjection_isOpenQuotientMap :
    IsOpenQuotientMap (PeriodTorusHigherHomology.coordinateProjection 2) := by
  exact
    IsOpenQuotientMap.piMap
      (fun _ : Fin 2 =>
        (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap ((↑) : ℝ → AddCircle (1 : ℝ))))

end Mathoverflow1973
