/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.Admissibility
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Domains.CommonEnvelope
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Threshold.ContinuousSeries

/-! Joint continuity of the MQR CDF in the finite threshold vector. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem continuous_mqrCdf_thresholds {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Continuous (mqrCdf h r ξ hξ) :=
  continuous_mqrCdf_thresholds_of_inputs exists_mqrExtendedKernel_common_envelope
    isAdmissible_mqrExtendedKernel h r ξ hξ

end KPZDirectedLandscape.KPZFixedPoint
