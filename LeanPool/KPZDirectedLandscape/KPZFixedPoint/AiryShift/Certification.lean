/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.Series
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.Rightmost

/-! Right-hit cancellation gives the kernel identification and the Fredholm certificate. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem oneSidedPackedKernel_eq_mqr {k m : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (hc : c ≤ h.time 0) (r : TASEP.Positive) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    oneSidedPackedKernel h c r ξ = mqrExtendedKernel (packedReflectionWedge h c) r ξ hξ :=
  oneSidedPackedKernel_eq_mqr_of_inputs (@mqrHeightIntegrand_eq_left_of_nonpos) h c hc r ξ hξ

theorem isAdmissible_oneSidedPackedKernel {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (hξ : Function.Injective ξ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    Fredholm.IsAdmissible (fredholmMeasure b) (oneSidedPackedKernel h 0 r ξ) :=
  isAdmissible_oneSidedPackedKernel_of_inputs (@mqrHeightIntegrand_eq_left_of_nonpos) h r ξ b hξ

end KPZDirectedLandscape.KPZFixedPoint
