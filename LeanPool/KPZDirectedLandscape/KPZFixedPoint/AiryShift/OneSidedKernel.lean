/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.ReflectionGrid
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HittingAiryKernel
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HeatKernel
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.HeightProduct

/-! The one-sided packed kernel uses the root left-hit factor and ordered heat. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The finite-wedge KPZ kernel obtained from reflected Airy hitting factors and free propagation.
The finite-wedge KPZ kernel obtained from reflected Airy hitting factors and free propagation. -/
noncomputable def oneSidedPackedKernel {k m : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) (u v : Fin m × ℝ) : ℝ :=
  (∫ z, hittingAiryKernel (packedReflectionWedge h c) true r (-ξ u.1) z u.2 *
    airyKernel r (ξ v.1) z v.2) -
  if huv : ξ u.1 < ξ v.1 then
    heatKernel ⟨ξ v.1 - ξ u.1, sub_pos.mpr huv⟩ u.2 v.2 else 0

theorem integrable_oneSidedPackedProduct {k : ℕ} (h : TASEP.PackedWedge k) (c : ℝ)
    (r : TASEP.Positive) (x y u v : ℝ) :
    Integrable (fun z => hittingAiryKernel (packedReflectionWedge h c) true r (-x) z u *
      airyKernel r y z v) :=
  integrable_oneSidedAiryProduct (packedReflectionWedge h c) r x y u v

end KPZDirectedLandscape.KPZFixedPoint
