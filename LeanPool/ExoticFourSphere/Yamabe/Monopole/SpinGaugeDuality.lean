/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGaugeAdjointDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.DualityRepresentations

/-!
# Spin and gauge actions on adjoint-valued self-dual and anti-self-dual forms
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

/-- Self dual defined by `DualityComponents.rotMap.comp (rot.prod adGauge)`. -/
def selfDual : SpinGaugeGroup →G
    (DualityComponents GaugeAlgebra ≃L[ℝ] DualityComponents GaugeAlgebra) :=
    DualityComponents.rotMap.comp (rot.prod adGauge)
/-- Anti self dual defined by `DualityComponents.rotMapAnti.comp (rot.prod adGauge)`. -/
def antiSelfDual : SpinGaugeGroup →G
    (DualityComponents GaugeAlgebra ≃L[ℝ] DualityComponents GaugeAlgebra) :=
    DualityComponents.rotMapAnti.comp (rot.prod adGauge)

theorem selfDual_apply (k : SpinGaugeGroup) : selfDual k = DualityComponents.rotMap
    (rot k, adGauge k) := rfl
theorem antiSelfDual_apply (k : SpinGaugeGroup) : antiSelfDual k = DualityComponents.rotMapAnti
    (rot k, adGauge k) := rfl

end Yamabe.Monopole.SpinGaugeGroup

end

end

end ExoticFourSphere
