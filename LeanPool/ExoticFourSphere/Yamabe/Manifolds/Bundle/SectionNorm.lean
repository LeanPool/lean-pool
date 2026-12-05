/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.SpinorNorm
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.DualityActionLaws

/-! # Norms of sections -/

namespace ExoticFourSphere

public section

open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type} (B : Bundle X SpinGaugeGroup)

theorem isometric_gaugeAlgebraBundle : B.gaugeAlgebraBundle.Isometric := fun _ _ =>
  SpinGaugeGroup.norm_adGauge _

theorem isometric_selfDualForms : B.selfDualForms.Isometric := fun _ _ =>
  SpinGaugeGroup.norm_selfDual _

theorem isometric_antiSelfDualForms : B.antiSelfDualForms.Isometric := fun _ _ =>
  SpinGaugeGroup.norm_antiSelfDual _

theorem isometric_equationTarget : B.equationTarget.Isometric :=
    B.isometric_selfDualForms.sum B.isometric_negativeSpinors

end Yamabe.Manifolds.Bundle

end

end ExoticFourSphere
