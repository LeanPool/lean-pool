/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.GaugeOnData
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.BoundaryGauge.Action

/-!
# Boundary: Gauge On Action
-/

namespace ExoticFourSphere


public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Manifolds Monopole

lemma traceGaugeAction_act_eq_onGauge (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3) :
    traceGaugeAction.act g u y = onGauge g u y := by
  exact TangentialFiber.ext (fun i => (act_a g u y i).trans (onGauge_a g u y i).symm)
    ((act_v g u y).trans (onGauge_v g u y).symm)

end Yamabe.TorusCap.Boundary.Collar

end

end

end ExoticFourSphere
