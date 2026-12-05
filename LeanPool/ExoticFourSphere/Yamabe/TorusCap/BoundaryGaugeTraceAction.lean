/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.BoundaryGauge.Action
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.InteriorProblem

namespace OAI

set_option autoImplicit false

public noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Filter Topology

/-- Concrete torus boundary data for relative degree problems. -/
abbrev traceAction : BoundaryAction where
  GaugeGroup := BoundaryGauges
  TraceSpace := TangentialTrace
  action := traceGaugeAction

end Yamabe.TorusCap

end

end OAI
