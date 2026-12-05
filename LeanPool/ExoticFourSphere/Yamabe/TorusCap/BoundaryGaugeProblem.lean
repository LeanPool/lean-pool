/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.BoundaryGaugeTraceAction
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarTraceDefinitions
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.ConfigurationAction
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.TraceHomomorphism
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.MonopoleMap

/-! Interior problem gauge problem with restriction to torus boundary. -/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.TorusCap
open Manifolds Monopole Gauge Sobolev Boundary.Collar
open scoped Yamabe.NormedInstances

sobModels X E
variable [CompactSpace X]

/-- The interior equation and trace action associated with the framed collar. -/
abbrev collarProblem (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    [Fact (B.bundle.Regular ⊤)] (q : Equation X) : InteriorProblem traceAction where
  GaugeGroup := SobolevGaugeGroup B.bundle (gaugeOrder + 2)
  Configurations := ConfigurationSpace B.bundle (gaugeOrder + 1)
  EquationSpace := OutputSpace B.bundle gaugeOrder
  action := configurationAction B.bundle (gaugeOrder + 1)
  representation := outputRepresentation B.bundle gaugeOrder
  gaugeTrace := gaugeTrace t B (gaugeOrder + 2)
  traceMap := fun x => TangentialTrace.coeTrace.symm (configurationTrace t B (gaugeOrder + 1) x)
  equation := monopoleMap B.bundle q gaugeOrder

end Yamabe.TorusCap

end

end

end ExoticFourSphere
