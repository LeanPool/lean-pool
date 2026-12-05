/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.Configuration
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FramedBundle.NormalJets
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Modes

/-!
# Boundary: Collar Trace Definitions
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole

open Sobolev ExoticFourSphere.Yamabe.Boundary Gauge

variable {X EX : Type} [TopologicalSpace X] [Space X] [Model X EX]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]

variable (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) (m i : ℕ)

/-- Normal jet of all physical field components. -/
def configurationJets : ConfigurationSpace B.bundle m →ᴬ[ℝ] Trace (m - i) BoundaryFiber :=
  Classical.epsilon fun f => ∀ x, (f x).coef = Jet.coeff t.side (configurationLocal t B
    (configuration x)) i

/-- Normal jet of all physical variation components. -/
def variationJets : ConfigurationSpace B.bundle m →L[ℝ] Trace (m - i) BoundaryFiber :=
  (configurationJets t B m i).contLinear

/--
The output jets continuous linear map of type
`OutputSpace B.bundle m →L[ℝ] Trace (m - i) TangentialFiber`.
-/
def outputJets : OutputSpace B.bundle m →L[ℝ] Trace (m - i) TangentialFiber :=
  Classical.epsilon fun f => ∀ y, (f y).coef = Jet.coeff t.side (outputLocal t B y) i

/--
The lie jets continuous linear map of type
`B.bundle.gaugeAlgebraBundle.SobolevSections m →L[ℝ] Trace (m - i) GaugeAlgebra`.
-/
def lieJets : B.bundle.gaugeAlgebraBundle.SobolevSections m →L[ℝ] Trace (m - i) GaugeAlgebra :=
    B.gaugeAlgebraBundle.normalJet t m i

/-- Tangential boundary values of the absolute fields. -/
def configurationTrace : ConfigurationSpace B.bundle m →ᴬ[ℝ] Trace m TangentialFiber :=
  (Modes.map BoundaryFiber.tanL).toContinuousAffineMap.comp (configurationJets t B m 0)

/-- Tangential boundary values of variations. -/
def variationTrace : ConfigurationSpace B.bundle m →L[ℝ] Trace m TangentialFiber :=
  (configurationTrace t B m).contLinear

/-- Infinitesimal boundary gauges. -/
def lieTrace : B.bundle.gaugeAlgebraBundle.SobolevSections m →L[ℝ] Trace m GaugeAlgebra :=
    lieJets t B m 0

end Yamabe.TorusCap.Boundary.Collar

end

end

end ExoticFourSphere
