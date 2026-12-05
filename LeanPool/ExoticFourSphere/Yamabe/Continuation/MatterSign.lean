/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Continuation.Involution
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.ConfigurationAction
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorBlocks
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.QuaternionGroup
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

/-!
# Involutions defining the fixed locus

The circle in the gauge group acts, in particular the involution at -1 acts.
The involution leaves everything except charged spinors fixed.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.PerturbedEquations
open Yamabe Manifolds Gauge Sobolev Monopole
open scoped Yamabe.NormedInstances

/-- The out sign is `(ContinuousLinearMap.id ℝ _).prodMap (Spinor.tri - Spinor.charged)`. -/
def outSign : EquationFiber →L[ℝ] EquationFiber :=
  (ContinuousLinearMap.id ℝ _).prodMap (Spinor.tri - Spinor.charged)

sobModels X E

variable [CompactSpace X] (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
  (m : ℕ) [HighOrder m]

/-- Circle of constant gauges. -/
def gaugeCircle : Circle →G SobolevGaugeGroup B m :=
  letI : Nonempty (Circle →G SobolevGaugeGroup B m) := ⟨1⟩
  Classical.epsilon fun c : Circle →G SobolevGaugeGroup B m => ∀ z x, c z x
    = SpinGaugeGroup.gauge (GaugeGroup.circle z)

/-- The cfg sign is `(configurationAction B m).lin (gaugeCircle B (m + 1) (-1))`. -/
def cfgSign : ConfigurationSpace B m →L[ℝ] ConfigurationSpace B m :=
  (configurationAction B m).lin (gaugeCircle B (m + 1) (-1))

/-- The eq sign is `(outputRepresentation B m).lin (gaugeCircle B (m + 2) (-1))`. -/
def eqSign : OutputSpace B m →L[ℝ] OutputSpace B m :=
  (outputRepresentation B m).lin (gaugeCircle B (m + 2) (-1))

end Yamabe.Continuation.PerturbedEquations

end

end

end ExoticFourSphere
