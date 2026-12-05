/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.TransitionFunctions
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.QuaternionPowers
public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.RoundGeometry
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Combined
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold

/-! Canonical bundles with prescribed clutch on the sphere. -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.RoundSphere

open Manifolds Monopole Clutching
open Set Filter Topology

venue X E4
variable {P : Bundle X SO4}

namespace RoundGeometry

variable (r : RoundGeometry P)

/-- Overlap coordinate with values in Sp1. -/
def eqQuat (x : X) : Sp1 := unitQuaternion (r.positiveChart.inv x)

/-- Simple factor bundle. -/
def simple (k : ℤ) : Bundle X Sp1 :=
  .clutch r.positiveChart.region (fun x => r.eqQuat x ^ (-k))

variable (n : Fin 3 → ℤ)

/-- Product gauge bundle, with strictly trivial circle factor. -/
def gauge : Bundle X CoveringGaugeGroup :=
  .clutch r.positiveChart.region (clutchLift n ∘ r.eqQuat)

/-- Canonical combined bundle. -/
def canonical : Bundle X SpinGaugeGroup :=
  r.spinBundle.spinCombine ((r.gauge n).push GaugeGroup.proj)

/-- Canonical frame on positive stereographic chart. -/
def canonicalBall (_n : Fin 3 → ℤ) (x : X) : SpinGaugeGroup :=
  SpinGaugeGroup.spin (r.positiveFrame x)

/-- Canonical frame on negative stereographic chart. -/
def canonicalExterior (x : X) : SpinGaugeGroup :=
  SpinGaugeGroup.proj (r.negativeFrame x, GaugeGroup.proj (clutchLift n (r.eqQuat x))⁻¹)

end RoundGeometry

end Yamabe.RoundSphere

end

end

end ExoticFourSphere
