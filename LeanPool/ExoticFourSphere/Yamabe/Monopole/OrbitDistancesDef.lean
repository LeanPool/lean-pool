/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.AlmostKahlerAdaptedDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.ChiralAction
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitSets

namespace OAI

/-! Distances to calibrated orbits. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A combined lift of the chosen adaptation. -/
def lift (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) : SpinGaugeGroup :=
  SpinGaugeGroup.split (a.adapt θ)

/-- Distance to the regular orbit in adapted coordinates. -/
def distRegularOrbit (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (v : Spinor) : ℝ :=
  Spinor.distRegularOrbit (SpinGaugeGroup.pos (a.lift θ)⁻¹ v)

/-- Distance to the union of the three orbits in adapted coordinates. -/
def distCalibratedOrbits (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (v : Spinor) : ℝ :=
  Spinor.distCalibratedOrbits (SpinGaugeGroup.pos (a.lift θ)⁻¹ v)

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
