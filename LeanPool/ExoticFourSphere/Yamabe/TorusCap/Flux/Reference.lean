/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Flux.BoundaryIntegrals
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.BoundaryFieldSliceCalculus

/-! Vanishing on axial reference traces. -/

namespace ExoticFourSphere

public section

namespace Yamabe.TorusCap.Flux

open Manifolds Monopole MeasureTheory
open scoped RealInnerProductSpace

theorem boundaryHessian_zero_referenceTrace (t : TorusAngles) (y : Tor3) :
    boundaryHessian 0 (referenceTrace t) y = 0 := by
  have h : ⇑(referenceTrace t) = fun _ => flatReference t := funext (referenceTrace_apply _)
  simp [boundaryHessian, nablaTangentialFiber, h, sliceDerivative_const]

theorem chargeD_referenceTrace (t : TorusAngles) (i : Node) (y : Tor3) :
    chargeD (referenceTrace t) i y = 0 := by
  simp [chargeD, boundaryHessian_zero_referenceTrace]

@[simp] theorem charge_referenceTrace (t : TorusAngles) (i : Node) : charge (referenceTrace t) i
  = 0 := by
  simp [charge, chargeD_referenceTrace]

@[simp] theorem spin_referenceTrace (t : TorusAngles) : spin (referenceTrace t) = 0 := by
  simp [spin]

theorem EnergyBoundsAt.of_referenceTrace {η : ℝ} {u : TangentialTrace}
    (h : EnergyBoundsAt η u 0) (t : TorusAngles) :
    EnergyBoundsAt η u (referenceTrace t) where
  charge_le i := by simpa using h.charge_le i
  spin_le := by simpa using h.spin_le
  small := h.small
  small_cap y := by simp

end Yamabe.TorusCap.Flux

end

end ExoticFourSphere
