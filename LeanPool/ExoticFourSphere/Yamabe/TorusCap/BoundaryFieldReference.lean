/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.BoundaryFieldTrace
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.TorusLieCoord

/-! The axial reference trace. -/

namespace ExoticFourSphere

public noncomputable section
namespace Yamabe.TorusCap

open Yamabe Monopole
open scoped Real

/-- Reference axial flat connection on the hex torus, zero spinor.

In coordinates `(x,y,z)`, its connection 1-form is `−2π • TorusAngles.lie t dx`.
Here we give its components in the coframe
`dx/2, √3 (dy + dx/2), (2/√3) dz`.
The holonomy along the x circle is `t` exponentiated (angles in turns).
-/
def flatReference : TorusAngles →L[ℝ] TangentialFiber :=
  TangentialFiber.vec 0 ∘L ((-4 * π) • TorusAngles.lie)

theorem center_apply (t) :
    flatReference t = TangentialFiber.vec 0 ((-4 * π) • TorusAngles.lie t) := by rfl

@[simp] theorem a_center (t) :
    (flatReference t).connection = Pi.single 0 ((-4 * π) • TorusAngles.lie t)
      := by rw [center_apply, TangentialFiber.a_vec]

@[simp] theorem v_center (t) : (flatReference t).spinor = 0 := by simp [center_apply]

/-- Reference trace defined by `TangentialTrace.const ∘L flatReference`. -/
def referenceTrace : TorusAngles →L[ℝ] TangentialTrace := TangentialTrace.const ∘L flatReference

@[simp] theorem referenceTrace_apply (t) (y) : referenceTrace t y = flatReference t
  := by simp [referenceTrace]

end Yamabe.TorusCap

end

end ExoticFourSphere
