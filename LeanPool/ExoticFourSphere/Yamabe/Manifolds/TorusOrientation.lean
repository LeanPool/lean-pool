/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.ManifoldOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts

/-!
Standard orientations of the additive circle and finite tori (`Fin n` coordinates).
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds

open Yamabe.Fredholm

/-- Standard orientation in the period-one coordinate. -/
def circleOrientation : Orientation UnitAddCircle := fun _ => LinearOrientation.real

/-- Standard orientation in ordered coordinates. -/
def torusOrientation (n : ℕ) : Orientation (UnitAddTorus (Fin n)) := fun _ =>
  LinearOrientation.standard n

@[simp] theorem circleOrientation_apply (x : UnitAddCircle) : circleOrientation x
  = LinearOrientation.real := rfl

@[simp] theorem torusOrientation_apply (n : ℕ) (x : UnitAddTorus (Fin n)) :
    torusOrientation n x = LinearOrientation.standard n := rfl

/-- Standard orientation on the 3-torus. -/
abbrev threeTorusOrientation : Orientation (UnitAddTorus (Fin 3)) := torusOrientation 3

end Yamabe.Manifolds

end

end

end ExoticFourSphere
