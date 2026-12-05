/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinAxes
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.OrthogonalAction.OrientationAction

/-!
# Monopole: Spin Oriented
-/

namespace ExoticFourSphere

namespace Yamabe.Monopole.SO4
open Manifolds

public instance : OrthogonalAction.Oriented SO4 E4 := ⟨fun R => SO4.det R⟩

end Yamabe.Monopole.SO4

end ExoticFourSphere
