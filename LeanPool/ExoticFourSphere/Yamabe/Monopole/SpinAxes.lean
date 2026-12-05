/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinLie
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.OrthogonalAction

/-! SO(4) axis representation. -/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Monopole.SO4
open Manifolds

@[reducible] instance : OrthogonalAction SO4 E4 where
  hom := gl
  iso R x y := (val R).inner_map_map x y

lemma axes_eq : OrthogonalAction.rot SO4 E4 = gl := rfl

end Yamabe.Monopole.SO4

end

end ExoticFourSphere
