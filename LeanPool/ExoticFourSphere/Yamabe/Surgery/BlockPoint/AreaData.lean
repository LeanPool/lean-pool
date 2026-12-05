/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.BlockPointAreaProduct
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.BlockPoint.PantsProducts
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Pants.GeometryData

/-!
# Block area

This form is symplectic on each ambient block. It will descend with
signs to the block manifold via the seam transitions.
-/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.Surgery.BlockPoint

open Manifolds

/-- The value of `productArea (Pants.area z.coordinates.1) (Pants.area z.coordinates.2)`. -/
@[expose] def area (z : BlockPoint) : Alternating ((ℝ × ℝ) × (ℝ × ℝ)) ℝ 2 :=
  productArea (Pants.area z.coordinates.1) (Pants.area z.coordinates.2)

theorem area_eq (z : BlockPoint) :
    area z = productArea (Pants.area z.coordinates.1) (Pants.area z.coordinates.2) := rfl

end Yamabe.Surgery.BlockPoint

end

end

end ExoticFourSphere
