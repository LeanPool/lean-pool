/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ProductGeometry.ShearForm
import LeanPool.ExoticFourSphere.Yamabe.Surgery.ProductGeometry.ShearMap

/-!
# Symplectic seam shears
-/

namespace ExoticFourSphere

namespace Yamabe.Surgery.ProductGeometry
open Manifolds

public instance instShearGeometry (X : Type*) [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
    [RegularModel X ⊤] [T2Space X] : Shear.Geometry X :=
  Shear.geometry X

end Yamabe.Surgery.ProductGeometry

end ExoticFourSphere
