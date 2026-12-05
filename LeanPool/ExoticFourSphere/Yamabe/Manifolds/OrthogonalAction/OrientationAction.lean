/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.OrthogonalAction
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Orthogonal Action: Orientation Action
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Manifolds

/-- The rotations acting on solder components preserve orientation. -/
class OrthogonalAction.Oriented (G : Type*) [Group G] [TopologicalSpace G] [Space G]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [OrthogonalAction G V] : Prop where
  det : ∀ g, (OrthogonalAction.rot G V g).toContinuousLinearMap.det = 1

end Yamabe.Manifolds

end

end ExoticFourSphere
