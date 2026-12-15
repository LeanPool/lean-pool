/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Identification
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Model

/-!
# Tube: Covers
-/

namespace ExoticFourSphere

@[expose] public section

namespace Yamabe.Manifolds

variable {X Y E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E]

/-- The seam covers the boundary. -/
def Tube.Covers (t : Tube X Y) : Prop := ∀ x, Inside x ∨ x ∈ t.seam

end Yamabe.Manifolds

end

end ExoticFourSphere
