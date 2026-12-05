/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.VectorBundle

/-!
# Bundle: Line Subbundle
-/

namespace ExoticFourSphere


@[expose] public section

namespace Yamabe.Manifolds.Bundle

open Filter Topology

variable {X F : Type} [TopologicalSpace X] [Space X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real projective section, specified via local sections spanning the lines. -/
def HasLineSubbundle (V : VectorBundle X F) : Prop :=
  ∃ l : X → Submodule ℝ F, ∀ x, ∃ s : X → F, s x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, V.SmoothSectionAt 0 s y ∧ l y = Submodule.span ℝ {s y}

end Yamabe.Manifolds.Bundle

end

end ExoticFourSphere
