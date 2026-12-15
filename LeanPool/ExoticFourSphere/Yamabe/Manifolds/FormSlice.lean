/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Form.ExteriorDerivative
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.ProductModel
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BundleParametricSections

/-! Exterior differentiation with topological parameters. -/

namespace ExoticFourSphere

public section

namespace Yamabe.Manifolds

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : Type*} [TopologicalSpace T]
  {p : ℕ}

theorem exteriorDerivativeWithin_param (α : Form (Param T × X) V p) (s : Set (Param T × X))
    (t : Param T) (x : X) :
    exteriorDerivativeWithin α s (t, x) =
      exteriorDerivativeWithin (X := X) (α ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  unfold exteriorDerivativeWithin
  rw [diffWithin_param, tangentBundle_param]
  rfl

theorem exteriorDerivative_param (α : Form (Param T × X) V p) (t : Param T) (x : X) :
    exteriorDerivative α (t, x) = exteriorDerivative (X := X) (α ∘ Prod.mk t) x :=
  exteriorDerivativeWithin_param α Set.univ t x

end Yamabe.Manifolds

end

end ExoticFourSphere
