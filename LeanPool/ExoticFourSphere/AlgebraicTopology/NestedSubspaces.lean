/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.AlgebraicTopology.VanKampen.SubspacePaths
public import LeanPool.ExoticFourSphere.AlgebraicTopology.VanKampen.UniversalProperty

namespace OAI

@[expose] public section

/-!
# Nested subspaces
-/
namespace AlgebraicTopology
open VanKampen
open scoped VanKampen unitInterval Function
open Set

noncomputable section

/-- The subset of `t` whose underlying points belong to `s`. -/
abbrev subtypePreimage {X : Type*} (s t : Set X) : Set t := (Subtype.val : t → X) ⁻¹' s
def nestedSubtypeHomeomorph {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s ⊆ t) :
    subtypePreimage s t ≃ₜ s where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end
end AlgebraicTopology

end

end OAI
