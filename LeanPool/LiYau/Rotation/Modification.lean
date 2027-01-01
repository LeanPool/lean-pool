/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Span

/-! # Rotational modifications of a bracket and the nilshadow operation -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

variable {L R : E →L[ℝ] E →L[ℝ] E}

/-- Algebraic conditions for removing a commuting family of rotations. -/
structure Modification (L R : E →L[ℝ] E →L[ℝ] E) (U W : Submodule ℝ E) : Prop where
  cover : U ⊔ W = ⊤
  derived : ∀ v w, L v w ∈ W
  kills : ∀ v ∈ W, R v = 0
  fixed : ∀ v, ∀ w ∈ U, R v w = 0
  image : ∀ v w, R v w ∈ W
  deriv : ∀ v, Derivation L (R v)
  commute : ∀ v w, Commute (R v) (R w)
  bounded : ∃ B : ℝ, 0 < B ∧ ∀ v, ‖exp (R v)‖ ≤ B

/-- The bracket after subtracting the rotation and adding its transposed term. -/
def shadow (L R : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  L - R + R.flip

section
omit [FiniteDimensional ℝ E]

theorem shadow_apply (L R : E →L[ℝ] E →L[ℝ] E) (v w : E) :
    shadow L R v w = L v w - R v w + R w v := rfl

theorem Modification.range (h : Modification L R U W) (v w : E) :
    shadow L R v w ∈ W := W.add_mem (W.sub_mem (h.derived v w) (h.image v w)) (h.image w v)

theorem Modification.ideal (h : Modification L R U W) (v : E) {w : E} (k : w ∈ W) :
    shadow L R v w = (L v - R v) w := by
  rw [shadow_apply,h.kills _ k]
  change _ + (0:E) = _
  rw [add_zero]
  rfl

theorem Modification.rotation (h : Modification L R U W) (v : E) :
    Derivation (shadow L R) (R v) := by
  intro x y
  have c (z w : E) : R v (R z w) = R z (R v w) := DFunLike.congr_fun (h.commute v z).eq w
  simp only [shadow_apply,map_add,map_sub,h.deriv v x y,c x y,c y x,h.kills _ (h.image _ _)]
  change _ = _ - (0:E) + _ + (_ - _ + (0:E))
  abel

theorem shadow_skew (s : ∀ v w, L v w = -L w v) (R : E →L[ℝ] E →L[ℝ] E)
    (v w : E) : shadow L R v w = - shadow L R w v := by
  rw [shadow_apply,shadow_apply,s v w]
  abel
end

end Rotation
end
end LiYau
