/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.First

/-! # Infinitesimal action on alternating two-cochains -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {L : E →L[ℝ] E →L[ℝ] E} {A : E →L[ℝ] F →L[ℝ] F}
local notation "Lin" => E →L[ℝ] F
local notation "Bil" => E →L[ℝ] E →L[ℝ] F


open ContinuousLinearMap
/-- The Lie algebra coboundary of a linear map for the given action. -/
def delta (L : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] F →L[ℝ] F) (f : Lin) : Bil :=
  ((compL ℝ E F F).flip f).comp A - A.flip.comp f - (compL ℝ E E F f).comp L

/-- An alternating bilinear map satisfying the cocycle identity. -/
def Two (L : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] F →L[ℝ] F) (c : Bil) : Prop :=
  (∀ x y, c x y = - c y x) ∧ ∀ x, hom L (hom L A) x c = delta L A (c x)

/-- The submodule of bilinear maps obtained as coboundaries. -/
def boundaries (L : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] F →L[ℝ] F) : Submodule ℝ (Bil) where
  carrier := Set.range (delta L A)
  zero_mem' := ⟨0,by ext;simp [delta]⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    refine ⟨f+g,?_⟩
    ext x y
    simp [delta];abel
  smul_mem' := by
    rintro t _ ⟨f,rfl⟩
    exact ⟨t • f,by ext;simp [delta,smul_sub]⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem delta_apply (f : Lin) (x y : E) :
    delta L A f x y = A x (f y) - A y (f x) - f (L x y) := rfl

theorem hom_two (x : E) (c : Bil) (y z : E) :
    hom L (hom L A) x c y z = A x (c y z) - c y (L x z) - c (L x y) z := rfl

theorem delta_equivariant (h : CompactType L) (a : Rep L A) (f : Lin) (x : E) :
    hom L (hom L A) x (delta L A f) = delta L A (hom L A x f) := by
  ext y z
  rw [hom_two]
  simp only [delta_apply,hom_apply,map_sub,h.jacobi x y z,map_add,a x y,a x z]
  abel

theorem delta_two (h : CompactType L) (a : Rep L A) (f : Lin) :
    Two L A (delta L A f) := by
  constructor
  · intro x y
    rw [delta_apply,delta_apply,h.skew x y,map_neg]
    abel
  intro x
  rw [delta_equivariant h a]
  ext y z
  simp only [delta_apply,hom_apply,map_sub,a y z]
  abel

theorem Two.add_delta {c : Bil} (e : Two L A c) (h : CompactType L) (a : Rep L A) (f : Lin) :
    Two L A (delta L A f + c) := by
  obtain ⟨b,k⟩ := delta_two h a f
  constructor
  · intro x y
    change delta L A f x y + c x y = -(delta L A f y x + c y x)
    rw [b x y,e.1 x y,neg_add]
  intro x
  rw [map_add,k,e.2]
  ext y z
  change delta L A (delta L A f x) y z + delta L A (c x) y z =
    delta L A (delta L A f x + c x) y z
  generalize delta L A f x = u
  simp only [delta_apply]
  simp
  abel

end
end LiYau.Levi
