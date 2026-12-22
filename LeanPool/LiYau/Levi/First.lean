/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Hom

/-! # The first Whitehead lemma for bounded representations of perfect algebras -/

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


/-- The brackets span the entire underlying vector space. -/
def Perfect (L : E →L[ℝ] E →L[ℝ] E) : Prop :=
  Submodule.span ℝ {w | ∃ x y, L x y = w} = ⊤

/-- The action sends each bracket to the commutator of the corresponding operators. -/
def Rep (L : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] F →L[ℝ] F) : Prop :=
  ∀ x y v, A (L x y) v = A x (A y v) - A y (A x v)

/-- A perfect Lie bracket whose adjoint exponential words are uniformly bounded. -/
structure CompactType (L : E →L[ℝ] E →L[ℝ] E) : Prop where
  skew : ∀ x y, L x y = -L y x
  jacobi : ∀ x, Rotation.Derivation L (L x)
  bounded : Bounded L
  perfect : Perfect L

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Perfect.ext (p : Perfect L) {f g : Lin}
    (h : ∀ x y, f (L x y) = g (L x y)) : f = g := by
  have z : ⊤ ≤ LinearMap.ker (f-g).toLinearMap := by
    rw [← show Submodule.span ℝ {w | ∃ x y, L x y = w} = ⊤ from p]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    exact sub_eq_zero.mpr (h x y)
  ext w
  exact sub_eq_zero.mp (show f w - g w = 0 from z (show w ∈ (⊤ : Submodule ℝ E) from trivial))

theorem CompactType.rep (h : CompactType L) : Rep L L := by
  intro x y v
  exact eq_sub_of_add_eq (h.jacobi x y v).symm

theorem Rep.orbit (a : Rep L A) (x : E) (v : F) :
    hom L A x (A.flip v) = A.flip (A x v) := by
  ext y
  change A x (A y v) - A (L x y) v = A y (A x v)
  rw [a x y v,sub_sub_cancel]

end

theorem first (h : CompactType L) (a : Rep L A) (b : Bounded A)
    {f : Lin} (e : ∀ x y, f (L x y) = A x (f y) - A y (f x)) :
    ∃ v, ∀ x, f x = A x v := by
  let U := LinearMap.range A.flip.toLinearMap
  have c (x) : Rotation.Preserves (hom L A x) U := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(a.orbit x v).symm⟩
  have k (x) : hom L A x f ∈ U := by
    refine ⟨f x,?_⟩
    ext y
    change A y (f x) = A x (f y) - f (L x y)
    rw [e,sub_sub_cancel]
  obtain ⟨g,⟨v,m⟩,j⟩ := (h.bounded.hom b).reduce U c k
  have d (x y) : A x (g y) = g (L x y) :=
    sub_eq_zero.mp (DFunLike.congr_fun (j x) y)
  have l (x) : A x v = g x - f x := DFunLike.congr_fun m x
  have z : g = 0 := by
    apply h.perfect.ext
    intro x y
    have r := a x y v
    rw [l,l,l,map_sub,map_sub,d,d,h.skew y x,map_neg,e] at r
    change g (L x y) = 0
    linear_combination (norm := abel) -r
  exact ⟨-v,fun x => by rw [map_neg,l,z];simp⟩

end
end LiYau.Levi
