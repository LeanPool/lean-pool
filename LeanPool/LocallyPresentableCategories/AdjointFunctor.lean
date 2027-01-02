/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LocallyPresentableCategories.Reflective
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import TauCeti.CategoryTheory.Presentable.AdjointFunctorTheorems

/-!
# Accessible and complete categories, and the adjoint functor theorem

* `isLocallyPresentable_iff_isAccessibleCategory_and_hasLimits` (roadmap 1.3; Adámek–Rosický,
  Corollary 2.47): a category is locally presentable iff it is accessible and complete. For a
  complete `κ`-accessible `C`, the nerve `C ⥤ (presentableModel C κ)ᵒᵖ ⥤ Type w` is fully
  faithful, preserves limits and is accessible, hence a right adjoint by the general adjoint
  functor theorem and Mathlib's solution-set condition for accessible functors; so `C` is
  reflective in a presheaf category, hence cocomplete.
* `isRightAdjoint_iff` (roadmap 1.4; Adámek–Rosický, Theorem 1.66): between locally presentable
  categories a functor is a right adjoint iff it preserves limits and is accessible (from Tau Ceti,
  where it holds between accessible categories with a complete source).
* `isLeftAdjoint_iff` (roadmap 1.4): between locally presentable categories a functor is a left
  adjoint iff it preserves colimits (from Tau Ceti).
-/

@[expose] public section

namespace LeanPool.LocallyPresentableCategories

open CategoryTheory Limits Opposite

universe w v v' u u'

/-- Roadmap 1.3. A category is locally presentable iff it is accessible and complete
(Adámek–Rosický, Corollary 2.47). -/
theorem isLocallyPresentable_iff_isAccessibleCategory_and_hasLimits (C : Type u)
    [Category.{v} C] :
    IsLocallyPresentable.{w} C ↔ IsAccessibleCategory.{w} C ∧ HasLimitsOfSize.{w, w} C := by
  constructor
  · intro
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, _⟩
    obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
    have := isCardinalAccessible_presentableNerve C κ
    have : (presentableNerve C κ).IsAccessible.{w} :=
      Functor.isAccessible_of_isCardinalAccessible _ κ
    have : (presentableNerve C κ).IsRightAdjoint :=
      isRightAdjoint_of_preservesLimits_of_solutionSetCondition _
        (SolutionSetCondition.of_isCardinalAccessible _)
    have : Reflective (presentableNerve C κ) :=
      { L := (presentableNerve C κ).leftAdjoint
        adj := Adjunction.ofIsRightAdjoint _ }
    have : HasColimitsOfSize.{w, w} C :=
      ⟨fun J _ ↦ hasColimitsOfShape_of_reflective (presentableNerve C κ)⟩
    exact ⟨κ, inferInstance, { }⟩

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- For an adjunction `F ⊣ G` and `a : D`, the functor `Hom(a, G -)` is `Hom(F a, -)`. -/
noncomputable def shrinkCoyonedaCompIso [LocallySmall.{w} C] [LocallySmall.{w} D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) (a : D) :
    G ⋙ shrinkCoyoneda.{w}.obj (op a) ≅ shrinkCoyoneda.{w}.obj (op (F.obj a)) :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso (shrinkCoyonedaObjObjEquiv.trans
    ((adj.homEquiv _ _).symm.trans shrinkCoyonedaObjObjEquiv.symm))) (fun f ↦ by
      ext x
      obtain ⟨x, rfl⟩ := shrinkCoyonedaObjObjEquiv.symm.surjective x
      apply shrinkCoyonedaObjObjEquiv.injective
      have h₁ := shrinkYonedaObjObjEquiv_map_app (shrinkYonedaObjObjEquiv.symm x) (G.map f)
      have h₂ := shrinkYonedaObjObjEquiv_map_app
        (shrinkYonedaObjObjEquiv.symm ((adj.homEquiv _ _).symm x)) f
      simp only [Equiv.apply_symm_apply] at h₁ h₂
      simp only [shrinkCoyonedaObjObjEquiv]
      simp [h₁, h₂, Adjunction.homEquiv_naturality_right_symm])

/-- A right adjoint between accessible categories is accessible. -/
theorem isAccessible_of_isRightAdjoint [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    (G : C ⥤ D) [G.IsRightAdjoint] : G.IsAccessible.{w} :=
  G.isAccessible_of_isRightAdjoint

/-- Roadmap 1.4. Between locally presentable categories, a functor is a right adjoint iff it
preserves small limits and is accessible (Adámek–Rosický, Theorem 1.66). -/
theorem isRightAdjoint_iff [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    (G : C ⥤ D) :
    G.IsRightAdjoint ↔ PreservesLimitsOfSize.{w, w} G ∧ G.IsAccessible.{w} :=
  G.isRightAdjoint_iff_isAccessible_and_preservesLimits.trans and_comm

/-- A colimit-preserving functor `F` out of a locally presentable category satisfies the
solution-set condition for `F.op`, as `F.op` is a right adjoint. -/
theorem solutionSetCondition_op [IsLocallyPresentable.{w} C] [LocallySmall.{w} D] (F : C ⥤ D)
    [PreservesColimitsOfSize.{w, w} F] : SolutionSetCondition.{w} F.op :=
  have := F.isLeftAdjoint_of_preservesColimits
  solutionSetCondition_of_isRightAdjoint F.op

/-- Roadmap 1.4. Between locally presentable categories, a functor is a left adjoint iff it
preserves small colimits. -/
theorem isLeftAdjoint_iff [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    (F : C ⥤ D) :
    F.IsLeftAdjoint ↔ PreservesColimitsOfSize.{w, w} F :=
  F.isLeftAdjoint_iff_preservesColimits

end LeanPool.LocallyPresentableCategories
