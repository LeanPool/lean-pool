/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LocallyPresentableCategories.Reflective
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition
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

/-- Roadmap 1.4. Between locally presentable categories, a functor is a right adjoint iff it
preserves small limits and is accessible (Adámek–Rosický, Theorem 1.66). -/
theorem isRightAdjoint_iff [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    (G : C ⥤ D) :
    G.IsRightAdjoint ↔ PreservesLimitsOfSize.{w, w} G ∧ G.IsAccessible.{w} :=
  G.isRightAdjoint_iff_isAccessible_and_preservesLimits.trans and_comm

/-- Roadmap 1.4. Between locally presentable categories, a functor is a left adjoint iff it
preserves small colimits. -/
theorem isLeftAdjoint_iff [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    (F : C ⥤ D) :
    F.IsLeftAdjoint ↔ PreservesColimitsOfSize.{w, w} F :=
  F.isLeftAdjoint_iff_preservesColimits

end LeanPool.LocallyPresentableCategories
