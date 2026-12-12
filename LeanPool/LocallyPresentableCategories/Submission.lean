/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LocallyPresentableCategories.AdjointFunctor
public import LeanPool.LocallyPresentableCategories.GabrielUlmer
public import LeanPool.LocallyPresentableCategories.Ind
public import LeanPool.LocallyPresentableCategories.Reflective
public import LeanPool.LocallyPresentableCategories.Restrict
public import LeanPool.LocallyPresentableCategories.Theory
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hasLimitsOfSize_of_isCardinalLocallyPresentable.{w, v, u} :
    ∀ (D : Type u) [CategoryTheory.Category.{v, u} D] (κ' : Cardinal.{w})
      [Fact (Cardinal.IsRegular.{w} κ')]
      [CategoryTheory.IsCardinalLocallyPresentable.{w, v, u} D κ'],
      CategoryTheory.Limits.HasLimitsOfSize.{w, w, v, u} D :=
  _root_.LeanPool.LocallyPresentableCategories.hasLimitsOfSize_of_isCardinalLocallyPresentable

public theorem problem_isCardinalLocallyPresentable_iff_exists_reflective.{w, v, u} :
    ∀ (C : Type u) [CategoryTheory.Category.{v, u} C] (κ : Cardinal.{w})
      [Fact (Cardinal.IsRegular.{w} κ)],
      CategoryTheory.IsCardinalLocallyPresentable.{w, v, u} C κ ↔
        ∃ (A : Type w) (_x : CategoryTheory.SmallCategory.{w} A) (G :
          CategoryTheory.Functor.{v, w, u, w + 1} C
            (CategoryTheory.Functor.{w, w, w, w + 1} (Opposite.{w + 1} A) (Type w))),
          CategoryTheory.Functor.Full.{v, w, u, w + 1} G ∧
            CategoryTheory.Functor.Faithful.{v, w, u, w + 1} G ∧
              CategoryTheory.Functor.IsRightAdjoint.{w, v, w + 1, u} G ∧
                CategoryTheory.Functor.IsCardinalAccessible.{w, v, w, u, w + 1} G κ :=
  _root_.LeanPool.LocallyPresentableCategories.isCardinalLocallyPresentable_iff_exists_reflective

public theorem problem_isRightAdjoint_iff.{w, v, v', u, u'} :
    ∀ {C : Type u} [CategoryTheory.Category.{v, u} C] {D : Type u'}
      [CategoryTheory.Category.{v', u'} D]
      [CategoryTheory.IsLocallyPresentable.{w, v, u} C]
      [CategoryTheory.IsLocallyPresentable.{w, v', u'} D]
      (G : CategoryTheory.Functor.{v, v', u, u'} C D),
      CategoryTheory.Functor.IsRightAdjoint.{v', v, u', u} G ↔
        CategoryTheory.Limits.PreservesLimitsOfSize.{w, w, v, v', u, u'} G ∧
          CategoryTheory.Functor.IsAccessible.{w, v, v', u, u'} G :=
  _root_.LeanPool.LocallyPresentableCategories.isRightAdjoint_iff

public theorem problem_isLeftAdjoint_iff.{w, v, v', u, u'} :
    ∀ {C : Type u} [CategoryTheory.Category.{v, u} C] {D : Type u'}
      [CategoryTheory.Category.{v', u'} D]
      [CategoryTheory.IsLocallyPresentable.{w, v, u} C]
      [CategoryTheory.IsLocallyPresentable.{w, v', u'} D]
      (F : CategoryTheory.Functor.{v, v', u, u'} C D),
      CategoryTheory.Functor.IsLeftAdjoint.{v, v', u, u'} F ↔
        CategoryTheory.Limits.PreservesColimitsOfSize.{w, w, v, v', u, u'} F :=
  _root_.LeanPool.LocallyPresentableCategories.isLeftAdjoint_iff

public theorem problem_isFinitelyAccessibleCategory_iff_exists_ind.{w, v, u} :
    ∀ (C : Type u) [CategoryTheory.Category.{v, u} C],
      CategoryTheory.IsFinitelyAccessibleCategory.{w, v, u} C ↔
        ∃ (A : Type w) (_x : CategoryTheory.SmallCategory.{w} A),
          Nonempty.{max (max (max (w + 2) (u + 1)) (w + 1)) (v + 1)}
            (CategoryTheory.Equivalence.{v, w, u, w + 1} C (CategoryTheory.Ind.{w, w} A)) :=
  _root_.LeanPool.LocallyPresentableCategories.isFinitelyAccessibleCategory_iff_exists_ind

public theorem problem_isCardinalLocallyPresentable_iff_exists_isLocal.{w, v, u} :
    ∀ (C : Type u) [CategoryTheory.Category.{v, u} C] (κ : Cardinal.{w})
      [Fact (Cardinal.IsRegular.{w} κ)],
      CategoryTheory.IsCardinalLocallyPresentable.{w, v, u} C κ ↔
        ∃ (A : Type w) (_x : CategoryTheory.SmallCategory.{w} A) (W :
          CategoryTheory.MorphismProperty.{w, w + 1}
            (CategoryTheory.Functor.{w, w, w, w + 1} (Opposite.{w + 1} A) (Type w)))
          (_ : CategoryTheory.MorphismProperty.IsSmall.{w, w, w + 1} W),
          (∀ ⦃X Y : CategoryTheory.Functor.{w, w, w, w + 1} (Opposite.{w + 1} A) (Type w)⦄
              (f : Quiver.Hom.{w, w + 1} X Y),
              W f →
                CategoryTheory.IsCardinalPresentable.{w, w, w + 1} X κ ∧
                  CategoryTheory.IsCardinalPresentable.{w, w, w + 1} Y κ) ∧
            Nonempty.{max (max (max (w + 2) (u + 1)) (w + 1)) (v + 1)}
              (CategoryTheory.Equivalence.{v, w, u, w + 1} C
                (CategoryTheory.ObjectProperty.FullSubcategory.{w, w + 1}
                  (CategoryTheory.MorphismProperty.isLocal.{w, w + 1} W))) :=
  _root_.LeanPool.LocallyPresentableCategories.isCardinalLocallyPresentable_iff_exists_isLocal

public theorem problem_isCardinalLocallyPresentable_iff_exists_models.{w, v, u} :
    ∀ (C : Type u) [CategoryTheory.Category.{v, u} C] (κ : Cardinal.{w})
      [Fact (Cardinal.IsRegular.{w} κ)],
      CategoryTheory.IsCardinalLocallyPresentable.{w, v, u} C κ ↔
        ∃ (T : Type w) (_x : CategoryTheory.SmallCategory.{w} T),
          LeanPool.LocallyPresentableCategories.HasCardinalSmallLimits.{w, w, w} T κ ∧
            Nonempty.{max (max (max (w + 2) (u + 1)) (w + 1)) (v + 1)}
              (CategoryTheory.Equivalence.{v, w, u, w + 1} C
                (LeanPool.LocallyPresentableCategories.Models.{w} T κ)) :=
  _root_.LeanPool.LocallyPresentableCategories.isCardinalLocallyPresentable_iff_exists_models

public theorem problem_nonempty_isCardinalPresentable_models_equivalence.{w} :
    ∀ (T : Type w) [CategoryTheory.SmallCategory.{w} T] (κ : Cardinal.{w})
      [Fact (Cardinal.IsRegular.{w} κ)],
      LeanPool.LocallyPresentableCategories.HasCardinalSmallLimits.{w, w, w} T κ →
        Nonempty.{w + 2}
          (CategoryTheory.Equivalence.{w, w, w + 1, w}
            (CategoryTheory.ObjectProperty.FullSubcategory.{w, w + 1} (C :=
              LeanPool.LocallyPresentableCategories.Models.{w} T κ)
              (CategoryTheory.isCardinalPresentable.{w, w, w + 1}
                (LeanPool.LocallyPresentableCategories.Models.{w} T κ) κ))
            (Opposite.{w + 1} T)) :=
  _root_.LeanPool.LocallyPresentableCategories.nonempty_isCardinalPresentable_models_equivalence

public theorem problem_exists_iso_restrict.{w} :
    ∀ {T T' : Type w} [CategoryTheory.SmallCategory.{w} T]
      [CategoryTheory.SmallCategory.{w} T'] {κ : Cardinal.{w}}
      [Fact (Cardinal.IsRegular.{w} κ)],
      LeanPool.LocallyPresentableCategories.HasCardinalSmallLimits.{w, w, w} T' κ →
        ∀
          (U :
            CategoryTheory.Functor.{w, w, w + 1, w + 1}
              (LeanPool.LocallyPresentableCategories.Models.{w} T' κ)
              (LeanPool.LocallyPresentableCategories.Models.{w} T κ))
          [CategoryTheory.Functor.IsRightAdjoint.{w, w, w + 1, w + 1} U]
          [CategoryTheory.Functor.IsCardinalAccessible.{w, w, w, w + 1, w + 1} U κ],
          ∃ (G : CategoryTheory.Functor.{w, w, w, w} T T') (hG :
            LeanPool.LocallyPresentableCategories.PreservesCardinalSmallLimits.{w, w, w, w,
                w}
              G κ),
            Nonempty.{w + 2}
              (CategoryTheory.Iso.{w + 1, w + 1} U
                (LeanPool.LocallyPresentableCategories.restrict.{w} G hG)) :=
  _root_.LeanPool.LocallyPresentableCategories.exists_iso_restrict
