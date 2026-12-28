/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FreeLimitCompletions.Existence
public import LeanPool.FreeLimitCompletions.SetsNotAlgebraic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open CategoryTheory Limits Functor LeanPool.FreeLimitCompletions

public theorem problem_exists_isFreeCompletion.{t, v₀, w, u₀} :
    ∀ (D : ShapeClass.{w, t}) (A : Type u₀) [Category.{v₀} A] [EssentiallySmall.{w} A],
      ∃ (E : Type (w + 1)) (_ : Category.{w} E) (j : A ⥤ E), IsFreeCompletion D j ∧
        j.Full ∧ j.Faithful ∧ DGenerates D j.obj :=
  exists_isFreeCompletion

public theorem problem_IsFreeCompletion_full_faithful.{t, v₀, w, u₀} :
    ∀ {D : ShapeClass.{w, t}} {A : Type u₀} [Category.{v₀} A] [EssentiallySmall.{w} A]
      {R : Type (w + 1)} [Category.{w} R] {j : A ⥤ R}, IsFreeCompletion D j →
      j.Full ∧ j.Faithful :=
  IsFreeCompletion.full_faithful

public theorem problem_exists_free_bicompletion.{v₀, w, u₀} :
    ∀ (A : Type u₀) [Category.{v₀} A] [EssentiallySmall.{w} A],
      ∃ (E : Type (w + 1)) (_ : Category.{w} E) (j : A ⥤ E), HasLimitsOfSize.{w, w} E ∧
        HasColimitsOfSize.{w, w} E ∧ j.Full ∧ j.Faithful ∧
        ∀ (C : Type (w + 1)) [Category.{w} C] [HasLimitsOfSize.{w, w} C]
          [HasColimitsOfSize.{w, w} C],
          ((ObjectProperty.ι fun r : E ⥤ C =>
              PreservesLimitsOfSize.{w, w} r ∧ PreservesColimitsOfSize.{w, w} r) ⋙
            (whiskeringLeft A E C).obj j).IsEquivalence :=
  exists_free_bicompletion

public theorem problem_exists_isUniversalModel_of_small.{ℓ, w} :
    ∀ {D : ShapeClass.{w, w + 1}} {A : Type w} [SmallCategory A]
      (S : Sketch.{w, w + 1, w, w, ℓ} D A) [Small.{w} S.cones.L] [Small.{w} S.cones.M],
      ∃ (R : Type (w + 1)) (_ : Category.{w} R) (j : A ⥤ R), IsUniversalModel S j ∧
        DGenerates D j.obj :=
  exists_isUniversalModel_of_small

public theorem problem_exists_isUniversalFor_of_isSmall.{ℓ, t, v, v₀, w, u, u₀} :
    ∀ {D : ShapeClass.{w, t}}, D.IsSmall → ∀ {A : Type u₀} [Category.{v₀} A]
      [EssentiallySmall.{w} A] (S : Sketch.{w, t, v₀, u₀, ℓ} D A),
      ∃ (E : Type w) (_ : SmallCategory E) (j : A ⥤ E), HasDLimits D E ∧ S.IsModel j ∧
        DGenerates D j.obj ∧
          ∀ (C : Type u) [Category.{v} C] [HasDLimits D C], IsUniversalFor S j C :=
  exists_isUniversalFor_of_isSmall

public theorem problem_IsDBasic_dGenerates.{t, v, w, u} :
    ∀ (D : ShapeClass.{w, t}) {R : Type u} [Category.{v} R] {I : Type w} {i : I → R},
      IsDBasic D i → DGenerates D i :=
  IsDBasic.dGenerates

public theorem problem_isDAlgebraic_iff_hasSmallPresentation.{w} :
    ∀ {D : ShapeClass.{w, w + 1}} {R : Type (w + 1)} [Category.{w} R],
      IsDAlgebraic D R ↔ HasSmallPresentation D R :=
  isDAlgebraic_iff_hasSmallPresentation

public theorem problem_isDAlgebraic_iff_essentiallySmall.{w} :
    ∀ {D : ShapeClass.{w, w + 1}}, D.IsSmall → ∀ (R : Type (w + 1)) [Category.{w} R]
      [HasDLimits D R], IsDAlgebraic D R ↔ EssentiallySmall.{w} R :=
  isDAlgebraic_iff_essentiallySmall

public theorem problem_dGenerates_two.{w} :
    DGenerates ShapeClass.limits.{w} (fun _ : PUnit.{w + 1} => ULift.{w} Bool) :=
  dGenerates_two

public theorem problem_not_isDAlgebraic_type.{w} :
    ¬ IsDAlgebraic ShapeClass.limits.{w} (Type w) :=
  not_isDAlgebraic_type
