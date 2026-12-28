/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.StacksDenseSubsite.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open CategoryTheory Opposite LeanPool.StacksDenseSubsite

public theorem problem_stack_restriction_dense.{w} :
    ∀ {C : Type w} [SmallCategory C] {S : Type (w + 1)} [LargeCategory S] (i : C ⥤ S) [i.Full]
      [i.Faithful] (J : GrothendieckTopology C) (K : GrothendieckTopology S) [i.IsDenseSubsite J K],
      (∀ X : BasedCategory.{w, w + 1} S, IsDescentStack X.p K →
        IsDescentStack (restrBased i X).p J) ∧
      (∀ (X Y : BasedCategory.{w, w + 1} S) [X.p.IsFibered] [Y.p.IsFibered],
        IsDescentStack X.p K → IsDescentStack Y.p K →
        (restrHom i : CartHom X Y ⥤ CartHom (restrBased i X) (restrBased i Y)).IsEquivalence) ∧
      (∀ Z : BasedCategory.{w, w + 1} C, IsDescentStack Z.p J →
        ∃ X : BasedCategory.{w, w + 1} S, IsDescentStack X.p K ∧
          ∃ Θ : CartHom (restrBased i X) Z, IsEquivOver Θ.obj) :=
  stack_restriction_dense

public theorem problem_exists_restr_isEquivOver.{v, v₁, v₂, u, u₁, u₂} :
    ∀ {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] (i : C ⥤ S) [i.Full]
      [i.Faithful] (J : GrothendieckTopology C) (K : GrothendieckTopology S) [i.IsDenseSubsite J K]
      (Z : BasedCategory.{v₂, u₂} C), IsDescentStack Z.p J →
      ∃ X : BasedCategory.{max u v₁ v₂, max u u₁ v v₁ v₂ u₂} S, IsDescentStack X.p K ∧
        ∃ Θ : CartHom (restrBased i X) Z, IsEquivOver Θ.obj :=
  exists_restr_isEquivOver

public theorem problem_exists_restr_isEquivOver_of_isStack.{v, v', v₁, u, u', u₁} :
    ∀ {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] (i : C ⥤ S) [i.Full]
      [i.Faithful] (J : GrothendieckTopology C) (K : GrothendieckTopology S) [i.IsDenseSubsite J K]
      (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) [G.IsStack J],
      ∃ X : BasedCategory.{max u v v₁ v', max u u₁ v v₁ v' u'} S, IsDescentStack X.p K ∧
        ∃ Θ : CartHom (restrBased i X)
          (BasedCategory.ofFunctor (Pseudofunctor.CoGrothendieck.forget G)), IsEquivOver Θ.obj :=
  exists_restr_isEquivOver_of_isStack

public theorem problem_Extension_isDescentStack.{v, v₁, v₂, u, u₁, u₂} :
    ∀ {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {Z : Type u₂} [Category.{v₂} Z]
      {q : Z ⥤ C} {i : C ⥤ S} [i.Full] [i.Faithful] {J : GrothendieckTopology C}
      {K : GrothendieckTopology S} [i.IsDenseSubsite J K],
      IsDescentStack q J → IsDescentStack (Extension.proj q i) K :=
  Extension.isDescentStack

public theorem problem_isDescentStack_of_restr.{v, v₁, v₂, u, u₁, u₂} :
    ∀ {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {X : Type u₂} [Category.{v₂} X]
      {p : X ⥤ S} {i : C ⥤ S} {J : GrothendieckTopology C} {K : GrothendieckTopology S} [i.Full]
      [i.Faithful] [i.IsDenseSubsite J K] [p.IsFibered], IsDescentStack (Restr.proj p i) J →
      (∀ E : S, GluesHom p (CostructuredArrow.toOver i E)) →
      (∀ E : S, GluesObj p (CostructuredArrow.toOver i E)) → IsDescentStack p K :=
  isDescentStack_of_restr

public theorem problem_isStack_iff_isDescentStack.{v, v', u, u'} :
    ∀ {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
      {J : GrothendieckTopology C},
      F.IsStack J ↔ IsDescentStack (Pseudofunctor.CoGrothendieck.forget F) J :=
  isStack_iff_isDescentStack

public theorem problem_IsDescentStack_restr.{v, v₁, v₂, u, u₁, u₂} :
    ∀ {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {X : Type u₂} [Category.{v₂} X]
      {p : X ⥤ S} {i : C ⥤ S} {J : GrothendieckTopology C} {K : GrothendieckTopology S} [i.Full]
      [i.Faithful] [i.IsDenseSubsite J K],
      IsDescentStack p K → IsDescentStack (Restr.proj p i) J :=
  IsDescentStack.restr

public theorem problem_restrHom_isEquivalence.{v, v₁, v₂, v₃, u, u₁, u₂, u₃} :
    ∀ {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {i : C ⥤ S}
      {X : BasedCategory.{v₂, u₂} S} {Y : BasedCategory.{v₃, u₃} S} {K : GrothendieckTopology S}
      [i.Full] [i.Faithful] [i.IsCoverDense K] [X.p.IsFibered] [Y.p.IsFibered],
      IsDescentStack Y.p K →
      (restrHom i : CartHom X Y ⥤ CartHom (restrBased i X) (restrBased i Y)).IsEquivalence :=
  restrHom_isEquivalence

public theorem problem_restrHom_isEquivalence_of_isStack.{v, v', v₁, v₂, u, u', u₁, u₂} :
    ∀ {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] (i : C ⥤ S) [i.Full]
      [i.Faithful] (K : GrothendieckTopology S) [i.IsCoverDense K]
      (X : BasedCategory.{v₂, u₂} S) [X.p.IsFibered]
      (G : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{v', u'}) [G.IsStack K],
      (restrHom i :
        CartHom X (BasedCategory.ofFunctor (Pseudofunctor.CoGrothendieck.forget G)) ⥤
          CartHom (restrBased i X) (restrBased i _)).IsEquivalence :=
  restrHom_isEquivalence_of_isStack

public theorem problem_IsDescentStack_gluesHom_of_covers.{v₁, v₂, v₃, u₁, u₂, u₃} :
    ∀ {S : Type u₁} [Category.{v₁} S] {X : Type u₂} [Category.{v₂} X] {p : X ⥤ S}
      {K : GrothendieckTopology S} {E : S} {I : Type u₃} [Category.{v₃} I] {P : I ⥤ Over E}
      [P.Full], IsDescentStack p K → Covers K P → GluesHom p P :=
  IsDescentStack.gluesHom_of_covers

public theorem problem_IsDescentStack_gluesObj_of_covers.{v₁, v₂, v₃, u₁, u₂, u₃} :
    ∀ {S : Type u₁} [Category.{v₁} S] {X : Type u₂} [Category.{v₂} X] {p : X ⥤ S}
      {K : GrothendieckTopology S} {E : S} {I : Type u₃} [Category.{v₃} I] {P : I ⥤ Over E}
      [P.Full] [P.Faithful], IsDescentStack p K → Covers K P → GluesObj p P :=
  IsDescentStack.gluesObj_of_covers
