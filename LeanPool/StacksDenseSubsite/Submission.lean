/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.StacksDenseSubsite.Comparison
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open CategoryTheory Opposite LeanPool.StacksDenseSubsite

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
