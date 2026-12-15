/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Dilatations.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_Dila_universal_property.{v, u, v'} :
    ∀ {C : Type u} [CategoryTheory.Category.{v, u} C]
      (Z : CategoryTheory.Dilatations.Center.{v, u} C) {D : Type u}
      [CategoryTheory.Category.{v', u} D] (F : CategoryTheory.Functor.{v, v', u, u} C D),
      (CategoryTheory.Dilatations.ImageCenterLocalizationFunctor Z F).Faithful →
        (∀ (i : Z.I),
            CategoryTheory.Sieve.functorPushforward F (Z.N i) ≤
              CategoryTheory.Sieve.generate
                (CategoryTheory.Presieve.singleton (F.map (Z.mor i)))) →
          ∃! G : CategoryTheory.Functor (CategoryTheory.Dilatations.Dila Z) D,
            (CategoryTheory.Dilatations.CatToDila Z).comp G = F :=
  _root_.CategoryTheory.Dilatations.Dila_universal_property
