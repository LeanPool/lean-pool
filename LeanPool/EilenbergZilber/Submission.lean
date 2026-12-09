/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EilenbergZilber.BisimplicialDerivedOp
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_normalizedAW_shuffle_eq.{u_1, u_2} :
    ∀ {C : Type u_1} [CategoryTheory.Category.{u_2, u_1} C]
      [CategoryTheory.Abelian.{u_2, u_1} C]
      (X : LeanPool.EilenbergZilber.BisimplicialObject.{u_2, u_1} C),
      Eq (α :=
        CategoryTheory.Functor.obj LeanPool.EilenbergZilber.BisimplicialObject.N₂ X ⟶
          CategoryTheory.Functor.obj LeanPool.EilenbergZilber.BisimplicialObject.N₂ X)
        (CategoryTheory.CategoryStruct.comp X.normalizedAlexanderWhitney X.normalizedShuffleMap)
        (CategoryTheory.CategoryStruct.comp X.inclusionN₂
          (CategoryTheory.CategoryStruct.comp
            (CategoryTheory.CategoryStruct.comp X.alexanderWhitney X.shuffleMap) X.retractionN₂)) :=
  _root_.LeanPool.EilenbergZilber.BisimplicialObject.normalizedAW_shuffle_eq
