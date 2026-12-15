/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DirectedTopologyLean4.DirectedVanKampen
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_directed_van_kampen.{u} :
    ∀ {X : dTopCat.{u}} {X₁ X₂ : Set (↑X : Type u)},
      IsOpen X₁ →
        IsOpen X₂ →
          X₁ ∪ X₂ = Set.univ →
            CategoryTheory.IsPushout
              (FundamentalCategory.fundamentalCategoryFunctor.map
                (dTopCat.DirectedSubsetHom Set.inter_subset_left))
              (FundamentalCategory.fundamentalCategoryFunctor.map
                (dTopCat.DirectedSubsetHom Set.inter_subset_right))
              (FundamentalCategory.fundamentalCategoryFunctor.map (dTopCat.DirectedSubtypeHom X₁))
              (FundamentalCategory.fundamentalCategoryFunctor.map (dTopCat.DirectedSubtypeHom
                X₂)) :=
  _root_.DirectedVanKampen.directed_van_kampen
