/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GrothendieckVanishing.GrothendieckVanishing
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_GrothendieckVanishing.{u} :
    ∀ (X : TopCat.{u}) [TopologicalSpace.NoetherianSpace.{u} (↑X : Type u)] (n : ℕ),
      (↑n : WithBot ℕ∞) > topologicalKrullDim.{u} (↑X : Type u) →
        ∀ (F : TopCat.Sheaf AddCommGrpCat X), Subsingleton.{u + 1} (CategoryTheory.Sheaf.H F n) :=
  _root_.GrothendieckVanishing
