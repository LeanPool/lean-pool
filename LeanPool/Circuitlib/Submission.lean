/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Circuitlib.Circuit.Category.Sequential
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_triangle.{u, v} :
    ∀ {V : Type v} {G : Type u} [Preorder V]
      (X Y : Circuit.SequentialCircuitCategory V G),
      CategoryTheory.CategoryStruct.comp
          (CategoryTheory.Iso.hom
            (X.associator Circuit.SequentialCircuitCategory.tensorUnit Y))
          (X.whiskerLeft (CategoryTheory.Iso.hom Y.leftUnitor)) =
        Circuit.SequentialCircuitCategory.whiskerRight
          (CategoryTheory.Iso.hom X.rightUnitor) Y :=
  _root_.Circuit.SequentialCircuitCategory.triangle
