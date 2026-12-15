/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FactorizationSystems.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_factorization_iso_is_unique_slice.{u, v} :
    ∀ {C : Type u} [CategoryTheory.Category.{v, u} C] {X : C}
      {L R : CategoryTheory.MorphismProperty.{v, u} C}
      (F : CategoryTheory.FactorizationSystem L R) {f g : CategoryTheory.Over.{v, u} X}
      (φ : f ⟶ g) (im : CategoryTheory.Over.{v, u} X) (left : f ⟶ im)
      (p : CategoryTheory.MorphismPropertySlice L X left) (right : im ⟶ g)
      (q : CategoryTheory.MorphismPropertySlice R X right)
      (fact : CategoryTheory.CategoryStruct.comp left right = φ)
      (i : CategoryTheory.imageSlice (L := L) (R := R) F φ ≅ im),
      CategoryTheory.CategoryStruct.comp (CategoryTheory.leftMapSlice (L := L) (R := R) F φ)
            i.hom =
          left →
        CategoryTheory.CategoryStruct.comp i.hom right =
            CategoryTheory.rightMapSlice (L := L) (R := R) F φ →
          i =
            (CategoryTheory.factorizationIsoSlice (L := L) (R := R) F φ im left p right q
                  fact).fst
              (β := fun (i : CategoryTheory.imageSlice (L := L) (R := R) F φ ≅ im) ↦
              CategoryTheory.CategoryStruct.comp
                    (CategoryTheory.leftMapSlice (L := L) (R := R) F φ) i.hom =
                  left ∧
                CategoryTheory.CategoryStruct.comp i.hom right =
                  CategoryTheory.rightMapSlice (L := L) (R := R) F φ) :=
  _root_.CategoryTheory.factorization_iso_is_unique_slice
