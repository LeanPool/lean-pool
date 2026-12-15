/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HomotopyTheoryOfCategories.CofibrationCategory
public import LeanPool.HomotopyTheoryOfCategories.Direct
public import LeanPool.HomotopyTheoryOfCategories.FundamentalGroupoid
public import LeanPool.HomotopyTheoryOfCategories.Localizer
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_Winfty_le :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        LeanPool.HomotopyTheoryOfCategories.Winfty ≤ W :=
  _root_.LeanPool.HomotopyTheoryOfCategories.Winfty_le

public theorem problem_isBasicLocalizer_Winfty :
    LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer
      LeanPool.HomotopyTheoryOfCategories.Winfty :=
  _root_.LeanPool.HomotopyTheoryOfCategories.isBasicLocalizer_Winfty

public theorem problem_isBasicLocalizer_W₀ :
    LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer
      LeanPool.HomotopyTheoryOfCategories.W₀ :=
  _root_.LeanPool.HomotopyTheoryOfCategories.isBasicLocalizer_W₀

public theorem problem_mem_of_isAsphericalFunctor.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        ∀ {A B : Type u} [CategoryTheory.SmallCategory A]
          [CategoryTheory.SmallCategory B] (F : CategoryTheory.Functor A B),
          LeanPool.HomotopyTheoryOfCategories.IsAsphericalFunctor W F → W F.toCatHom :=
  _root_.LeanPool.HomotopyTheoryOfCategories.mem_of_isAsphericalFunctor

public theorem problem_mem_of_isLeftAdjoint.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        ∀ {A B : Type u} [CategoryTheory.SmallCategory A]
          [CategoryTheory.SmallCategory B] (F : CategoryTheory.Functor A B)
          [F.IsLeftAdjoint], W F.toCatHom :=
  _root_.LeanPool.HomotopyTheoryOfCategories.mem_of_isLeftAdjoint

public theorem problem_mem_of_isRightAdjoint.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        ∀ {A B : Type u} [CategoryTheory.SmallCategory A]
          [CategoryTheory.SmallCategory B] (F : CategoryTheory.Functor A B)
          [F.IsRightAdjoint], W F.toCatHom :=
  _root_.LeanPool.HomotopyTheoryOfCategories.mem_of_isRightAdjoint

public theorem problem_W₁_iff_isEquivalence.{u} :
    ∀ {G H : Type u} [CategoryTheory.Groupoid G] [CategoryTheory.Groupoid H]
      (F : CategoryTheory.Functor G H),
      LeanPool.HomotopyTheoryOfCategories.W₁ F.toCatHom ↔ F.IsEquivalence :=
  _root_.LeanPool.HomotopyTheoryOfCategories.W₁_iff_isEquivalence

public theorem problem_nonempty_reedyStructure_nat_iff.{v, u} :
    ∀ (C : Type u) [CategoryTheory.Category.{v, u} C],
      Nonempty.{max 1 (u + 1)}
          (HomotopicalAlgebra.ReedyStructure (CategoryTheory.MorphismProperty.identities C)
            ⊤ ℕ) ↔
        ∃ (_x : LeanPool.HomotopyTheoryOfCategories.IsDirect.{v, u} C),
          ∀ (X : C),
            LeanPool.HomotopyTheoryOfCategories.IsDirect.rank.{v, u} X < Ordinal.omega0 :=
  _root_.LeanPool.HomotopyTheoryOfCategories.nonempty_reedyStructure_nat_iff

public theorem problem_brown_factorization.{v, u} :
    ∀ (C : Type u) [CategoryTheory.Category.{v, u} C]
      [HomotopicalAlgebra.CategoryWithCofibrations.{v, u} C]
      [HomotopicalAlgebra.CategoryWithWeakEquivalences.{v, u} C]
      [CategoryTheory.Limits.HasInitial.{v, u} C]
      [LeanPool.HomotopyTheoryOfCategories.IsCofibrationCategory.{v, u} C] {X Y : C},
      HomotopicalAlgebra.cofibrations C (X := CategoryTheory.Limits.initial.{v, u} C)
          (CategoryTheory.Limits.initial.to X) →
        HomotopicalAlgebra.cofibrations C (X := CategoryTheory.Limits.initial.{v, u} C)
            (CategoryTheory.Limits.initial.to Y) →
          ∀ (f : X ⟶ Y),
            ∃ (Z : C) (i : X ⟶ Z) (r : Z ⟶ Y) (j : Y ⟶ Z),
              HomotopicalAlgebra.cofibrations C i ∧
                HomotopicalAlgebra.cofibrations C j ∧
                  HomotopicalAlgebra.weakEquivalences C j ∧
                    CategoryTheory.CategoryStruct.comp j r =
                        CategoryTheory.CategoryStruct.id Y ∧
                      CategoryTheory.CategoryStruct.comp i r = f :=
  _root_.LeanPool.HomotopyTheoryOfCategories.brown_factorization
