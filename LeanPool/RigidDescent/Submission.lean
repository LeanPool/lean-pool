/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RigidDescent.Foundations.Brown
public import LeanPool.RigidDescent.TheoremA
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremA.{v, u} :
    ∀ {T : Type u} [inst : CategoryTheory.Category.{v, u} T]
      [inst_1 : CategoryTheory.Preadditive.{v, u} T]
      [inst_2 : CategoryTheory.Limits.HasZeroObject.{v, u} T]
      [CategoryTheory.HasShift.{v, u, 0} T ℤ]
      [inst_4 :
        ∀ (n : ℤ),
          CategoryTheory.Functor.Additive.{v, u, v, u} (CategoryTheory.shiftFunctor T n)]
      [CategoryTheory.Pretriangulated.{v, u} T]
      [CategoryTheory.IsTriangulated.{v, u} T]
      [CategoryTheory.MonoidalCategory.{v, u} T]
      [CategoryTheory.BraidedCategory.{v, u} T] [CategoryTheory.MonoidalClosed.{v, u} T]
      [RigidDescent.TensorTriangulated.{v, u} T]
      [RigidDescent.RigidlyCompactlyGenerated.{v, u} T] {B I : T}
      [CategoryTheory.MonObj B]
      (δ : I ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit.{v, u} T (𝒞 := inst))
      (ε : B ⟶ I⟦1⟧),
      Membership.mem (γ := Set (CategoryTheory.Pretriangulated.Triangle.{v, u} T))
          (@CategoryTheory.Pretriangulated.distinguishedTriangles _ _ inst_2 _ inst_1 inst_4
            _)
          (CategoryTheory.Pretriangulated.Triangle.mk δ CategoryTheory.MonObj.one ε) →
        [RigidDescent.IsDescentType δ, RigidDescent.IsEffectiveDescentType.{v, u} B,
            RigidDescent.IsNilPure δ,
            ∃ (E : T) (j :
              CategoryTheory.MonoidalCategoryStruct.tensorUnit.{v, u} T (𝒞 := inst) ⟶ E),
              RigidDescent.IsPureMono j ∧ RigidDescent.thickTensorIdeal.{v, u} B E].TFAE :=
  _root_.RigidDescent.theoremA

public theorem problem_theoremA_of_splitMono.{v, u} :
    ∀ {T : Type u} [inst : CategoryTheory.Category.{v, u} T]
      [inst_1 : CategoryTheory.Preadditive.{v, u} T]
      [inst_2 : CategoryTheory.Limits.HasZeroObject.{v, u} T]
      [CategoryTheory.HasShift.{v, u, 0} T ℤ]
      [inst_4 :
        ∀ (n : ℤ),
          CategoryTheory.Functor.Additive.{v, u, v, u} (CategoryTheory.shiftFunctor T n)]
      [CategoryTheory.Pretriangulated.{v, u} T]
      [CategoryTheory.IsTriangulated.{v, u} T]
      [CategoryTheory.MonoidalCategory.{v, u} T]
      [CategoryTheory.BraidedCategory.{v, u} T] [CategoryTheory.MonoidalClosed.{v, u} T]
      [RigidDescent.TensorTriangulated.{v, u} T]
      [RigidDescent.RigidlyCompactlyGenerated.{v, u} T] {B I : T}
      (η : CategoryTheory.MonoidalCategoryStruct.tensorUnit.{v, u} T (𝒞 := inst) ⟶ B)
      [CategoryTheory.IsSplitMono (X :=
          CategoryTheory.MonoidalCategoryStruct.tensorObj.{v, u} (𝒞 := inst) B
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit.{v, u} T (𝒞 := inst)))
          (CategoryTheory.MonoidalCategoryStruct.whiskerLeft B η)]
      (δ : I ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit.{v, u} T (𝒞 := inst))
      (ε : B ⟶ I⟦1⟧),
      Membership.mem (γ := Set (CategoryTheory.Pretriangulated.Triangle.{v, u} T))
          (@CategoryTheory.Pretriangulated.distinguishedTriangles _ _ inst_2 _ inst_1 inst_4
            _)
          (CategoryTheory.Pretriangulated.Triangle.mk δ η ε) →
        [RigidDescent.IsDescentType δ, RigidDescent.IsEffectiveDescentType.{v, u} B,
            RigidDescent.IsNilPure δ,
            ∃ (E : T) (j :
              CategoryTheory.MonoidalCategoryStruct.tensorUnit.{v, u} T (𝒞 := inst) ⟶ E),
              RigidDescent.IsPureMono j ∧ RigidDescent.thickTensorIdeal.{v, u} B E].TFAE :=
  _root_.RigidDescent.theoremA_of_splitMono

public theorem problem_brown_representability.{v, u} :
    ∀ {T : Type u} [CategoryTheory.Category.{v, u} T]
      [CategoryTheory.Preadditive.{v, u} T]
      [CategoryTheory.Limits.HasZeroObject.{v, u} T]
      [CategoryTheory.HasShift.{v, u, 0} T ℤ]
      [
        ∀ (n : ℤ),
          CategoryTheory.Functor.Additive.{v, u, v, u} (CategoryTheory.shiftFunctor T n)]
      [CategoryTheory.Pretriangulated.{v, u} T]
      [RigidDescent.CompactlyGenerated.{v, u} T]
      (H : CategoryTheory.Functor.{v, v, u, v + 1} Tᵒᵖ AddCommGrpCat),
      @CategoryTheory.Functor.IsHomological _ _ _
          (CategoryTheory.Pretriangulated.Opposite.instHasShiftOppositeInt T) _ H _ _ _
          CategoryTheory.Pretriangulated.Opposite.instOpposite _ →
        RigidDescent.SendsCoproductsToProducts H →
          ∃ (X : T) (u : (↑(H.obj (Opposite.op X)) : Type v)),
            ∀ (Y : T),
              Function.Bijective (β := (↑(H.obj (Opposite.op Y)) : Type v))
                fun (a : Y ⟶ X) ↦
                (CategoryTheory.ConcreteCategory.hom (FC :=
                      fun (x1 x2 : AddCommGrpCat.{v}) ↦ (↑x1 : Type v) →+ (↑x2 : Type v))
                      (CC := AddCommGrpCat.carrier) (H.map a.op) :
                    (↑(H.obj (Opposite.op X)) : Type v) →
                      (↑(H.obj (Opposite.op Y)) : Type v))
                  u :=
  _root_.RigidDescent.brown_representability
