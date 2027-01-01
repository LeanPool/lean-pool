/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FundamentalLocalizers.Basic
public import LeanPool.FundamentalLocalizers.Components
public import LeanPool.FundamentalLocalizers.Duality
public import LeanPool.FundamentalLocalizers.FibrantReplacement
public import LeanPool.FundamentalLocalizers.LocalizedEquivalence
public import LeanPool.FundamentalLocalizers.OverBase
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mem_iff_op.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        ∀ {X Y : Type u} [CategoryTheory.SmallCategory X] [CategoryTheory.SmallCategory Y]
          (f : CategoryTheory.Functor X Y), W f.toCatHom ↔ W f.op.toCatHom :=
  _root_.LeanPool.FundamentalLocalizers.mem_iff_op

public theorem problem_mem_of_isCoasphericalFunctor.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        ∀ {A B : Type u} [CategoryTheory.SmallCategory A] [CategoryTheory.SmallCategory B]
          (F : CategoryTheory.Functor A B),
          (∀ b : B, LeanPool.HomotopyTheoryOfCategories.IsAspherical W
            (CategoryTheory.StructuredArrow b F)) → W F.toCatHom :=
  _root_.LeanPool.FundamentalLocalizers.mem_of_isCoasphericalFunctor

public theorem problem_isAspherical_op_iff.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        ∀ (A : Type u) [CategoryTheory.SmallCategory A],
          LeanPool.HomotopyTheoryOfCategories.IsAspherical W A ↔
            LeanPool.HomotopyTheoryOfCategories.IsAspherical W Aᵒᵖ :=
  _root_.LeanPool.FundamentalLocalizers.isAspherical_op_iff

public theorem problem_mem_of_bijective_of_components.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat} {X Y : Type u}
      [CategoryTheory.SmallCategory X] [CategoryTheory.SmallCategory Y]
      {f : CategoryTheory.Functor X Y},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        Function.Bijective f.mapConnectedComponents →
          (∀ i : CategoryTheory.ConnectedComponents X,
            W (LeanPool.FundamentalLocalizers.mapComponent f i).toCatHom) →
            W f.toCatHom :=
  _root_.LeanPool.FundamentalLocalizers.mem_of_bijective_of_components

public theorem problem_isTotallyAspherical_W₀_iff.{u} :
    ∀ (A : Type u) [CategoryTheory.SmallCategory A],
      LeanPool.FundamentalLocalizers.IsTotallyAspherical
          LeanPool.HomotopyTheoryOfCategories.W₀ A ↔
        LeanPool.FundamentalLocalizers.HasConnectedProducts A :=
  _root_.LeanPool.FundamentalLocalizers.isTotallyAspherical_W₀_iff

public theorem problem_not_isTotallyAspherical_Winfty_singleObj :
    ¬LeanPool.FundamentalLocalizers.IsTotallyAspherical
      LeanPool.HomotopyTheoryOfCategories.Winfty LeanPool.FundamentalLocalizers.BZ2 :=
  _root_.LeanPool.FundamentalLocalizers.not_isTotallyAspherical_Winfty_singleObj

public theorem problem_isFiberwiseEquivalence_iff_isLocalEquivalence_of_isProper.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat} {X Y S : Type u}
      [CategoryTheory.SmallCategory X] [CategoryTheory.SmallCategory Y]
      [CategoryTheory.SmallCategory S] {f : CategoryTheory.Functor X Y}
      {p : CategoryTheory.Functor Y S},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        LeanPool.FundamentalLocalizers.IsProper W (CategoryTheory.Functor.comp f p) →
          LeanPool.FundamentalLocalizers.IsProper W p →
            (LeanPool.FundamentalLocalizers.IsFiberwiseEquivalence W f p ↔
              LeanPool.FundamentalLocalizers.IsLocalEquivalence W f p) :=
  _root_.LeanPool.FundamentalLocalizers.isFiberwiseEquivalence_iff_isLocalEquivalence_of_isProper

public theorem problem_isFiberwiseEquivalence_iff_isColocalEquivalence_of_isSmooth.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat} {X Y S : Type u}
      [CategoryTheory.SmallCategory X] [CategoryTheory.SmallCategory Y]
      [CategoryTheory.SmallCategory S] {f : CategoryTheory.Functor X Y}
      {p : CategoryTheory.Functor Y S},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        LeanPool.FundamentalLocalizers.IsSmooth W (CategoryTheory.Functor.comp f p) →
          LeanPool.FundamentalLocalizers.IsSmooth W p →
            (LeanPool.FundamentalLocalizers.IsFiberwiseEquivalence W f p ↔
              LeanPool.FundamentalLocalizers.IsColocalEquivalence W f p) :=
  _root_.LeanPool.FundamentalLocalizers.isFiberwiseEquivalence_iff_isColocalEquivalence_of_isSmooth

public theorem problem_IsLocalEquivalence_comp.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat} {X Y S : Type u}
      [CategoryTheory.SmallCategory X] [CategoryTheory.SmallCategory Y]
      [CategoryTheory.SmallCategory S] {f : CategoryTheory.Functor X Y}
      {p : CategoryTheory.Functor Y S},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        ∀ {T : Type u} [CategoryTheory.SmallCategory T] (g : CategoryTheory.Functor S T),
          LeanPool.FundamentalLocalizers.IsLocalEquivalence W f p →
            LeanPool.FundamentalLocalizers.IsLocalEquivalence W f
              (CategoryTheory.Functor.comp p g) :=
  _root_.LeanPool.FundamentalLocalizers.IsLocalEquivalence.comp

public theorem problem_IsColocalEquivalence_comp.{u} :
    ∀ {W : CategoryTheory.MorphismProperty CategoryTheory.Cat} {X Y S : Type u}
      [CategoryTheory.SmallCategory X] [CategoryTheory.SmallCategory Y]
      [CategoryTheory.SmallCategory S] {f : CategoryTheory.Functor X Y}
      {p : CategoryTheory.Functor Y S},
      LeanPool.HomotopyTheoryOfCategories.IsBasicLocalizer W →
        ∀ {T : Type u} [CategoryTheory.SmallCategory T] (g : CategoryTheory.Functor S T),
          LeanPool.FundamentalLocalizers.IsColocalEquivalence W f p →
            LeanPool.FundamentalLocalizers.IsColocalEquivalence W f
              (CategoryTheory.Functor.comp p g) :=
  _root_.LeanPool.FundamentalLocalizers.IsColocalEquivalence.comp

public theorem problem_BaseChangeCube_mem.{u, v} :
    ∀ {M : Type u} [CategoryTheory.Category.{v} M] {W Fib : CategoryTheory.MorphismProperty M}
      {X Y S S' : M} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y} {g : S' ⟶ S}
      [CategoryTheory.Limits.HasPullbacks M] [W.IsStableUnderComposition]
      [W.HasOfPostcompProperty W] [Fib.IsStableUnderBaseChange],
      (∀ {X Y : M} (f : X ⟶ Y), ∃ (Z : M) (j : X ⟶ Z) (q : Z ⟶ Y),
        CategoryTheory.CategoryStruct.comp j q = f ∧ W j ∧ Fib q) →
        (∀ ⦃P X Y Z : M⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
          CategoryTheory.IsPullback fst snd f g → Fib f → W g → W fst) →
          Fib p → Fib q → CategoryTheory.CategoryStruct.comp f q = p → W f →
            ∀ c : LeanPool.FundamentalLocalizers.BaseChangeCube p q f g, W c.f' :=
  _root_.LeanPool.FundamentalLocalizers.BaseChangeCube.mem

public theorem problem_emballage.{v₁, v₂, v₃, u₁, u₂, u₃} :
    ∀ {C : Type u₁} [CategoryTheory.Category.{v₁} C] {D : Type u₂}
      [CategoryTheory.Category.{v₂} D] {D' : Type u₃} [CategoryTheory.Category.{v₃} D']
      {W : CategoryTheory.MorphismProperty C} (P : CategoryTheory.ObjectProperty C)
      (Φ : CategoryTheory.Functor C C) (hΦ : ∀ X, P (Φ.obj X))
      (hΦW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (Φ.map f)),
      LeanPool.FundamentalLocalizers.LinkedBy W Φ (CategoryTheory.Functor.id C) →
        ∀ (L : CategoryTheory.Functor C D) [L.IsLocalization W]
          (L' : CategoryTheory.Functor P.FullSubcategory D')
          [L'.IsLocalization (W.inverseImage P.ι)],
          Nonempty (CategoryTheory.Iso
              (CategoryTheory.Functor.comp
                ((LeanPool.FundamentalLocalizers.LocalizerMorphism.fullSubcategoryInclusion
                  W P).localizedFunctor L' L)
                ((LeanPool.FundamentalLocalizers.LocalizerMorphism.liftToFullSubcategory
                  P Φ hΦ hΦW).localizedFunctor L L'))
              (CategoryTheory.Functor.id D')) ∧
            Nonempty (CategoryTheory.Iso
              (CategoryTheory.Functor.comp
                ((LeanPool.FundamentalLocalizers.LocalizerMorphism.liftToFullSubcategory
                  P Φ hΦ hΦW).localizedFunctor L L')
                ((LeanPool.FundamentalLocalizers.LocalizerMorphism.fullSubcategoryInclusion
                  W P).localizedFunctor L' L))
              (CategoryTheory.Functor.id D)) :=
  _root_.LeanPool.FundamentalLocalizers.emballage

public theorem problem_fibrantObjects_localization_equivalence.{v₁, v₂, v₃, u₁, u₂, u₃} :
    ∀ {E : Type u₁} [CategoryTheory.Category.{v₁} E] [CategoryTheory.Limits.HasTerminal E]
      {Fib W : CategoryTheory.MorphismProperty E} {D : Type u₂}
      [CategoryTheory.Category.{v₂} D]
      (L : CategoryTheory.Functor (LeanPool.FundamentalLocalizers.Fibrant Fib).FullSubcategory D)
      [L.IsLocalization (W.inverseImage (LeanPool.FundamentalLocalizers.Fibrant Fib).ι)]
      [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange]
      [CategoryTheory.Limits.HasBinaryProducts E]
      (hB : ∀ {X Y : E} (f : X ⟶ Y), ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y),
        CategoryTheory.CategoryStruct.comp j q = f ∧ Fib.llp j ∧ W j ∧ Fib q)
      [W.HasTwoOutOfThreeProperty] {D' : Type u₃} [CategoryTheory.Category.{v₃} D']
      (L' : CategoryTheory.Functor E D') [L'.IsLocalization W],
      Nonempty (CategoryTheory.Iso
          (CategoryTheory.Functor.comp (LeanPool.FundamentalLocalizers.inclusionLoc (W := W) L L')
            (LeanPool.FundamentalLocalizers.replLoc L hB L'))
          (CategoryTheory.Functor.id D)) ∧
        Nonempty (CategoryTheory.Iso
          (CategoryTheory.Functor.comp (LeanPool.FundamentalLocalizers.replLoc L hB L')
            (LeanPool.FundamentalLocalizers.inclusionLoc (W := W) L L'))
          (CategoryTheory.Functor.id D')) :=
  _root_.LeanPool.FundamentalLocalizers.fibrantObjects_localization_equivalence
