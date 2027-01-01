/-
Copyright (c) 2026 Arnaud Mayeux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arnaud Mayeux
-/
module

public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import Mathlib.CategoryTheory.Localization.Construction

/-!
# Centers and generators of categorical dilatations

The generators remember whether a morphism of the ambient localization comes from the base
category or represents a permitted fraction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finset
open CategoryTheory.Localization.Construction

universe v u

namespace CategoryTheory.Dilatations

/-- **Definition 2.9.** A center `{[Nᵢ,dᵢ]}ᵢ∈I` in `C`. -/
structure Center (C : Type u) [Category.{v} C] where
  /-- Indices of the denominator morphisms and their numerator sieves. -/
  I : Type u
  (nonempty : Nonempty I)
  /-- Domain of each denominator morphism. -/
  dom : I → C
  /-- Codomain of each denominator morphism. -/
  cod : I → C
  /-- Morphisms by which the corresponding numerators may be divided. -/
  mor : ∀ i : I, dom i ⟶ cod i
  /-- Permitted numerators, stable under precomposition. -/
  N   : ∀ i : I, Sieve (C := C) (cod i)

variable {C : Type u} [Category.{v} C]
variable (Z : Center C)

/-- Whether a dependent morphism is one of the chosen denominators. -/
def IsCenterMor (f : Σ X Y : C, X ⟶ Y) : Prop :=
  ∃ i : Z.I, f = ⟨Z.dom i, Z.cod i, Z.mor i⟩

/-- The MorphismProperty corresponding to IsCenterMor. -/
def CenterMorphismProperty : MorphismProperty C := fun X Y f => IsCenterMor Z ⟨X, Y, f⟩

/-- The localized category obtained by formally inverting the morphisms in
    CenterMorphismProperty. -/
def CenterLocalization : Type u := (CenterMorphismProperty Z).Localization

/-- The canonical functor from C to the localization. -/
def LocalizationFunctor : C ⥤ (CenterMorphismProperty Z).Localization :=
    (CenterMorphismProperty Z).Q

/-- A chosen denominator together with a permitted numerator. -/
def CenterSievePair : Type (max u v) :=
  Σ i : Z.I, Σ X : C, { f : X ⟶ Z.cod i // Z.N i f }

/-- The quiver obtained by adjoining formal inverses of the chosen denominators. -/
def localizationQuiver := LocQuiver (CenterMorphismProperty Z)

/-- The formal inverse of the denominator attached to a numerator. -/
def inverseInPath (p : CenterSievePair Z) :
    ιPaths (CenterMorphismProperty Z) (Z.cod p.1) ⟶
    ιPaths (CenterMorphismProperty Z) (Z.dom p.1) :=
  Localization.Construction.ψ₂ (CenterMorphismProperty Z)
    (Z.mor p.1) ⟨p.1, rfl⟩

/-- The path consisting of a numerator followed by its formal denominator inverse. -/
def fractionInPath (p : CenterSievePair Z) :
    ιPaths (CenterMorphismProperty Z) (p.2.1) ⟶
    ιPaths (CenterMorphismProperty Z) (Z.dom p.1) :=
  Localization.Construction.ψ₁ (CenterMorphismProperty Z) p.2.2.val ≫
    inverseInPath Z p

/-- A permitted fraction evaluated in the ambient localization. -/
def fractionInLocalization (p : CenterSievePair Z) :
    objEquiv (CenterMorphismProperty Z) p.2.1 ⟶
      objEquiv (CenterMorphismProperty Z) (Z.dom p.1) :=
  cast (by simp only [objEquiv_apply])
    ((CenterMorphismProperty Z).Q.map p.2.2.val ≫
      wInv (Z.mor p.1) (show CenterMorphismProperty Z (Z.mor p.1) from ⟨p.1, rfl⟩))

/-- Whether a localization morphism is represented by one permitted fraction. -/
def IsPairMor
    (f : Σ X Y : (CenterMorphismProperty Z).Localization, X ⟶ Y) : Prop :=
  ∃ p : CenterSievePair Z,
    f =
      ⟨objEquiv (CenterMorphismProperty Z) (p.2.1),
       objEquiv (CenterMorphismProperty Z) (Z.dom p.1),
       fractionInLocalization Z p⟩

/-- Data exhibiting a localization morphism as a permitted fraction. -/
structure PairMorWitness
    (Z : Center C)
    {X Y : (CenterMorphismProperty Z).Localization}
    (f : X ⟶ Y) where
  /-- The chosen denominator and numerator representing the morphism. -/
  p : CenterSievePair Z
  eq :
    (⟨X,Y,f⟩ :
      Σ A B : (CenterMorphismProperty Z).Localization, A ⟶ B)
      =
    ⟨objEquiv (CenterMorphismProperty Z) (p.2.1),
     objEquiv (CenterMorphismProperty Z) (Z.dom p.1),
     fractionInLocalization Z p⟩

/-- The localization morphisms represented by single permitted fractions. -/
def FractionMorphismProperty :
       MorphismProperty (CenterMorphismProperty Z).Localization  :=
          fun X Y f => IsPairMor Z ⟨X, Y, f⟩

/-- Data exhibiting a localization morphism as the image of a base morphism. -/
structure OriginalWitness
    (Z : Center C)
    {X Y : (CenterMorphismProperty Z).Localization}
    (f : X ⟶ Y) where
  /-- The base morphism whose localization image is the given morphism. -/
  g :
    (objEquiv (CenterMorphismProperty Z)).symm X ⟶
      (objEquiv (CenterMorphismProperty Z)).symm Y
  eq :
    f =
      cast (by simp only [objEquiv_apply_symm_apply]) ((CenterMorphismProperty Z).Q.map g)

/-- A generator is either a permitted fraction or the image of a base morphism. -/
inductive GeneratorMorphismData
    (Z : Center C)
    {X Y : (CenterMorphismProperty Z).Localization}
    (f : X ⟶ Y)
    : Type (max u v)
| fraction :
    PairMorWitness Z f →
    GeneratorMorphismData Z f
| original :
    OriginalWitness Z f →
    GeneratorMorphismData Z f

end CategoryTheory.Dilatations
