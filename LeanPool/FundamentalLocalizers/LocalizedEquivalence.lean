/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# Equivalences of localized categories, and the « emballage » theorem

Let `(C, W)` and `(C', W')` be categories with classes of morphisms, and `p : C ⥤ C'`,
`φ : C' ⥤ C` functors compatible with them (`LocalizerMorphism`). If `φ ⋙ p` and `p ⋙ φ` are
joined to the identities by natural transformations, in one direction or the other, whose
components are in `W'`, resp. `W` (`LinkedBy`), then `p` and `φ` induce quasi-inverse
equivalences of the localized categories (`localizedFunctor_quasiInverse`). This does not need
the transformations to point in a given direction, unlike
`LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit` of Mathlib. The same holds after
restricting `C'` to a full subcategory through which `p` factors
(`localizedFunctor_quasiInverse_fullSubcategory`).

**The « emballage » theorem** (Grothendieck, *Les Dérivateurs*): let `P` be a full subcategory of
`C`, with the class of morphisms induced by `W`, and `Φ : C ⥤ C` a functor preserving `W`, with
values in `P`, and joined to the identity by a natural transformation with components in `W`.
Then the inclusion `P ⥤ C` induces an equivalence of the localized categories, with
quasi-inverse induced by `Φ` (`emballage`).
-/

@[expose] public section

namespace LeanPool.FundamentalLocalizers

open CategoryTheory Localization Functor

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {D : Type u₃} [Category.{v₃} D] {D' : Type u₄} [Category.{v₄} D']

/-- Two functors are joined by a natural transformation, in one direction or the other, whose
components are in `W`. -/
def LinkedBy {A : Type u₅} [Category.{v₅} A] (W : MorphismProperty C) (F G : A ⥤ C) : Prop :=
  (∃ u : F ⟶ G, ∀ X, W (u.app X)) ∨ (∃ u : G ⟶ F, ∀ X, W (u.app X))

namespace LinkedBy

variable {A : Type u₅} [Category.{v₅} A] {W : MorphismProperty C} {F G : A ⥤ C}

/-- Functors linked by `W` become isomorphic in a localization by `W`. -/
lemma iso (h : LinkedBy W F G) (L : C ⥤ D) [L.IsLocalization W] :
    Nonempty (F ⋙ L ≅ G ⋙ L) := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · have : IsIso (whiskerRight u L) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun X => Localization.inverts L W _ (hu X)
    exact ⟨asIso (whiskerRight u L)⟩
  · have : IsIso (whiskerRight u L) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun X => Localization.inverts L W _ (hu X)
    exact ⟨(asIso (whiskerRight u L)).symm⟩

/-- Precomposing linked functors with a functor gives linked functors. -/
lemma whiskerLeft {B : Type*} [Category* B] (h : LinkedBy W F G) (H : B ⥤ A) :
    LinkedBy W (H ⋙ F) (H ⋙ G) := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Or.inl ⟨Functor.whiskerLeft H u, fun X => hu (H.obj X)⟩
  · exact Or.inr ⟨Functor.whiskerLeft H u, fun X => hu (H.obj X)⟩

/-- Endofunctors of a full subcategory `P` linked by `W` after the inclusion are linked by the
class induced by `W` on `P`. -/
lemma of_fullSubcategory {P : ObjectProperty C} {F G : P.FullSubcategory ⥤ P.FullSubcategory}
    (h : LinkedBy W (F ⋙ P.ι) (G ⋙ P.ι)) : LinkedBy (W.inverseImage P.ι) F G := by
  have hF := P.fullyFaithfulι.whiskeringRight P.FullSubcategory
  rcases h with ⟨v, hv⟩ | ⟨v, hv⟩
  · refine Or.inl ⟨hF.preimage v, fun X => ?_⟩
    have := congrArg (fun t => t.app X) (hF.map_preimage (X := F) (Y := G) v)
    change W (P.ι.map _)
    simp only [whiskeringRight_obj_obj, whiskeringRight_obj_map, whiskerRight_app] at this
    rw [this]
    exact hv X
  · refine Or.inr ⟨hF.preimage v, fun X => ?_⟩
    have := congrArg (fun t => t.app X) (hF.map_preimage (X := G) (Y := F) v)
    change W (P.ι.map _)
    simp only [whiskeringRight_obj_obj, whiskeringRight_obj_map, whiskerRight_app] at this
    rw [this]
    exact hv X

end LinkedBy

variable {W : MorphismProperty C} {W' : MorphismProperty C'}

/-- Localizer morphisms `p`, `φ` with `p ⋙ φ` and `φ ⋙ p` linked to the identities induce
quasi-inverse equivalences of the localized categories. -/
theorem localizedFunctor_quasiInverse (p : LocalizerMorphism W W') (φ : LocalizerMorphism W' W)
    (hu : LinkedBy W (p.functor ⋙ φ.functor) (𝟭 C))
    (hv : LinkedBy W' (φ.functor ⋙ p.functor) (𝟭 C'))
    (L : C ⥤ D) [L.IsLocalization W] (L' : C' ⥤ D') [L'.IsLocalization W'] :
    Nonempty (p.localizedFunctor L L' ⋙ φ.localizedFunctor L' L ≅ 𝟭 D) ∧
      Nonempty (φ.localizedFunctor L' L ⋙ p.localizedFunctor L L' ≅ 𝟭 D') := by
  obtain ⟨eu⟩ := hu.iso L
  obtain ⟨ev⟩ := hv.iso L'
  let α : (p.functor ⋙ L') ⋙ φ.localizedFunctor L' L ≅ L :=
    associator _ _ _ ≪≫ isoWhiskerLeft p.functor (Lifting.iso L' W' _ _) ≪≫
      (associator _ _ _).symm ≪≫ eu ≪≫ leftUnitor L
  let β : (φ.functor ⋙ L) ⋙ p.localizedFunctor L L' ≅ L' :=
    associator _ _ _ ≪≫ isoWhiskerLeft φ.functor (Lifting.iso L W _ _) ≪≫
      (associator _ _ _).symm ≪≫ ev ≪≫ leftUnitor L'
  let e := Localization.equivalence L W L' W' (p.functor ⋙ L') (p.localizedFunctor L L')
    (φ.functor ⋙ L) (φ.localizedFunctor L' L) α β
  exact ⟨⟨e.unitIso.symm⟩, ⟨e.counitIso⟩⟩

/-- `p : C ⥤ C'` factored through a full subcategory `P` of `C'`, as a localizer morphism. -/
@[simps]
def LocalizerMorphism.toFullSubcategory (p : LocalizerMorphism W W') (P : ObjectProperty C')
    (hp : ∀ X, P (p.functor.obj X)) : LocalizerMorphism W (W'.inverseImage P.ι) where
  functor := P.lift p.functor hp
  map _ _ f hf := p.map f hf

/-- The restriction of `φ : C' ⥤ C` to a full subcategory `P` of `C'`, as a localizer
morphism. -/
@[simps]
def LocalizerMorphism.fromFullSubcategory (φ : LocalizerMorphism W' W) (P : ObjectProperty C') :
    LocalizerMorphism (W'.inverseImage P.ι) W where
  functor := P.ι ⋙ φ.functor
  map _ _ _ hf := φ.map _ hf

/-- Under the hypotheses of `localizedFunctor_quasiInverse`, for a full subcategory `P` of `C'`
containing the image of `p`, the functors `C ⥤ P` and `P ⥤ C` induced by `p` and `φ` also give
quasi-inverse equivalences of the localized categories. -/
theorem localizedFunctor_quasiInverse_fullSubcategory (p : LocalizerMorphism W W')
    (φ : LocalizerMorphism W' W) (hu : LinkedBy W (p.functor ⋙ φ.functor) (𝟭 C))
    (hv : LinkedBy W' (φ.functor ⋙ p.functor) (𝟭 C'))
    (P : ObjectProperty C') (hp : ∀ X, P (p.functor.obj X))
    (L : C ⥤ D) [L.IsLocalization W] (L' : P.FullSubcategory ⥤ D')
    [L'.IsLocalization (W'.inverseImage P.ι)] :
    Nonempty ((LocalizerMorphism.toFullSubcategory p P hp).localizedFunctor L L' ⋙
        (LocalizerMorphism.fromFullSubcategory φ P).localizedFunctor L' L ≅ 𝟭 D) ∧
      Nonempty ((LocalizerMorphism.fromFullSubcategory φ P).localizedFunctor L' L ⋙
        (LocalizerMorphism.toFullSubcategory p P hp).localizedFunctor L L' ≅ 𝟭 D') :=
  localizedFunctor_quasiInverse (LocalizerMorphism.toFullSubcategory p P hp)
    (LocalizerMorphism.fromFullSubcategory φ P) hu
    (LinkedBy.of_fullSubcategory (hv.whiskerLeft P.ι)) L L'

/-- The inclusion of a full subcategory `P` of `C`, as a localizer morphism for the class induced
by `W` on `P`. -/
@[simps]
def LocalizerMorphism.fullSubcategoryInclusion (W : MorphismProperty C) (P : ObjectProperty C) :
    LocalizerMorphism (W.inverseImage P.ι) W where
  functor := P.ι
  map _ _ _ hf := hf

/-- A functor `Φ : C ⥤ C` preserving `W`, with values in a full subcategory `P`, as a localizer
morphism `C ⥤ P`. -/
@[simps]
def LocalizerMorphism.liftToFullSubcategory {W : MorphismProperty C} (P : ObjectProperty C)
    (Φ : C ⥤ C) (hΦ : ∀ X, P (Φ.obj X)) (hΦW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (Φ.map f)) :
    LocalizerMorphism W (W.inverseImage P.ι) where
  functor := P.lift Φ hΦ
  map _ _ f hf := hΦW f hf

/-- **The « emballage » theorem.** Let `P` be a full subcategory of `C`, with the class of
morphisms induced by `W`, and `Φ : C ⥤ C` a functor preserving `W`, with values in `P`, and
joined to the identity by a natural transformation with components in `W`. Then the inclusion
`P ⥤ C` induces an equivalence of the localized categories, with quasi-inverse induced by
`Φ`. -/
theorem emballage {W : MorphismProperty C} (P : ObjectProperty C) (Φ : C ⥤ C)
    (hΦ : ∀ X, P (Φ.obj X)) (hΦW : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (Φ.map f))
    (h : LinkedBy W Φ (𝟭 C)) (L : C ⥤ D) [L.IsLocalization W]
    (L' : P.FullSubcategory ⥤ D') [L'.IsLocalization (W.inverseImage P.ι)] :
    Nonempty ((LocalizerMorphism.fullSubcategoryInclusion W P).localizedFunctor L' L ⋙
        (LocalizerMorphism.liftToFullSubcategory P Φ hΦ hΦW).localizedFunctor L L' ≅ 𝟭 D') ∧
      Nonempty ((LocalizerMorphism.liftToFullSubcategory P Φ hΦ hΦW).localizedFunctor L L' ⋙
        (LocalizerMorphism.fullSubcategoryInclusion W P).localizedFunctor L' L ≅ 𝟭 D) :=
  localizedFunctor_quasiInverse (LocalizerMorphism.fullSubcategoryInclusion W P)
    (LocalizerMorphism.liftToFullSubcategory P Φ hΦ hΦW)
    (LinkedBy.of_fullSubcategory (h.whiskerLeft P.ι)) h L' L

end LeanPool.FundamentalLocalizers
