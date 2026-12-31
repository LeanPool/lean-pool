/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ManySortedBirkhoff.Models
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.PreservesLimit
public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type

/-!
# The categories of models and the Birkhoff classes are monadic

Let `R` be a small category with finite products and with sorts `b i`, `i ∈ I`.

* `baseValues_monadic`: the functor `M ↦ (M(b i))_i` from the category of models of `R` to `Set^I`
  has a left adjoint and is monadic.
* `birkhoff_monadic`: the same holds for its restriction to a class of models stable under products,
  submodels and quotients.

The models of `R` form a reflective subcategory of the category of functors `R ⥤ Set`, by a theorem
of Mathlib on the objects orthogonal to a small set of arrows of a locally presentable category; the
monadicity is proved by Beck's theorem, which is in Mathlib.
-/

@[expose] public section

universe w v v₁ u u₁

open CategoryTheory Limits Opposite Functor

namespace LeanPool.ManySortedBirkhoff

noncomputable section

/-! ## Objects orthogonal to a small set of arrows -/

section Orthogonal

variable {E : Type u₁} [Category.{v₁} E] [IsLocallyPresentable.{u} E] (W : MorphismProperty E)
  [MorphismProperty.IsSmall.{u} W]

/-- The sources and the targets of a small set of arrows of a locally presentable category are all
`κ`-presentable, for a `κ` such that the category is locally `κ`-presentable. -/
theorem exists_isCardinalPresentable_of_isSmall : ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
    IsCardinalLocallyPresentable E κ ∧ ∀ ⦃X Y : E⦄ (f : X ⟶ Y), W f →
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ := by
  let g : W.toSet ⊕ W.toSet → E := Sum.elim (fun f => f.val.left) (fun f => f.val.right)
  let P : ObjectProperty E := ObjectProperty.ofObj g
  obtain ⟨κ₁, _, h₁⟩ := IsLocallyPresentable.exists_cardinal.{u} E
  obtain ⟨κ₂, _, h₂⟩ := P.le_isCardinalPresentable.{u}
  have key (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : κ₂ ≤ κ) ⦃X Y : E⦄ (f : X ⟶ Y) (hf : W f) :
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ :=
    ⟨isCardinalPresentable_monotone E hκ _ (h₂ _ (ObjectProperty.ofObj_apply g
      (Sum.inl ⟨Arrow.mk f, hf⟩))), isCardinalPresentable_monotone E hκ _ (h₂ _
      (ObjectProperty.ofObj_apply g (Sum.inr ⟨Arrow.mk f, hf⟩)))⟩
  rcases le_total κ₁ κ₂ with h | h
  · exact ⟨κ₂, inferInstance, .of_le E h, key κ₂ le_rfl⟩
  · exact ⟨κ₁, inferInstance, h₁, key κ₁ h⟩

/-- In a locally presentable category, the objects orthogonal to a small set of arrows form a
reflective subcategory. -/
theorem isRightAdjoint_ι_isLocal_of_isSmall : W.isLocal.ι.IsRightAdjoint := by
  obtain ⟨κ, _, _, h⟩ := exists_isCardinalPresentable_of_isSmall W
  exact MorphismProperty.isRightAdjoint_ι_isLocal W κ h

end Orthogonal

/-! ## Functors which preserve limits of given shapes -/

section Models

variable {C : Type u} [SmallCategory C] {α : Type u} (K : α → Type u) [∀ a, SmallCategory (K a)]

/-- The presheaves on `C` which transform the colimits of the shapes `K a` which exist in `C` into
limits. They are the functors on `Cᵒᵖ` which commute with the limits of the shapes
`(K a)ᵒᵖ`. -/
def modelProperty : ObjectProperty (Cᵒᵖ ⥤ Type u) :=
  fun P => ∀ a, PreservesLimitsOfShape (K a)ᵒᵖ P

/-- The arrows `colim Hom(-, F(k)) ⟶ Hom(-, colim F(k))`. -/
def modelArrows : MorphismProperty (Cᵒᵖ ⥤ Type u) :=
  ⨆ (x : Σ a, (K a)ᵒᵖ ⥤ Cᵒᵖ), MorphismProperty.ofHoms (Presheaf.preservesLimitHomFamily.{u} x.snd)

theorem modelProperty_eq_isLocal :
    modelProperty (C := C) K = (modelArrows (C := C) K).isLocal := by
  ext P
  have h (a : α) : PreservesLimitsOfShape (K a)ᵒᵖ P ↔ (⨆ (F : (K a)ᵒᵖ ⥤ Cᵒᵖ),
      MorphismProperty.ofHoms (Presheaf.preservesLimitHomFamily.{u} F)).isLocal P := by
    rw [← Presheaf.preservesLimitsOfShape_eq_isLocal]
  change (∀ a, _) ↔ _
  simp only [h, modelArrows, MorphismProperty.isLocal_iSup, iInf_apply, iInf_Prop_eq,
    Sigma.forall]

instance : MorphismProperty.IsSmall.{u} (modelArrows (C := C) K) := by
  dsimp only [modelArrows]
  infer_instance

instance : (modelProperty (C := C) K).ι.IsRightAdjoint := by
  have := isRightAdjoint_ι_isLocal_of_isSmall (modelArrows (C := C) K)
  rwa [← modelProperty_eq_isLocal] at this

instance : (modelProperty (C := C) K).IsClosedUnderIsomorphisms where
  of_iso e h a := by
    have := h a
    exact preservesLimitsOfShape_of_natIso e

end Models

/-! ## The category of models -/

section Reflective

variable (R : Type u) [SmallCategory R]

/-- The category of the models in sets of the theory `R`. -/
abbrev ModelCat := (IsModel (R := R) : ObjectProperty (R ⥤ Type u)).FullSubcategory

/-- The finite discrete categories. -/
abbrev finShape (n : ULift.{u} ℕ) : Type u := Discrete (ULift.{u} (Fin n.down))

/-- The shape `(Discrete (Fin n))ᵒᵖ` is `Discrete (Fin n)`. -/
def finShapeEquiv (n : ULift.{u} ℕ) : (finShape n)ᵒᵖ ≌ Discrete (Fin n.down) :=
  (Discrete.opposite _).trans (Discrete.equivalence Equiv.ulift)

/-- The equivalence `Hom(R, Set) ≃ Hom(Rᵒᵖᵒᵖ, Set)`. -/
abbrev opOpFunctors : (R ⥤ Type u) ≌ (Rᵒᵖᵒᵖ ⥤ Type u) := (opOpEquivalence R).symm.congrLeft

/-- The models of `R`, seen as presheaves on `Rᵒᵖ`. -/
theorem isModel_eq : (modelProperty (C := Rᵒᵖ) finShape.{u}).inverseImage (opOpFunctors R).functor =
    (IsModel (R := R) : ObjectProperty (R ⥤ Type u)) := by
  ext M
  constructor
  · intro h
    refine ⟨fun n => ?_⟩
    have : PreservesLimitsOfShape (finShape.{u} ⟨n⟩)ᵒᵖ (unopUnop R ⋙ M) := h ⟨n⟩
    have : PreservesLimitsOfShape (Discrete (Fin n)) (unopUnop R ⋙ M) :=
      preservesLimitsOfShape_of_equiv (finShapeEquiv ⟨n⟩) _
    exact preservesLimitsOfShape_of_natIso (F := opOp R ⋙ unopUnop R ⋙ M)
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
  · intro h n
    have : PreservesFiniteProducts M := h
    have : PreservesLimitsOfShape (finShape n)ᵒᵖ M :=
      preservesLimitsOfShape_of_equiv (finShapeEquiv n).symm _
    exact comp_preservesLimitsOfShape (unopUnop R) M

/-- The category of models is reflective in the category of functors `R ⥤ Set`. -/
instance isRightAdjoint_ι_isModel :
    (IsModel (R := R) : ObjectProperty (R ⥤ Type u)).ι.IsRightAdjoint := by
  let e := (opOpFunctors R).congrFullSubcategory (isModel_eq R)
  have : (e.functor ⋙ (modelProperty (C := Rᵒᵖ) finShape.{u}).ι ⋙
      (opOpFunctors R).inverse).IsRightAdjoint := inferInstance
  exact isRightAdjoint_of_iso
    (F := e.functor ⋙ (modelProperty (C := Rᵒᵖ) finShape.{u}).ι ⋙ (opOpFunctors R).inverse)
    (isoWhiskerLeft IsModel.ι (opOpFunctors R).unitIso.symm)

end Reflective

/-! ## The values at the sorts -/

section Monadic

variable {R : Type u} [SmallCategory R] {I : Type u} (b : I → R)

/-- The functor `S ⥤ Set^I`, `M ↦ (M(b_i))_i`. -/
abbrev baseValues : ModelCat R ⥤ Discrete I ⥤ Type u :=
  IsModel.ι ⋙ (whiskeringLeft (Discrete I) R (Type u)).obj (Discrete.functor b)

variable {b}

theorem baseValues_reflectsIsomorphisms (hb : IsBase b) :
    (baseValues b).ReflectsIsomorphisms := by
  refine ⟨fun {M N} φ hφ => ?_⟩
  have h (i : I) : Function.Bijective (φ.hom.app (b i)) := by
    have : IsIso (((baseValues b).map φ).app ⟨i⟩) := inferInstance
    exact (isIso_iff_bijective _).1 this
  have h' (r : R) : IsIso (φ.hom.app r) := by
    obtain ⟨n, a, p, ⟨hp⟩⟩ := hb r
    refine (isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun y => ?_⟩
    · refine M.property.ext_elem hp (fun k => (h _).1 ?_)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]
    · choose z hz using fun k => (h (a k)).2 (N.obj.map (p k) y)
      obtain ⟨x, hx⟩ := M.property.exists_elem hp z
      refine ⟨x, N.property.ext_elem hp (fun k => ?_)⟩
      rw [← NatTrans.naturality_apply, hx, hz]
  have : IsIso φ.hom := NatIso.isIso_of_isIso_app _
  exact (ObjectProperty.isIso_hom_iff φ).1 this

section Split

variable (hb : IsBase b) {M N : R ⥤ Type u} (hM : IsModel M) (hN : IsModel N) (f g : M ⟶ N)
  (Z : I → Type u) (e : ∀ i, N.obj (b i) → Z i) (s : ∀ i, Z i → N.obj (b i))
  (t : ∀ i, N.obj (b i) → M.obj (b i))
  (hfg : ∀ i x, e i (f.app _ x) = e i (g.app _ x))
  (hg : ∀ i y, g.app _ (t i y) = y) (hf : ∀ i y, f.app _ (t i y) = s i (e i y))

include hb hM hN hfg hg hf in
/-- The splittings at the base objects define, for every object `r`, a map `T : N(r) → M(r)` such
that `g T = 1` and `f T f = f T g`. -/
theorem exists_splitting (r : R) : ∃ T : N.obj r → M.obj r, (∀ y, g.app r (T y) = y) ∧
    ∀ x, f.app r (T (f.app r x)) = f.app r (T (g.app r x)) := by
  obtain ⟨n, a, p, ⟨hp⟩⟩ := hb r
  choose T hT using fun y => hM.exists_elem hp (fun k => t (a k) (N.map (p k) y))
  refine ⟨T, fun y => hN.ext_elem hp (fun k => ?_), fun x => hN.ext_elem hp (fun k => ?_)⟩
  · rw [← NatTrans.naturality_apply, hT, hg]
  · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hT, hT, hf, hf,
      ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hfg]

include hb hM hN hfg hg hf in
/-- The coequalizer, computed argumentwise, is a model. -/
theorem isModel_coequalizer [HasFiniteProducts R] {Q : R ⥤ Type u} (π : N ⟶ Q)
    (w : f ≫ π = g ≫ π) (hQ : IsColimit (Cofork.ofπ π w)) : IsModel Q := by
  have hw (r : R) (x : M.obj r) : π.app r (f.app r x) = π.app r (g.app r x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w r) x
  have hr (r : R) : IsColimit (Cofork.ofπ (f := f.app r) (g := g.app r) (π.app r)
      (NatTrans.congr_app w r)) :=
    isColimitCoforkMapOfIsColimit ((evaluation R (Type u)).obj r) w hQ
  have hsurj (r : R) : Function.Surjective (π.app r) :=
    (epi_iff_surjective _).1 (Cofork.IsColimit.epi (hr r))
  choose T hT₁ hT₂ using exists_splitting hb hM hN f g Z e s t hfg hg hf
  -- `f T` factors through `Q`
  have hd (r : R) (y y' : N.obj r) (h : π.app r y = π.app r y') :
      f.app r (T r y) = f.app r (T r y') := by
    let d := (Cofork.IsColimit.desc' (hr r) (↾fun y => f.app r (T r y)) (by
      ext x
      exact hT₂ r x))
    have hd' (y) : d.val (π.app r y) = f.app r (T r y) := ConcreteCategory.congr_hom d.property y
    rw [← hd', ← hd', h]
  refine isModel_of_bijective (fun n X y => ?_) (fun n X q q' h => ?_)
  · choose y' hy' using fun i => hsurj _ (y i)
    obtain ⟨z, hz⟩ := hN.exists_elem (productIsProduct X) y'
    refine ⟨π.app _ z, fun i => ?_⟩
    rw [← NatTrans.naturality_apply, hz, hy']
  · obtain ⟨y, rfl⟩ := hsurj _ q
    obtain ⟨y', rfl⟩ := hsurj _ q'
    obtain ⟨m, hm⟩ := hM.exists_elem (productIsProduct X) (fun i => T _ (N.map (Pi.π X i) y))
    obtain ⟨m', hm'⟩ := hM.exists_elem (productIsProduct X)
      (fun i => T _ (N.map (Pi.π X i) y'))
    have h₁ : g.app _ m = y := hN.ext_elem (productIsProduct X) (fun i => by
      rw [← NatTrans.naturality_apply, hm, hT₁])
    have h₂ : g.app _ m' = y' := hN.ext_elem (productIsProduct X) (fun i => by
      rw [← NatTrans.naturality_apply, hm', hT₁])
    have h₃ : f.app _ m = f.app _ m' := hN.ext_elem (productIsProduct X) (fun i => by
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hm, hm']
      refine hd _ _ _ ?_
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h])
    rw [← h₁, ← h₂, ← hw, ← hw, h₃]

end Split

/-- Let `S` be the category of the models in sets of a small category `R` with finite products, with
sorts `b i`, `i ∈ I`. The functor `S ⥤ Set^I`, `M ↦ (M(b i))_i`, has a left adjoint and is
monadic. -/
theorem baseValues_monadic [HasFiniteProducts R] (hb : IsBase b) :
    (baseValues b).IsRightAdjoint ∧ Nonempty (MonadicRightAdjoint (baseValues b)) := by
  have : ((whiskeringLeft (Discrete I) R (Type u)).obj (Discrete.functor b)).IsRightAdjoint :=
    ⟨_, ⟨(Discrete.functor b).lanAdjunction (Type u)⟩⟩
  have hadj : (baseValues b).IsRightAdjoint := isRightAdjoint_comp
  have := baseValues_reflectsIsomorphisms hb
  have key {M N : ModelCat R} (f g : M ⟶ N) [(baseValues b).IsSplitPair f g] :
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) (baseValues b) := by
    have hs : HasSplitCoequalizer ((baseValues b).map f) ((baseValues b).map g) := inferInstance
    obtain ⟨Z, e, ⟨σ⟩⟩ := hs.splittable
    let π := coequalizer.π f.hom g.hom
    have w := coequalizer.condition f.hom g.hom
    have hQ := isModel_coequalizer hb M.property N.property f.hom g.hom (fun i => Z.obj ⟨i⟩)
      (fun i => e.app ⟨i⟩) (fun i => σ.rightSection.app ⟨i⟩) (fun i => σ.leftSection.app ⟨i⟩)
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.condition ⟨i⟩))
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.leftSection_bottom ⟨i⟩))
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.leftSection_top ⟨i⟩))
      π w (coequalizerIsCoequalizer _ _)
    let Q : ModelCat R := ⟨coequalizer f.hom g.hom, hQ⟩
    let π' : N ⟶ Q := ObjectProperty.homMk π
    have w' : f ≫ π' = g ≫ π' := ObjectProperty.hom_ext _ w
    let c : Cofork f g := Cofork.ofπ π' w'
    have hc : IsColimit (IsModel.ι.mapCocone c) :=
      (isColimitMapCoconeCoforkEquiv IsModel.ι w').symm (coequalizerIsCoequalizer _ _)
    have hc' : IsColimit c := isColimitOfReflects IsModel.ι hc
    have : PreservesColimit (parallelPair f g) IsModel.ι :=
      preservesColimit_of_preserves_colimit_cocone hc' hc
    exact ⟨⟨_, hc'⟩, inferInstance⟩
  have h₁ : Monad.HasCoequalizerOfIsSplitPair (baseValues b) := ⟨fun f g _ => (key f g).1⟩
  have h₂ : Monad.PreservesColimitOfIsSplitPair (baseValues b) := ⟨fun f g _ => (key f g).2⟩
  exact ⟨hadj, ⟨Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (Adjunction.ofIsRightAdjoint (baseValues b))⟩⟩

end Monadic

section Birkhoff

variable {R : Type u} [SmallCategory R] {I : Type u} {b : I → R} {P : ObjectProperty (R ⥤ Type u)}

/-- A class `P` of models of `R` stable under products, submodels and quotients is a reflective full
subcategory of the category of models, and the functor from `P` to `Set^I`, `M ↦ (M(b i))_i`, is
monadic. -/
theorem birkhoff_monadic [HasFiniteProducts R] (hP : IsBirkhoffClass P) (hb : IsBase b) :
    (ObjectProperty.ιOfLE hP.isModel).IsRightAdjoint ∧
      Nonempty (MonadicRightAdjoint (ObjectProperty.ιOfLE hP.isModel ⋙ baseValues b)) := by
  have h₀ := isRightAdjoint_of_isStableClass hP.toIsStableClass
  have := (baseValues_monadic hb).1
  let U : P.FullSubcategory ⥤ Discrete I ⥤ Type u :=
    ObjectProperty.ιOfLE hP.isModel ⋙ baseValues b
  have hadj : U.IsRightAdjoint := isRightAdjoint_comp
  have := baseValues_reflectsIsomorphisms hb
  have : U.ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _
  have key {M N : P.FullSubcategory} (f g : M ⟶ N) [U.IsSplitPair f g] :
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) U := by
    have hs : HasSplitCoequalizer (U.map f) (U.map g) := inferInstance
    obtain ⟨Z, e, ⟨σ⟩⟩ := hs.splittable
    let π := coequalizer.π f.hom g.hom
    have w := coequalizer.condition f.hom g.hom
    have hQ := isModel_coequalizer hb (hP.isModel _ M.property) (hP.isModel _ N.property)
      f.hom g.hom (fun i => Z.obj ⟨i⟩)
      (fun i => e.app ⟨i⟩) (fun i => σ.rightSection.app ⟨i⟩) (fun i => σ.leftSection.app ⟨i⟩)
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.condition ⟨i⟩))
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.leftSection_bottom ⟨i⟩))
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.leftSection_top ⟨i⟩))
      π w (coequalizerIsCoequalizer _ _)
    have hQ' : P (coequalizer f.hom g.hom) := hP.quot π hQ N.property (fun r =>
      (epi_iff_surjective _).1 inferInstance)
    let Q : P.FullSubcategory := ⟨coequalizer f.hom g.hom, hQ'⟩
    let π' : N ⟶ Q := ObjectProperty.homMk π
    have w' : f ≫ π' = g ≫ π' := ObjectProperty.hom_ext _ w
    let c : Cofork f g := Cofork.ofπ π' w'
    have hc : IsColimit (P.ι.mapCocone c) :=
      (isColimitMapCoconeCoforkEquiv P.ι w').symm (coequalizerIsCoequalizer _ _)
    have hc' : IsColimit c := isColimitOfReflects P.ι hc
    have : PreservesColimit (parallelPair f g) P.ι :=
      preservesColimit_of_preserves_colimit_cocone hc' hc
    exact ⟨⟨_, hc'⟩, inferInstanceAs (PreservesColimit (parallelPair f g)
      (P.ι ⋙ (whiskeringLeft (Discrete I) R (Type u)).obj (Discrete.functor b)))⟩
  have h₁ : Monad.HasCoequalizerOfIsSplitPair U := ⟨fun f g _ => (key f g).1⟩
  have h₂ : Monad.PreservesColimitOfIsSplitPair U := ⟨fun f g _ => (key f g).2⟩
  exact ⟨h₀, ⟨Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (Adjunction.ofIsRightAdjoint U)⟩⟩

end Birkhoff

end

end LeanPool.ManySortedBirkhoff
