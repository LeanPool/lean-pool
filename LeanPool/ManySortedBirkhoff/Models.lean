/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum

/-!
# Models of an algebraic theory, and their equations

An algebraic theory is a small category `R` with finite products. Its models are the functors
`R ⥤ Type u` which commute with finite products (`IsModel`). The theory is many-sorted, with set of
sorts `I`, if it is given with base objects `b i`, for `i ∈ I`, such that every object of `R` is a
finite product of base objects (`IsBase`). An equation is a pair of arrows `f, g : r ⟶ s` of `R`; it
is satisfied by the models `M` such that `M(f) = M(g)`.

* `reflection_of_isStableClass`: a class of models stable under products and submodels is
  reflective, the reflection of `M` being its largest quotient in the class.
* `quotient_models_isEquivalence`: a class of models defined by equations is the category of
  models of a quotient `R ⥤ R'`, bijective on objects and surjective on arrows.
-/

@[expose] public section

universe w v u u₁

open CategoryTheory Limits Opposite Functor

namespace LeanPool.ManySortedBirkhoff

noncomputable section

/-! ## Models of a theory defined by finite products -/

section Models

variable {R : Type u₁} [Category.{v} R]

/-- The models in sets of the theory `R`: the functors commuting with finite products. -/
def IsModel : ObjectProperty (R ⥤ Type u) := fun M => PreservesFiniteProducts M

variable {ι : Type w} {X : ι → R} {r : R} {p : ∀ i, r ⟶ X i}

theorem IsModel.exists_elem [Finite ι] {M : R ⥤ Type u} (hM : IsModel M)
    (hr : IsLimit (Fan.mk r p)) (y : ∀ i, M.obj (X i)) :
    ∃ a : M.obj r, ∀ i, M.map (p i) a = y i := by
  have : PreservesFiniteProducts M := hM
  have h := isLimitFanMkObjOfIsLimit M X p hr
  let s : (Discrete.functor (fun i => M.obj (X i))).sections :=
    ⟨fun i => y i.as, by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩; rfl⟩
  exact ⟨(Types.isLimitEquivSections h).symm s, fun i =>
    Types.isLimitEquivSections_symm_apply h s ⟨i⟩⟩

theorem IsModel.ext_elem [Finite ι] {M : R ⥤ Type u} (hM : IsModel M)
    (hr : IsLimit (Fan.mk r p)) {a b : M.obj r} (h : ∀ i, M.map (p i) a = M.map (p i) b) :
    a = b := by
  have : PreservesFiniteProducts M := hM
  have h' := isLimitFanMkObjOfIsLimit M X p hr
  apply (Types.isLimitEquivSections h').injective
  refine Subtype.ext (funext ?_)
  rintro ⟨i⟩
  exact h i

/-- A functor `R ⥤ Set` is a model if it transforms the products of finite families into
products. -/
theorem isModel_of_bijective [HasFiniteProducts R] {M : R ⥤ Type u}
    (h₁ : ∀ (n : ℕ) (X : Fin n → R) (y : ∀ i, M.obj (X i)),
      ∃ a : M.obj (∏ᶜ X), ∀ i, M.map (Pi.π X i) a = y i)
    (h₂ : ∀ (n : ℕ) (X : Fin n → R) (a b : M.obj (∏ᶜ X)),
      (∀ i, M.map (Pi.π X i) a = M.map (Pi.π X i) b) → a = b) : IsModel M := by
  refine ⟨fun n => ⟨fun {K} => ?_⟩⟩
  have (X : Fin n → R) : PreservesLimit (Discrete.functor X) M := by
    refine preservesLimit_of_preserves_limit_cone (productIsProduct X)
      ((isLimitMapConeFanMkEquiv M X (Pi.π X)).symm ?_)
    refine ((Types.isLimit_iff_bijective_sectionOfCone _).2 ⟨fun a b hab => ?_, fun s => ?_⟩).some
    · exact h₂ n X a b (fun i => congrFun (congrArg Subtype.val hab) ⟨i⟩)
    · obtain ⟨a, ha⟩ := h₁ n X (fun i => s.val ⟨i⟩)
      exact ⟨a, Subtype.ext (funext fun i => ha i.as)⟩
  exact preservesLimit_of_iso_diagram M Discrete.natIsoFunctor.symm

/-- The product of a family of functors, computed argumentwise. -/
@[simps]
def piFunctor {J : Type u} (N : J → R ⥤ Type u) : R ⥤ Type u where
  obj r := ∀ j, (N j).obj r
  map f := ↾fun y j => (N j).map f (y j)

/-- The projections of the product. -/
def piFunctorProj {J : Type u} (N : J → R ⥤ Type u) (j : J) : piFunctor N ⟶ N j where
  app r := ↾fun y => y j

/-- `piFunctor N` is the product of the `N j`. -/
def piFunctorIsLimit {J : Type u} (N : J → R ⥤ Type u) :
    IsLimit (Fan.mk (piFunctor N) (piFunctorProj N)) :=
  Fan.IsLimit.mk _
    (fun s => { app := fun r => ↾fun z j => (s.proj j).app r z
                naturality := fun r r' f => by
                  ext z
                  funext j
                  exact ConcreteCategory.congr_hom ((s.proj j).naturality f) z })
    (fun s j => rfl)
    (fun s m hm => by
      ext r z
      funext j
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm j) r) z)

/-- The image of a natural transformation. -/
@[simps]
def imageFunctor {M N : R ⥤ Type u} (φ : M ⟶ N) : R ⥤ Type u where
  obj r := Set.range (φ.app r)
  map {r s} f := ↾fun y => ⟨N.map f y.val, by
    obtain ⟨a, ha⟩ := y.property
    exact ⟨M.map f a, by rw [← ha]; exact NatTrans.naturality_apply φ f a⟩⟩

/-- The surjection of `M` onto the image. -/
def toImageFunctor {M N : R ⥤ Type u} (φ : M ⟶ N) : M ⟶ imageFunctor φ where
  app r := ↾fun a => ⟨φ.app r a, a, rfl⟩
  naturality r s f := by
    ext a
    refine Subtype.ext ?_
    exact NatTrans.naturality_apply φ f a

/-- The inclusion of the image. -/
def imageFunctorι {M N : R ⥤ Type u} (φ : M ⟶ N) : imageFunctor φ ⟶ N where
  app r := ↾fun a => a.val

theorem isModel_imageFunctor [HasFiniteProducts R] {M N : R ⥤ Type u} (φ : M ⟶ N)
    (hM : IsModel M) (hN : IsModel N) : IsModel (imageFunctor φ) := by
  refine isModel_of_bijective (fun n X y => ?_) (fun n X a b h => ?_)
  · choose z hz using fun i => (y i).property
    obtain ⟨a, ha⟩ := hM.exists_elem (productIsProduct X) z
    refine ⟨⟨φ.app _ a, a, rfl⟩, fun i => Subtype.ext ?_⟩
    refine (NatTrans.naturality_apply φ (Pi.π X i) a).symm.trans ?_
    exact (congrArg _ (ha i)).trans (hz i)
  · exact Subtype.ext (hN.ext_elem (productIsProduct X) (fun i => congrArg Subtype.val (h i)))

/-- Every object of the theory `R` is a finite product of base objects `b i`: the objects `b i`, for
`i ∈ I`, are the sorts of `R`. -/
def IsBase {R : Type u₁} [Category.{v} R] {I : Type w} (b : I → R) : Prop :=
  ∀ r : R, ∃ (n : ℕ) (a : Fin n → I) (p : ∀ k, r ⟶ b (a k)), Nonempty (IsLimit (Fan.mk r p))

end Models

/-! ## Classes of models stable under products and submodels -/

section Classes

variable {R : Type u} [SmallCategory R] [HasFiniteProducts R] (P : ObjectProperty (R ⥤ Type u))

/-- `P` is a class of models of `R` stable under small products and under submodels (in
particular, under isomorphisms). -/
structure IsStableClass : Prop where
  isModel : P ≤ IsModel
  pi : ∀ {J : Type u} (N : J → R ⥤ Type u), (∀ j, P (N j)) → P (piFunctor N)
  sub : ∀ {M N : R ⥤ Type u} (φ : M ⟶ N), IsModel M → P N →
    (∀ r, Function.Injective (φ.app r)) → P M

/-- `P` is a class of models of `R` stable under small products, submodels and quotients. -/
structure IsBirkhoffClass : Prop extends IsStableClass P where
  quot : ∀ {M N : R ⥤ Type u} (φ : M ⟶ N), IsModel N → P M →
    (∀ r, Function.Surjective (φ.app r)) → P N

variable {P}

/-- Let `P` be a class of models of a theory defined by finite
products, stable under products and submodels. Every model `M` has a largest quotient `Q` in `P`,
which is its reflection in `P`: the arrows from `M` to an object of `P` factor uniquely
through `Q`. -/
theorem reflection_of_isStableClass (hP : IsStableClass P) (M : R ⥤ Type u) (hM : IsModel M) :
    ∃ (Q : R ⥤ Type u) (π : M ⟶ Q), P Q ∧ (∀ r, Function.Surjective (π.app r)) ∧
      ∀ (N : R ⥤ Type u) (φ : M ⟶ N), P N → ∃! ψ : Q ⟶ N, π ≫ ψ = φ := by
  let J : Type u := {t : Σ r : R, M.obj r × M.obj r //
    ∃ (N : R ⥤ Type u) (φ : M ⟶ N), P N ∧ φ.app t.1 t.2.1 ≠ φ.app t.1 t.2.2}
  choose N φ hN hφ using fun t : J => t.property
  let Φ : M ⟶ piFunctor N :=
    { app := fun r => ↾fun a t => (φ t).app r a
      naturality := fun r s f => by
        ext a
        funext t
        exact NatTrans.naturality_apply (φ t) f a }
  have hQ : P (imageFunctor Φ) := hP.sub (imageFunctorι Φ)
    (isModel_imageFunctor Φ hM (hP.isModel _ (hP.pi N hN))) (hP.pi N hN)
    (fun r => Subtype.val_injective)
  have hsurj (r : R) : Function.Surjective ((toImageFunctor Φ).app r) := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  refine ⟨imageFunctor Φ, toImageFunctor Φ, hQ, hsurj, fun N' ψ hN' => ?_⟩
  have key (r : R) (a b : M.obj r) (h : Φ.app r a = Φ.app r b) : ψ.app r a = ψ.app r b := by
    by_contra hne
    exact hφ ⟨⟨r, a, b⟩, N', ψ, hN', hne⟩ (congrFun h _)
  have hc (r : R) (a : M.obj r) :
      ψ.app r (((toImageFunctor Φ).app r a).property.choose) = ψ.app r a :=
    key r _ _ ((toImageFunctor Φ).app r a).property.choose_spec
  refine ⟨{ app := fun r => ↾fun y => ψ.app r y.property.choose
            naturality := fun r s f => ?_ }, ?_, fun χ hχ => ?_⟩
  · ext y
    obtain ⟨a, rfl⟩ := hsurj r y
    refine Eq.trans ?_ (congrArg (N'.map f) (hc r a)).symm
    refine Eq.trans ?_ (NatTrans.naturality_apply ψ f a)
    have := NatTrans.naturality_apply (toImageFunctor Φ) f a
    exact (congrArg (fun z : (imageFunctor Φ).obj s => ψ.app s z.property.choose) this.symm).trans
      (hc s _)
  · ext r a
    exact hc r a
  · ext r y
    obtain ⟨a, rfl⟩ := hsurj r y
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hχ r) a).trans (hc r a).symm

/-- If `P` is stable under products and submodels, the inclusion of the full subcategory `P` in the
category of models has a left adjoint. -/
theorem isRightAdjoint_of_isStableClass (hP : IsStableClass P) :
    (ObjectProperty.ιOfLE hP.isModel).IsRightAdjoint := by
  have (M : (IsModel (R := R)).FullSubcategory) :
      HasInitial (StructuredArrow M (ObjectProperty.ιOfLE hP.isModel)) := by
    obtain ⟨Q, π, hQ, _, h⟩ := reflection_of_isStableClass hP M.obj M.property
    let X : StructuredArrow M (ObjectProperty.ιOfLE hP.isModel) :=
      StructuredArrow.mk (Y := (⟨Q, hQ⟩ : P.FullSubcategory)) (ObjectProperty.homMk π)
    refine IsInitial.hasInitial (X := X) (IsInitial.ofUniqueHom (fun Y => ?_) (fun Y m => ?_))
    · let hY := h Y.right.obj Y.hom.hom Y.right.property
      exact StructuredArrow.homMk (ObjectProperty.homMk hY.choose)
        (ObjectProperty.hom_ext _ hY.choose_spec.1)
    · let hY := h Y.right.obj Y.hom.hom Y.right.property
      refine StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ ?_)
      exact hY.choose_spec.2 _ (congrArg (fun t => t.hom) (StructuredArrow.w m))
  exact isRightAdjointOfStructuredArrowInitials _

/-! ## Equations -/

variable (P) in
/-- The pair `(f, g)` is an equation satisfied by the members of `P`. -/
def IsEquation : HomRel R := fun _ _ f g => ∀ N, P N → N.map f = N.map g

/-! ## The quotient theory -/

instance : Congruence (IsEquation P) where
  equivalence :=
    { refl := fun _ _ _ => rfl
      symm := fun h N hN => (h N hN).symm
      trans := fun h h' N hN => (h N hN).trans (h' N hN) }
  comp_left f _ _ h N hN := by rw [N.map_comp, N.map_comp, h N hN]
  comp_right g h N hN := by rw [N.map_comp, N.map_comp, h N hN]

variable (P) in
/-- The theory `R'` obtained from `R` by equalizing the pairs of arrows which are equations of
`P`. -/
abbrev QuotientTheory : Type u := Quotient (IsEquation P)

omit [HasFiniteProducts R] in
/-- `R ⥤ R'` commutes with finite products. -/
theorem quotientTheory_isLimit (hP : P ≤ IsModel) {ι : Type w} [Finite ι] {X : ι → R} {r : R}
    {p : ∀ i, r ⟶ X i} (hr : IsLimit (Fan.mk r p)) :
    Nonempty (IsLimit (Fan.mk ((Quotient.functor (IsEquation P)).obj r)
      (fun i => (Quotient.functor (IsEquation P)).map (p i)))) := by
  let π := Quotient.functor (IsEquation P)
  have hex (s : Fan fun i => π.obj (X i)) (i : ι) : ∃ f : s.pt.as ⟶ X i, π.map f = s.proj i :=
    π.map_surjective (X := s.pt.as) (s.proj i)
  choose f hf using hex
  let l (s : Fan fun i => π.obj (X i)) : s.pt.as ⟶ r := hr.lift (Fan.mk _ (f s))
  have hl (s) (i : ι) : l s ≫ p i = f s i := hr.fac _ ⟨i⟩
  refine ⟨Fan.IsLimit.mk _ (fun s => π.map (l s)) (fun s i => ?_) (fun s m hm => ?_)⟩
  · refine (π.map_comp _ _).symm.trans ?_
    rw [hl, hf]
  · obtain ⟨m', rfl⟩ := π.map_surjective (X := s.pt.as) (Y := r) m
    refine CategoryTheory.Quotient.sound _ (fun N hN => ConcreteCategory.hom_ext _ _ (fun z => ?_))
    refine (hP N hN).ext_elem hr (fun i => ?_)
    have h₁ : π.map (m' ≫ p i) = π.map (l s ≫ p i) := by
      rw [π.map_comp, hl, hf]
      exact hm i
    have h₂ := ConcreteCategory.congr_hom
      ((Quotient.functor_map_eq_iff (IsEquation P) _ _).1 h₁ N hN) z
    rw [N.map_comp, N.map_comp] at h₂
    exact h₂

theorem quotientTheory_finiteProducts (hP : P ≤ IsModel) :
    HasFiniteProducts (QuotientTheory P) ∧
      PreservesFiniteProducts (Quotient.functor (IsEquation P)) := by
  let π := Quotient.functor (IsEquation P)
  refine ⟨⟨fun n => ⟨fun K => ?_⟩⟩, ⟨fun n => ⟨fun {K} => ?_⟩⟩⟩
  · obtain ⟨h⟩ := quotientTheory_isLimit hP
      (productIsProduct (fun i : Fin n => (K.obj ⟨i⟩).as))
    have : HasLimit (Discrete.functor (fun i : Fin n => π.obj (K.obj ⟨i⟩).as)) := ⟨⟨_, h⟩⟩
    exact hasLimit_of_iso (F := Discrete.functor (fun i : Fin n => π.obj (K.obj ⟨i⟩).as))
      (Discrete.natIso (fun _ => Iso.refl _))
  · have : PreservesLimit (Discrete.functor (fun i : Fin n => K.obj ⟨i⟩)) π := by
      obtain ⟨h⟩ := quotientTheory_isLimit hP (productIsProduct (fun i : Fin n => K.obj ⟨i⟩))
      exact preservesLimit_of_preserves_limit_cone (productIsProduct _)
        ((isLimitMapConeFanMkEquiv π _ _).symm h)
    exact preservesLimit_of_iso_diagram π
      (Discrete.natIso (fun _ => Iso.refl _) : Discrete.functor (fun i : Fin n => K.obj ⟨i⟩) ≅ K)

/-- Let `P` be a class of models of `R` defined by equations (for instance a class stable under
products, submodels and quotients, if `R` has finitely many sorts, by `birkhoff_finite`). The
category `R'` obtained by equalizing the equations of `P` has finite products. The functor `R ⥤ R'`
commutes with them, is bijective on objects and surjective on arrows, and the restriction along it
is an equivalence of the category of models of `R'` with the full subcategory `P` of the category of
models of `R`. -/
theorem quotient_models_isEquivalence
    (hP : ∀ M, P M ↔ IsModel M ∧ ∀ {r s : R} (f g : r ⟶ s), IsEquation P f g → M.map f = M.map g) :
    HasFiniteProducts (QuotientTheory P) ∧
    PreservesFiniteProducts (Quotient.functor (IsEquation P)) ∧
    Function.Bijective (Quotient.functor (IsEquation P)).obj ∧
    (Quotient.functor (IsEquation P)).Full ∧
    ∃ h, (P.lift ((IsModel (R := QuotientTheory P)).ι ⋙
      (whiskeringLeft R (QuotientTheory P) (Type u)).obj (Quotient.functor (IsEquation P)))
        h).IsEquivalence := by
  let π := Quotient.functor (IsEquation P)
  have hle : P ≤ IsModel := fun M h => ((hP M).1 h).1
  obtain ⟨h₁, h₂⟩ := quotientTheory_finiteProducts hle
  refine ⟨h₁, h₂, (Quotient.equiv (IsEquation P)).symm.bijective, inferInstance,
    fun G => (hP _).2 ⟨?_, fun f g hfg => ?_⟩, ?_⟩
  · have : PreservesFiniteProducts G.obj := G.property
    exact ⟨fun n => comp_preservesLimitsOfShape π G.obj⟩
  · exact congrArg G.obj.map (CategoryTheory.Quotient.sound _ hfg)
  · have hF := (inferInstance : ((whiskeringLeft R _ (Type u)).obj π).Full)
    have hf := (inferInstance : ((whiskeringLeft R _ (Type u)).obj π).Faithful)
    exact
      { faithful := ⟨fun h => ObjectProperty.hom_ext _
          (hf.map_injective (congrArg (fun t => t.hom) h))⟩
        full := ⟨fun f => by
          obtain ⟨g, hg⟩ := hF.map_surjective f.hom
          exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
        essSurj := ⟨fun M => by
          obtain ⟨hM, hE⟩ := (hP _).1 M.property
          let G : QuotientTheory P ⥤ Type u :=
            CategoryTheory.Quotient.lift _ M.obj (fun _ _ f g h => hE f g h)
          have hG : IsModel G := ⟨fun n => ⟨fun {K} => by
            have : PreservesLimit
                (Discrete.functor (fun i : Fin n => π.obj (K.obj ⟨i⟩).as)) G := by
              have : PreservesFiniteProducts M.obj := hM
              obtain ⟨h⟩ := quotientTheory_isLimit hle
                (productIsProduct (fun i : Fin n => (K.obj ⟨i⟩).as))
              refine preservesLimit_of_preserves_limit_cone h
                ((isLimitMapConeFanMkEquiv G _ _).symm ?_)
              exact isLimitFanMkObjOfIsLimit M.obj _ _
                (productIsProduct (fun i : Fin n => (K.obj ⟨i⟩).as))
            exact preservesLimit_of_iso_diagram G (Discrete.natIso (fun _ => Iso.refl _) :
              Discrete.functor (fun i : Fin n => π.obj (K.obj ⟨i⟩).as) ≅ K)⟩⟩
          exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _
            (CategoryTheory.Quotient.lift.isLift _ _ (fun _ _ f g h => hE f g h))⟩⟩⟩ }

end Classes

end

end LeanPool.ManySortedBirkhoff
