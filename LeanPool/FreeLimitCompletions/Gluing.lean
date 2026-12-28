/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.Comma
public import LeanPool.FreeLimitCompletions.Presheaves
public import LeanPool.FreeLimitCompletions.InitialModel

/-!
# Gluing, and the full faithfulness of a comparison functor

Let `D₀` be a subclass of a class `D` of limits and colimits, let `E` be a small category and let
`t : E ⥤ C` be a functor which preserves the limits and colimits of `D₀`, with `C` in `Cat_D`. The
category glued along `t` is the comma category of the triples `(P, X, P ⟶ Hom(t -, X))`, where `P`
is a presheaf on `E` which sends the colimits of `D₀` to limits, and `X` is an object of `C`. It has
the limits and colimits of `D`, the projection to `C` preserves them, and `x ↦ (Hom(-, x), t x, t)`
is a functor `glue` from `E` which preserves the limits and colimits of `D₀`; an arrow between two
of its values has the same image in `C` as an arrow of `E`.

If `E` is the universal model of a sketch for `D₀` and `C` its universal model for `D`, then the
universal property of `C` gives a functor from `C` to the glued category which extends `glue`, and
it follows that `t` is fully faithful. This is the method used by Freyd and by Lafont to show that a
free construction is conservative over the category it starts from.

## Main results

* `full_faithful_of_extension`: the formal part of the argument;
* `full_faithful_of_lift`: the comparison between the two universal models is fully faithful.

## References

* P. J. Freyd, A. Scedrov, *Categories, Allegories*, North-Holland (1990), for the gluing method
* Y. Lafont, *Logiques, catégories et machines*, thesis, Université Paris 7 (1988)
-/

@[expose] public section

universe w t v u ℓ ℓ₁ v₀ u₀ v₁ u₁ v₂ u₂

open CategoryTheory Limits Functor Opposite

namespace LeanPool.FreeLimitCompletions

noncomputable section

variable {D : ShapeClass.{w, w + 1}}

section Target

variable {E : Type w} [SmallCategory E]

variable (D) in
/-- The colimit shapes of `D`, in the next universe. -/
def largeShape (k : D.ColimIndex) : Type (w + 1) := AsSmall.{w + 1} (D.colimShape k)

instance (k : D.ColimIndex) : SmallCategory (largeShape D k) :=
  inferInstanceAs (SmallCategory (AsSmall.{w + 1} (D.colimShape k)))

variable (D) in
/-- The shapes in the two universes are equivalent. -/
def largeShapeEquiv (k : D.ColimIndex) : D.colimShape k ≌ largeShape D k :=
  (AsSmall.equiv : D.colimShape k ≌ AsSmall.{w + 1, w, w} (D.colimShape k))

variable (E) in
/-- The equivalence between `E` and its copy in the next universe. -/
abbrev largeDown : AsSmall.{w + 1, w, w} E ⥤ E := AsSmall.down

/-- An object of `E`, in the next universe. -/
abbrev largeObj (x : E) : AsSmall.{w + 1, w, w} E :=
  (AsSmall.up : E ⥤ AsSmall.{w + 1, w, w} E).obj x

variable (D E) in
/-- The presheaves on `E`, with values in `Type (w + 1)`, which send the `D`-colimits to limits. -/
abbrev ContinuousPresheaves : Type (w + 2) :=
  ContinuousPresheavesOn (AsSmall.{w + 1} E) (largeShape D)

variable (D E) in
/-- The functor `x ↦ Hom(-, x)`. -/
def continuousYoneda : E ⥤ ContinuousPresheaves D E :=
  AsSmall.equiv.functor ⋙ toModels (C := AsSmall.{w + 1} E) (largeShape D)

instance : (continuousYoneda D E).Full := by
  have : (toModels (C := AsSmall.{w + 1} E) (largeShape D)).Full :=
    inferInstanceAs ((modelProperty (largeShape D)).lift yoneda _).Full
  exact inferInstanceAs (AsSmall.equiv.functor ⋙ toModels _).Full

instance : (continuousYoneda D E).Faithful := by
  have : (toModels (C := AsSmall.{w + 1} E) (largeShape D)).Faithful :=
    inferInstanceAs ((modelProperty (largeShape D)).lift yoneda _).Faithful
  exact inferInstanceAs (AsSmall.equiv.functor ⋙ toModels _).Faithful

theorem isDFunctor_continuousYoneda : IsDFunctor D (continuousYoneda D E) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have : PreservesLimitsOfShape (D.limShape k)
        (toModels (C := AsSmall.{w + 1} E) (largeShape D)) := by
      have : PreservesLimitsOfShape (D.limShape k) (toModels (C := AsSmall.{w + 1} E)
          (largeShape D) ⋙ (modelProperty (largeShape D)).ι) :=
        inferInstanceAs (PreservesLimitsOfShape _ yoneda)
      exact preservesLimitsOfShape_of_reflects_of_preserves _ (modelProperty (largeShape D)).ι
    exact inferInstanceAs (PreservesLimitsOfShape _ (AsSmall.equiv.functor ⋙ toModels _))
  · have : PreservesColimitsOfShape (D.colimShape k)
        (toModels (C := AsSmall.{w + 1} E) (largeShape D)) :=
      preservesColimitsOfShape_of_equiv (largeShapeEquiv D k).symm _
    exact inferInstanceAs (PreservesColimitsOfShape _ (AsSmall.equiv.functor ⋙ toModels _))

variable {C : Type u} [Category.{w + 1} C] (t : E ⥤ C)

theorem modelProperty_restrictedYoneda (ht : IsDFunctor D t) (X : C) :
    modelProperty (largeShape D)
      ((Presheaf.restrictedYoneda (largeDown E ⋙ t)).obj X) := fun k => by
  have := ht.2 k
  have : PreservesColimitsOfShape (largeShape D k) t :=
    preservesColimitsOfShape_of_equiv (largeShapeEquiv D k) t
  have : PreservesColimitsOfShape (largeShape D k) (largeDown E) :=
    inferInstanceAs (PreservesColimitsOfShape _ AsSmall.equiv.inverse)
  exact (preservesColimitsOfShape_iff_restrictedYoneda _ (largeDown E ⋙ t)).1 inferInstance X

/-- The functor `X ↦ Hom(t -, X)`. -/
def nerve (ht : IsDFunctor D t) : C ⥤ ContinuousPresheaves D E :=
  (modelProperty (largeShape D)).lift
    (Presheaf.restrictedYoneda (largeDown E ⋙ t))
    (modelProperty_restrictedYoneda t ht)

theorem preservesLimitsOfShape_nerve (ht : IsDFunctor D t) (J : Type w) [SmallCategory J] :
    PreservesLimitsOfShape J (nerve t ht) := by
  have : PreservesLimitsOfShape J (nerve t ht ⋙ (modelProperty (largeShape D)).ι) := by
    have : PreservesLimitsOfShape J
        (Presheaf.restrictedYoneda (largeDown E ⋙ t)) := by
      refine preservesLimitsOfShape_of_evaluation _ _ fun x => ?_
      exact inferInstanceAs (PreservesLimitsOfShape J
        (coyoneda.obj (op ((largeDown E ⋙ t).obj x.unop))))
    exact this
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (modelProperty (largeShape D)).ι

/-- The glued category: the triples `(P, X, P ⟶ Hom(t -, X))`. -/
abbrev GluedCat (ht : IsDFunctor D t) := Comma (𝟭 (ContinuousPresheaves D E)) (nerve t ht)

/-- The functor `x ↦ (Hom(-, x), t x, t)`. -/
def glue (ht : IsDFunctor D t) : E ⥤ GluedCat t ht where
  obj x :=
    { left := (continuousYoneda D E).obj x
      right := t.obj x
      hom := ObjectProperty.homMk (yonedaMap (largeDown E ⋙ t) (largeObj x)) }
  map f :=
    { left := (continuousYoneda D E).map f
      right := t.map f
      w := by
        apply ObjectProperty.hom_ext
        ext y g
        exact t.map_comp g.down f }
  map_id x := Comma.hom_ext _ _ ((continuousYoneda D E).map_id x) (t.map_id x)
  map_comp f g := Comma.hom_ext _ _ ((continuousYoneda D E).map_comp f g) (t.map_comp f g)

/-- An arrow of the glued category between the images of `x` and `x'` comes from an arrow
`x ⟶ x'`. -/
theorem exists_map_eq_right (ht : IsDFunctor D t) {x x' : E}
    (m : (glue t ht).obj x ⟶ (glue t ht).obj x') :
    ∃ f : x ⟶ x', t.map f = (m.right : t.obj x ⟶ t.obj x') := by
  obtain ⟨f, hf⟩ := (continuousYoneda D E).map_surjective
    (m.left : (continuousYoneda D E).obj x ⟶ (continuousYoneda D E).obj x')
  refine ⟨f, ?_⟩
  have h := NatTrans.congr_app (congrArg InducedCategory.Hom.hom m.w) (op (largeObj x))
  rw [← hf] at h
  have h' := ConcreteCategory.congr_hom h (𝟙 (largeObj x))
  have h₂ : t.map (𝟙 x ≫ f) = t.map (𝟙 x) ≫ (m.right : t.obj x ⟶ t.obj x') := h'
  exact (congrArg t.map (Category.id_comp f)).symm.trans (h₂.trans
    ((congrArg (· ≫ (m.right : t.obj x ⟶ t.obj x')) (t.map_id x)).trans (Category.id_comp _)))

theorem glue_map_injective (ht : IsDFunctor D t) {x x' : E} {f f' : x ⟶ x'}
    (h : (glue t ht).map f = (glue t ht).map f') : f = f' :=
  (continuousYoneda D E).map_injective (congrArg CommaMorphism.left h)

theorem hasDLimits_continuousPresheaves (D' : ShapeClass.{w, w + 1}) :
    HasDLimits D' (ContinuousPresheaves D E) :=
  let _ : Reflective (modelProperty (C := AsSmall.{w + 1} E) (largeShape D)).ι :=
    { L := _, adj := Adjunction.ofIsRightAdjoint _ }
  ⟨fun _ => hasLimitsOfShape_of_reflective (modelProperty (largeShape D)).ι,
    fun _ => hasColimitsOfShape_of_reflective (modelProperty (largeShape D)).ι⟩

theorem hasDLimits_gluedCat (ht : IsDFunctor D t) (D' : ShapeClass.{w, w + 1})
    [HasDLimits D' C] : HasDLimits D' (GluedCat t ht) :=
  have := hasDLimits_continuousPresheaves (D := D) (E := E) D'
  hasDLimits_comma D' (fun _ => inferInstance) fun _ => preservesLimitsOfShape_nerve t ht _

theorem isDFunctor_gluedCat_snd (ht : IsDFunctor D t) (D' : ShapeClass.{w, w + 1})
    [HasDLimits D' C] : IsDFunctor D' (Comma.snd (𝟭 (ContinuousPresheaves D E)) (nerve t ht)) :=
  have := hasDLimits_continuousPresheaves (D := D) (E := E) D'
  isDFunctor_comma_snd D' (fun _ => inferInstance) fun _ => preservesLimitsOfShape_nerve t ht _

theorem isDFunctor_glue (ht : IsDFunctor D t) : IsDFunctor D (glue t ht) :=
  isDFunctor_of_comma D (fun _ => inferInstance) (fun _ => preservesLimitsOfShape_nerve t ht _)
    (isDFunctor_continuousYoneda (D := D) (E := E)) ht

end Target

/-! ## Subclasses -/

/-- A subfamily of the class `D`, given by a family of its limits and a family of its colimits. -/
abbrev ShapeClass.sub (D : ShapeClass.{w, t}) {L₀ M₀ : Type ℓ₁} (a : L₀ → D.LimIndex)
    (b : M₀ → D.ColimIndex) : ShapeClass.{w, ℓ₁} where
  LimIndex := L₀
  limShape i := D.limShape (a i)
  limCat i := D.limCat (a i)
  ColimIndex := M₀
  colimShape i := D.colimShape (b i)
  colimCat i := D.colimCat (b i)

section Subclass

/-- The subclass of `D` given by a set of limit shapes and a set of colimit shapes. -/
abbrev ShapeClass.subset (D : ShapeClass.{w, t}) (a : Set D.LimIndex) (b : Set D.ColimIndex) :
    ShapeClass.{w, t} :=
  D.sub (Subtype.val : a → D.LimIndex) (Subtype.val : b → D.ColimIndex)

variable {D : ShapeClass.{w, t}} {a : Set D.LimIndex} {b : Set D.ColimIndex}

theorem IsDFunctor.subset {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {F : X ⥤ Y} (hF : IsDFunctor D F) : IsDFunctor (D.subset a b) F :=
  ⟨fun k => hF.1 k.val, fun k => hF.2 k.val⟩

theorem HasDLimits.subset {X : Type u₁} [Category.{v₁} X] (h : HasDLimits D X) :
    HasDLimits (D.subset a b) X :=
  ⟨fun k => h.hasLimitsOfShape k.val, fun k => h.hasColimitsOfShape k.val⟩

end Subclass

/-! ## The comparison is fully faithful -/

section Section

variable {A : Type u₀} [Category.{v₀} A] {E : Type u₁} [Category.{v₁} E] {C : Type u}
  [Category.{v} C] {K : Type u₂} [Category.{v₂} K] {j : A ⥤ E} {i : A ⥤ C} {t : E ⥤ C} {g : E ⥤ K}
  {q : K ⥤ C} {Φ : C ⥤ K}

/-- Let `g : E ⥤ K` be a lift of `t : E ⥤ C` along `q : K ⥤ C`, let `Φ : C ⥤ K` be an extension of
`g`, and let `s : Φ ⋙ q ⟶ 𝟭 C` be compatible with these data. If `g` is faithful, and if every arrow
of `K` between two values of `g` has the same image in `C` as an arrow of `E`, then `t` is fully
faithful. -/
theorem full_faithful_of_extension [g.Faithful] (p : g ⋙ q ≅ t) (β : t ⋙ Φ ≅ g)
    (s : Φ ⋙ q ⟶ 𝟭 C) (key : ∀ x, q.map (β.hom.app x) ≫ p.hom.app x = s.app (t.obj x))
    (hg : ∀ {x x' : E} (m : g.obj x ⟶ g.obj x'),
      ∃ f : x ⟶ x', t.map f = p.inv.app x ≫ q.map m ≫ p.hom.app x') : t.Full ∧ t.Faithful := by
  refine ⟨⟨fun {x x'} f => ?_⟩, ⟨fun {x x'} f f' hf => g.map_injective ?_⟩⟩
  · obtain ⟨f₀, hf₀⟩ := hg (β.inv.app x ≫ Φ.map f ≫ β.hom.app x')
    refine ⟨f₀, hf₀.trans ?_⟩
    have hs : q.map (Φ.map f) ≫ s.app (t.obj x') = s.app (t.obj x) ≫ f := s.naturality f
    rw [q.map_comp, q.map_comp, Category.assoc, Category.assoc, key, hs, ← key,
      ← Category.assoc (q.map _), ← Category.assoc (q.map _), ← q.map_comp, Iso.inv_hom_id_app,
      q.map_id, Category.id_comp, ← Category.assoc, Iso.inv_hom_id_app]
    exact Category.id_comp f
  · have n := β.hom.naturality f
    have n' := β.hom.naturality f'
    rw [← cancel_epi (β.hom.app x), ← n, ← n', Functor.comp_map, Functor.comp_map, hf]

/-- The compatibility of `full_faithful_of_extension` can be checked on `A`, if the transformations
to `t` are determined by their restrictions to `A`. -/
theorem map_app_eq_of_restriction {p : g ⋙ q ≅ t} {β : t ⋙ Φ ≅ g} {s : Φ ⋙ q ⟶ 𝟭 C}
    (hinj : ∀ σ τ : (t ⋙ Φ) ⋙ q ⟶ t, whiskerLeft j σ = whiskerLeft j τ → σ = τ) (c : j ⋙ t ≅ i)
    (σ : i ⋙ Φ ⟶ j ⋙ g) (hβ : ∀ a, β.hom.app (j.obj a) = Φ.map (c.hom.app a) ≫ σ.app a)
    (hs : ∀ a, s.app (i.obj a) = q.map (σ.app a) ≫ p.hom.app (j.obj a) ≫ c.hom.app a) (x : E) :
    q.map (β.hom.app x) ≫ p.hom.app x = s.app (t.obj x) := by
  let s' : (t ⋙ Φ) ⋙ q ⟶ t :=
    { app := fun x => s.app (t.obj x)
      naturality := fun _ _ f => s.naturality (t.map f) }
  refine NatTrans.congr_app (hinj (whiskerRight β.hom q ≫ p.hom) s'
    (NatTrans.ext (funext fun a => ?_))) x
  change q.map (β.hom.app (j.obj a)) ≫ p.hom.app (j.obj a) = s.app (t.obj (j.obj a))
  have n : q.map (Φ.map (c.hom.app a)) ≫ s.app (i.obj a) = s.app (t.obj (j.obj a)) ≫ c.hom.app a :=
    s.naturality (c.hom.app a)
  have h := hs a
  rw [← cancel_mono (c.hom.app a), hβ, q.map_comp, ← n, h, Category.assoc, Category.assoc]

end Section

section Comparison

variable {a : Set D.LimIndex} {b : Set D.ColimIndex} {A : Type w} [SmallCategory A]
  {S : Sketch.{w, w + 1, w, w, ℓ} (D.subset a b) A} {E : Type w} [SmallCategory E] {j : A ⥤ E}
  {C : Type (w + 1)} [Category.{w + 1} C] {i : A ⥤ C}

/-- **The comparison of two universal models is fully faithful.** Let `D₀ = D.subset a b` be a
subclass of `D` and let `j : A ⥤ E` be a universal model of `S` for `D₀`, with `E` small. Let
`i : A ⥤ C` be a functor to a category of `Cat_D` such that the models of `S` extend to `D`-functors
on `C` and the transformations between two `D`-functors `C ⥤ C` are determined on `A`. Then every
`D₀`-functor `t : E ⥤ C` which extends `i` is fully faithful. The category `E` is not supposed to be
in `Cat_D₀`. -/
theorem full_faithful_of_lift [hC : HasDLimits D C] (hj : S.IsModel j)
    (h : ∀ (X : Type (w + 2)) [Category.{w + 1} X] [HasDLimits (D.subset a b) X],
      IsUniversalFor S j X) (h' : IsUniversalFor S j C)
    (hi : ∀ (X : Type (w + 2)) [Category.{w + 1} X] [HasDLimits D X] (G : A ⥤ X), S.IsModel G →
      ∃ r : C ⥤ X, IsDFunctor D r ∧ Nonempty (i ⋙ r ≅ G))
    (hb : ∀ r r' : C ⥤ C, IsDFunctor D r → IsDFunctor D r' →
      Function.Bijective (fun τ : r ⟶ r' => whiskerLeft i τ))
    {t : E ⥤ C} (ht : IsDFunctor (D.subset a b) t) (c : j ⋙ t ≅ i) : t.Full ∧ t.Faithful := by
  have hG := hasDLimits_gluedCat t ht D
  have hG₀ := hG.subset (a := a) (b := b)
  have hsnd := isDFunctor_gluedCat_snd t ht D
  have hglue := isDFunctor_glue t ht
  obtain ⟨Φ, hΦ, ⟨σ⟩⟩ := hi (GluedCat t ht) (j ⋙ glue t ht) (hj.comp hglue)
  let q := Comma.snd (𝟭 (ContinuousPresheaves (D.subset a b) E)) (nerve t ht)
  obtain ⟨β, hβ⟩ := (h (GluedCat t ht)).exists_iso
    (r := t ⋙ Φ) (r' := glue t ht) (ht.comp _ hΦ.subset) hglue (isoWhiskerRight c Φ ≪≫ σ)
  let p : glue t ht ⋙ q ≅ t := Iso.refl _
  obtain ⟨s, hs⟩ := (hb (Φ ⋙ q) (𝟭 C) (hΦ.comp _ hsnd) (isDFunctor_id D C)).2
    ((whiskerRight σ.hom q ≫ whiskerLeft j p.hom ≫ c.hom : i ⋙ Φ ⋙ q ⟶ i))
  have : (glue t ht).Faithful := ⟨fun hf => glue_map_injective t ht hf⟩
  refine full_faithful_of_extension p β s (map_app_eq_of_restriction (fun σ τ hστ =>
    (h'.bijective _ _ ((ht.comp _ hΦ.subset).comp _ hsnd.subset) ht).1 hστ) c σ.hom
    (fun x => NatTrans.congr_app hβ x) fun x => NatTrans.congr_app hs x) fun {x x'} m => ?_
  obtain ⟨f, hf⟩ := exists_map_eq_right t ht m
  exact ⟨f, hf.trans ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

end Comparison

end

end LeanPool.FreeLimitCompletions
