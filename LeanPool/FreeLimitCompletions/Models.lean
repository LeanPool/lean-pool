/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.ChosenLimits
public import Mathlib.CategoryTheory.Quotient

/-!
# The conditions on functors, their models and the universal models

Let `D` be a class of limits and colimits and let `A` be a category. A sketch on `A` (`Sketch`) is a
set of conditions on the functors `G : A ⥤ C` with values in the categories of `Cat_D`: some cones
of `A` are sent to limits, some cocones to colimits, some arrows to isomorphisms, and some pairs of
arrows are equalised. The functors which satisfy them are the models.

## Main definitions

* `ConeFamily`, `Sketch`, `Sketch.IsModel`: the conditions and their models;
* `Sketch.push`: the conditions transported along a functor;
* `IsUniversalFor`: the universal property of a model for one category of values;
* `IsUniversalModel`: the universal models.

## References

* G. M. Kelly, *Basic concepts of enriched category theory*, London Math. Soc. Lecture Note Series
  64, Cambridge University Press (1982), Chapter 6, for the sketches given by cones
* J. Adámek, J. Rosický, *Locally presentable and accessible categories*, London Math. Soc. Lecture
  Note Series 189, Cambridge University Press (1994), Section 2.F, for the mixed sketches
-/

@[expose] public section

universe w t v u v' u' v₀ u₀ v₁ u₁ ℓ

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

variable {D : ShapeClass.{w, t}}

/-- A family of cones and cocones of `A`, with shapes in `D`. -/
structure ConeFamily (D : ShapeClass.{w, t}) (A : Type u₀) [Category.{v₀} A] where
  /-- The index of the cones. -/
  L : Type ℓ
  /-- The shape of a cone. -/
  shapeL : L → D.LimIndex
  /-- The diagram of a cone. -/
  diagL (l : L) : D.limShape (shapeL l) ⥤ A
  /-- The cones. -/
  cone (l : L) : Cone (diagL l)
  /-- The index of the cocones. -/
  M : Type ℓ
  /-- The shape of a cocone. -/
  shapeM : M → D.ColimIndex
  /-- The diagram of a cocone. -/
  diagM (m : M) : D.colimShape (shapeM m) ⥤ A
  /-- The cocones. -/
  cocone (m : M) : Cocone (diagM m)

section Models

variable {A : Type u₀} [Category.{v₀} A] (S : ConeFamily.{w, t, v₀, u₀, ℓ} D A)

/-- The functors that send the given cones to limits and the given cocones to colimits. -/
def ConeFamily.IsModel {C : Type u} [Category.{v} C] (G : A ⥤ C) : Prop :=
  (∀ l, Nonempty (IsLimit (G.mapCone (S.cone l)))) ∧
    ∀ m, Nonempty (IsColimit (G.mapCocone (S.cocone m)))

variable {S} in
theorem ConeFamily.IsModel.of_iso {C : Type u} [Category.{v} C] {G G' : A ⥤ C} (e : G ≅ G')
    (h : S.IsModel G) : S.IsModel G' :=
  ⟨fun l => (h.1 l).map fun t => IsLimit.mapConeEquiv e t,
    fun m => (h.2 m).map fun t => IsColimit.mapCoconeEquiv e t⟩

end Models

/-! ## The models -/

/-- A sketch on `A`, that is, conditions on the functors on `A`: cones to be sent to limits, cocones
to be sent to colimits, arrows to be inverted and pairs of arrows to be equalised. -/
structure Sketch (D : ShapeClass.{w, t}) (A : Type u₀) [Category.{v₀} A] where
  /-- The cones and the cocones. -/
  cones : ConeFamily.{w, t, v₀, u₀, ℓ} D A
  /-- The arrows to be inverted. -/
  inv : MorphismProperty A
  /-- The pairs to be equalised. -/
  rel : HomRel A

section Models

variable {A : Type u₀} [Category.{v₀} A] (S : Sketch.{w, t, v₀, u₀, ℓ} D A) {C : Type u}
  [Category.{v} C]

/-- The functors which satisfy the conditions. -/
structure Sketch.IsModel (G : A ⥤ C) : Prop where
  cones : S.cones.IsModel G
  inv {x y : A} (f : x ⟶ y) : S.inv f → IsIso (G.map f)
  rel {x y : A} (f g : x ⟶ y) : S.rel f g → G.map f = G.map g

variable {S}

theorem Sketch.IsModel.of_iso {G G' : A ⥤ C} (h : S.IsModel G) (e : G ≅ G') : S.IsModel G' where
  cones := h.cones.of_iso e
  inv f hf := (NatIso.isIso_map_iff e f).1 (h.inv f hf)
  rel f g hfg := by
    rw [← cancel_epi (e.hom.app _), ← e.hom.naturality, ← e.hom.naturality, h.rel f g hfg]

theorem Sketch.IsModel.comp {C' : Type u'} [Category.{v'} C'] {G : A ⥤ C} (h : S.IsModel G)
    {Φ : C ⥤ C'} (hΦ : IsDFunctor D Φ) : S.IsModel (G ⋙ Φ) where
  cones := ⟨fun l => have := hΦ.1 (S.cones.shapeL l); ⟨isLimitOfPreserves Φ (h.cones.1 l).some⟩,
    fun m => have := hΦ.2 (S.cones.shapeM m); ⟨isColimitOfPreserves Φ (h.cones.2 m).some⟩⟩
  inv f hf := have := h.inv f hf; inferInstanceAs (IsIso (Φ.map (G.map f)))
  rel f g hfg := congrArg Φ.map (h.rel f g hfg)

/-- The models are detected by a family of `D`-functors which is jointly faithful and jointly
reflects the isomorphisms. -/
theorem isModel_of_family (c : Choice D C) {ι : Type*} {X : ι → Type u'}
    [∀ i, Category.{v'} (X i)] (Φ : ∀ i, C ⥤ X i) (hΦ : ∀ i, IsDFunctor D (Φ i))
    (hi : ∀ {x y : C} (f : x ⟶ y), (∀ i, IsIso ((Φ i).map f)) → IsIso f)
    (he : ∀ {x y : C} (f g : x ⟶ y), (∀ i, (Φ i).map f = (Φ i).map g) → f = g) {G : A ⥤ C}
    (hG : ∀ i, S.IsModel (G ⋙ Φ i)) : S.IsModel G where
  cones := by
    refine ⟨fun l => ?_, fun m => ?_⟩
    · let t := (c.lim (S.cones.shapeL l) (S.cones.diagL l ⋙ G)).isLimit
      refine (IsLimit.nonempty_isLimit_iff_isIso_lift t).2 (hi _ fun i => ?_)
      have := (hΦ i).1 (S.cones.shapeL l)
      have h := (IsLimit.nonempty_isLimit_iff_isIso_lift (isLimitOfPreserves (Φ i) t)).1
        ((hG i).cones.1 l)
      have e : (Φ i).map (t.lift (G.mapCone (S.cones.cone l))) =
          (isLimitOfPreserves (Φ i) t).lift ((G ⋙ Φ i).mapCone (S.cones.cone l)) := by
        refine (isLimitOfPreserves (Φ i) t).hom_ext fun j => ?_
        rw [IsLimit.fac]
        exact ((Φ i).map_comp _ _).symm.trans (congrArg (Φ i).map (t.fac _ j))
      rw [e]
      exact h
    · let t := (c.colim (S.cones.shapeM m) (S.cones.diagM m ⋙ G)).isColimit
      refine (IsColimit.nonempty_isColimit_iff_isIso_desc t).2 (hi _ fun i => ?_)
      have := (hΦ i).2 (S.cones.shapeM m)
      have h := (IsColimit.nonempty_isColimit_iff_isIso_desc (isColimitOfPreserves (Φ i) t)).1
        ((hG i).cones.2 m)
      have e : (Φ i).map (t.desc (G.mapCocone (S.cones.cocone m))) =
          (isColimitOfPreserves (Φ i) t).desc ((G ⋙ Φ i).mapCocone (S.cones.cocone m)) := by
        refine (isColimitOfPreserves (Φ i) t).hom_ext fun j => ?_
        rw [IsColimit.fac]
        exact ((Φ i).map_comp _ _).symm.trans (congrArg (Φ i).map (t.fac _ j))
      rw [e]
      exact h
  inv f hf := hi _ fun i => (hG i).inv f hf
  rel f g hfg := he _ _ fun i => (hG i).rel f g hfg

theorem isModel_of_comp (c : Choice D C) {C' : Type u'} [Category.{v'} C'] {Φ : C ⥤ C'}
    (hΦ : IsDFunctor D Φ) [Φ.Faithful] [Φ.ReflectsIsomorphisms] {G : A ⥤ C}
    (hG : S.IsModel (G ⋙ Φ)) : S.IsModel G :=
  isModel_of_family c (ι := Unit) (fun _ => Φ) (fun _ => hΦ)
    (fun f h => have := h (); isIso_of_reflects_iso f Φ) (fun _ _ h => Φ.map_injective (h ()))
    fun _ => hG

end Models

/-! ## Transport of the conditions along a functor -/

section Push

variable {A : Type u₀} [Category.{v₀} A] {B : Type u'} [Category.{v'} B]

/-- The conditions on the functors on `B` given by conditions on `A`. -/
def Sketch.push (S : Sketch.{w, t, v₀, u₀, ℓ} D A) (F : A ⥤ B) :
    Sketch.{w, t, v', u', ℓ} D B where
  cones :=
    { L := S.cones.L
      shapeL := S.cones.shapeL
      diagL := fun l => S.cones.diagL l ⋙ F
      cone := fun l => F.mapCone (S.cones.cone l)
      M := S.cones.M
      shapeM := S.cones.shapeM
      diagM := fun m => S.cones.diagM m ⋙ F
      cocone := fun m => F.mapCocone (S.cones.cocone m) }
  inv _ _ f := ∃ (a b : A) (g : a ⟶ b), S.inv g ∧ Arrow.mk f = Arrow.mk (F.map g)
  rel _ _ f f' := ∃ (a b : A) (g g' : a ⟶ b), S.rel g g' ∧ Arrow.mk f = Arrow.mk (F.map g) ∧
    Arrow.mk f' = Arrow.mk (F.map g')

theorem Sketch.isModel_push_iff (S : Sketch.{w, t, v₀, u₀, ℓ} D A) (F : A ⥤ B) {C : Type u}
    [Category.{v} C] (G : B ⥤ C) : (S.push F).IsModel G ↔ S.IsModel (F ⋙ G) := by
  refine ⟨fun h => ⟨h.cones, fun f hf => h.inv (F.map f) ⟨_, _, f, hf, rfl⟩, fun f g hfg =>
    h.rel (F.map f) (F.map g) ⟨_, _, f, g, hfg, rfl, rfl⟩⟩, fun h => ⟨h.cones, ?_, ?_⟩⟩
  · rintro x y f ⟨a, b, g, hg, e⟩
    cases e
    exact h.inv g hg
  · rintro x y f f' ⟨a, b, g, g', hg, e, e'⟩
    cases e
    cases eq_of_heq (heq_of_mk_eq e')
    exact h.rel g g' hg

end Push

/-! ## No condition -/

variable (D) in
/-- The empty family of cones and cocones. -/
def ConeFamily.none (A : Type u₀) [Category.{v₀} A] : ConeFamily.{w, t, v₀, u₀, ℓ} D A where
  L := PEmpty
  shapeL l := l.elim
  diagL l := l.elim
  cone l := l.elim
  M := PEmpty
  shapeM m := m.elim
  diagM m := m.elim
  cocone m := m.elim

variable (D) in
/-- The sketch without conditions. -/
def Sketch.none (A : Type u₀) [Category.{v₀} A] : Sketch.{w, t, v₀, u₀, ℓ} D A where
  cones := ConeFamily.none D A
  inv _ _ _ := False
  rel _ _ _ _ := False

/-- Every functor is a model of the sketch without conditions. -/
theorem Sketch.isModel_none {A : Type u₀} [Category.{v₀} A] {C : Type u} [Category.{v} C]
    (G : A ⥤ C) : (Sketch.none.{w, t, v₀, u₀, ℓ} D A).IsModel G where
  cones := ⟨fun l => l.elim, fun m => m.elim⟩
  inv _ h := h.elim
  rel _ _ h := h.elim

/-! ## The universal property -/

/-- Every model of `S` in `C` lifts along `j : A ⥤ E` to a `D`-functor, and restriction is
bijective on the natural transformations between `D`-functors. If `j` is a model of `S`,
restriction gives an equivalence from the `D`-functors `E ⥤ C` to the models of `S` in `C`. -/
structure IsUniversalFor {A : Type u₀} [Category.{v₀} A] (S : Sketch.{w, t, v₀, u₀, ℓ} D A)
    {E : Type u₁} [Category.{v₁} E] (j : A ⥤ E) (C : Type u) [Category.{v} C] : Prop where
  exists_lift (G : A ⥤ C) : S.IsModel G → ∃ r : E ⥤ C, IsDFunctor D r ∧ Nonempty (j ⋙ r ≅ G)
  bijective (r r' : E ⥤ C) : IsDFunctor D r → IsDFunctor D r' →
    Function.Bijective (fun τ : r ⟶ r' => whiskerLeft j τ)

/-- An isomorphism between the restrictions extends to an isomorphism. -/
theorem IsUniversalFor.exists_iso {A : Type u₀} [Category.{v₀} A]
    {S : Sketch.{w, t, v₀, u₀, ℓ} D A} {E : Type u₁} [Category.{v₁} E] {j : A ⥤ E} {C : Type u}
    [Category.{v} C] (h : IsUniversalFor S j C) {r r' : E ⥤ C} (hr : IsDFunctor D r)
    (hr' : IsDFunctor D r') (σ : j ⋙ r ≅ j ⋙ r') : ∃ τ : r ≅ r', whiskerLeft j τ.hom = σ.hom := by
  obtain ⟨τ, hτ⟩ := (h.bijective r r' hr hr').2 σ.hom
  obtain ⟨τ', hτ'⟩ := (h.bijective r' r hr' hr).2 σ.inv
  refine ⟨⟨τ, τ', (h.bijective r r hr hr).1 ?_, (h.bijective r' r' hr' hr').1 ?_⟩, hτ⟩
  · change whiskerLeft j τ ≫ whiskerLeft j τ' = 𝟙 _
    exact (congrArg₂ (· ≫ ·) hτ hτ').trans σ.hom_inv_id
  · change whiskerLeft j τ' ≫ whiskerLeft j τ = 𝟙 _
    exact (congrArg₂ (· ≫ ·) hτ' hτ).trans σ.inv_hom_id

/-- `j : A ⥤ E` is a universal model of `S`: the restriction along `j` is an
equivalence from the `D`-functors `E ⥤ C` to the models of `S` in `C`, for every `C` in `Cat_D`
whose objects and arrows are in the same universes as those of `E`. -/
structure IsUniversalModel {A : Type u₀} [Category.{v₀} A] (S : Sketch.{w, t, v₀, u₀, ℓ} D A)
    {E : Type u} [Category.{v} E] (j : A ⥤ E) : Prop where
  hasDLimits : HasDLimits D E
  isModel : S.IsModel j
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G : A ⥤ C) : S.IsModel G →
    ∃ r : E ⥤ C, IsDFunctor D r ∧ Nonempty (j ⋙ r ≅ G)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D j C

section Unique

variable {A : Type u₀} [Category.{v₀} A] {S : Sketch.{w, t, v₀, u₀, ℓ} D A} {E : Type u}
  [Category.{v} E] {j : A ⥤ E}

theorem IsUniversalModel.isUniversalFor (h : IsUniversalModel S j) (C : Type u) [Category.{v} C]
    [HasDLimits D C] : IsUniversalFor S j C :=
  ⟨h.exists_lift C, h.bijective C⟩

/-- A universal model is unique up to an equivalence compatible with the functors from `A`. -/
theorem IsUniversalModel.exists_equivalence (h : IsUniversalModel S j) {E' : Type u}
    [Category.{v} E'] {j' : A ⥤ E'} (h' : IsUniversalModel S j') :
    ∃ e : E ≌ E', Nonempty (j ⋙ e.functor ≅ j') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨c⟩⟩ := h.exists_lift E' j' h'.isModel
  obtain ⟨r', hr', ⟨c'⟩⟩ := h'.exists_lift E j h.isModel
  obtain ⟨η, -⟩ := (h.isUniversalFor E).exists_iso (r := 𝟭 E) (r' := r ⋙ r') (isDFunctor_id D E)
    (hr.comp D hr') (j.rightUnitor ≪≫ c'.symm ≪≫ isoWhiskerRight c.symm r' ≪≫
      Functor.associator _ _ _)
  obtain ⟨ε, -⟩ := (h'.isUniversalFor E').exists_iso (r := r' ⋙ r) (r' := 𝟭 E') (hr'.comp D hr)
    (isDFunctor_id D E') ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight c' r ≪≫ c ≪≫
      j'.rightUnitor.symm)
  exact ⟨CategoryTheory.Equivalence.mk r r' η ε, ⟨c⟩⟩

variable (D) in
/-- A free `D`-completion is a universal model of the sketch without conditions. -/
theorem isUniversalModel_none_iff : IsUniversalModel (Sketch.none.{w, t, v₀, u₀, ℓ} D A) j ↔
    IsFreeCompletion D j :=
  ⟨fun h => ⟨h.hasDLimits, fun C _ _ G => h.exists_lift C G (Sketch.isModel_none G), h.bijective⟩,
    fun h => ⟨h.hasDLimits, Sketch.isModel_none j, fun C _ _ G _ => h.exists_lift C G,
      h.bijective⟩⟩

end Unique

end

end LeanPool.FreeLimitCompletions
