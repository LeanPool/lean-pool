/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.Cores
public import LeanPool.FreeLimitCompletions.Presentation

/-!
# The steps, for the categories with a small presentation

For every class `D` of limits and colimits, small or not, the localisations, the equalisations and
the adjunctions of arrows exist for the categories with a small presentation, and give categories
with a small presentation. The data of a step are in some core of the category. The new conditions
are written on the core, or, for the adjunction of arrows, on the category obtained from it by
adding, for each arrow to adjoin, an object with two arrows, one of which is to be inverted
(`Spans`). The universal model of the resulting sketch exists by `exists_isUniversalModel_of_small`.

## Main results

* `HasSmallPresentation.exists_isCore`: every small family of objects is in a core;
* `HasSmallPresentation.exists_isDLocalisation`, `HasSmallPresentation.exists_isDEqualisation`,
  `HasSmallPresentation.exists_isArrowAdjunction`: the three steps;
* `hasRules_hasSmallPresentation`: the hypothesis `HasRules` for these categories.
-/

@[expose] public section

universe w t u v u₀ v₀ v₁ u₁

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

variable {D : ShapeClass.{w, t}}

/-! ## The adjunction of arrows -/

section Arrows

variable {R : Type u} [Category.{w} R] {κ : Type w}

/-- The category `R` with, for each `k`, a new object with arrows to `a k` and `b k`. -/
inductive Spans (_a _b : κ → R) : Type (max u w)
  /-- An object of `R`. -/
  | of (x : R)
  /-- A new object. -/
  | new (k : κ)

namespace Spans

variable {a b : κ → R}

/-- The arrows. -/
def Hom : Spans a b → Spans a b → Type w
  | of x, of y => x ⟶ y
  | of _, new _ => PEmpty
  | new k, of y => (a k ⟶ y) ⊕ (b k ⟶ y)
  | new k, new l => ULift (PLift (k = l))

/-- The composition. -/
def comp : ∀ {x y z : Spans a b}, Hom x y → Hom y z → Hom x z
  | of _, of _, of _, f, g => CategoryStruct.comp (obj := R) f g
  | new _, of _, of _, f, g =>
    Sum.map (CategoryStruct.comp (obj := R) · g) (CategoryStruct.comp (obj := R) · g) f
  | new _, new _, of _, f, g => f.down.down ▸ g
  | new _, new _, new _, f, g => ⟨⟨f.down.down.trans g.down.down⟩⟩
  | _, of _, new _, _, g => PEmpty.elim g
  | of _, new _, _, f, _ => PEmpty.elim f

instance : Category (Spans a b) where
  Hom := Hom
  id
    | of x => 𝟙 x
    | new _ => ⟨⟨rfl⟩⟩
  comp := comp
  id_comp {x y} f := by
    cases x <;> cases y
    · exact Category.id_comp (obj := R) f
    · exact PEmpty.elim f
    · rfl
    · rfl
  comp_id {x y} f := by
    cases x <;> cases y
    · exact Category.comp_id (obj := R) f
    · exact PEmpty.elim f
    · obtain f | f := f
      · exact congrArg Sum.inl (Category.comp_id f)
      · exact congrArg Sum.inr (Category.comp_id f)
    · rfl
  assoc {x y z t} f g h := by
    cases x <;> cases y <;> cases z <;> cases t <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | exact Category.assoc (obj := R) f g h
      | (obtain f | f := f
         · exact congrArg Sum.inl (Category.assoc f g h)
         · exact congrArg Sum.inr (Category.assoc f g h))
      | (obtain ⟨⟨rfl⟩⟩ := f; rfl)

/-- The inclusion of `R`. -/
def incl (a b : κ → R) : R ⥤ Spans a b where
  obj := of
  map f := f

/-- The new arrow to `a k`. -/
def fst (k : κ) : (new k : Spans a b) ⟶ of (a k) := Sum.inl (𝟙 (a k))

/-- The new arrow to `b k`. -/
def snd (k : κ) : (new k : Spans a b) ⟶ of (b k) := Sum.inr (𝟙 (b k))

theorem inl_eq {k : κ} {y : R} (f : a k ⟶ y) :
    (Sum.inl f : Hom (new k) (of y)) = (fst k ≫ (incl a b).map f : (new k : Spans a b) ⟶ of y) :=
  congrArg Sum.inl (Category.id_comp f).symm

theorem inr_eq {k : κ} {y : R} (f : b k ⟶ y) :
    (Sum.inr f : Hom (new k) (of y)) = (snd k ≫ (incl a b).map f : (new k : Spans a b) ⟶ of y) :=
  congrArg Sum.inr (Category.id_comp f).symm

variable {C : Type u} [Category.{w} C]

/-- The functor given by a functor on `R` and by arrows. -/
def desc (ψ : R ⥤ C) (β : ∀ k, ψ.obj (a k) ⟶ ψ.obj (b k)) : Spans a b ⥤ C where
  obj
    | of x => ψ.obj x
    | new k => ψ.obj (a k)
  map {x y} f := match x, y, f with
    | of _, of _, f => ψ.map f
    | new _, of _, .inl f => ψ.map f
    | new k, of _, .inr f => β k ≫ ψ.map f
    | new _, new _, f => eqToHom (by rw [f.down.down])
    | of _, new _, f => PEmpty.elim f
  map_id x := by
    cases x
    · exact ψ.map_id _
    · rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact ψ.map_comp _ _
      | (obtain f | f := f
         · exact ψ.map_comp f g
         · exact (congrArg (β _ ≫ ·) (ψ.map_comp f g)).trans (Category.assoc _ _ _).symm)
      | (obtain ⟨⟨rfl⟩⟩ := f; exact (Category.id_comp _).symm)

/-- The transformation given by its restriction to `R` and by its components at the new objects. -/
def homMk {G G' : Spans a b ⥤ C} (σ : incl a b ⋙ G ⟶ incl a b ⋙ G')
    (ν : ∀ k, G.obj (new k) ⟶ G'.obj (new k))
    (h₁ : ∀ k, ν k ≫ G'.map (fst k) = G.map (fst k) ≫ σ.app (a k))
    (h₂ : ∀ k, ν k ≫ G'.map (snd k) = G.map (snd k) ≫ σ.app (b k)) : G ⟶ G' where
  app
    | of x => σ.app x
    | new k => ν k
  naturality x y f := by
    let s (x : R) : G.obj (of x) ⟶ G'.obj (of x) := σ.app x
    let i {x y : R} (f : x ⟶ y) : (of x : Spans a b) ⟶ of y := f
    have hs {x y : R} (f : x ⟶ y) : G.map (i f) ≫ s y = s x ≫ G'.map (i f) := σ.naturality f
    have h₁ (k : κ) : ν k ≫ G'.map (fst k) = G.map (fst k) ≫ s (a k) := h₁ k
    have h₂ (k : κ) : ν k ≫ G'.map (snd k) = G.map (snd k) ≫ s (b k) := h₂ k
    cases x with
    | of x =>
      cases y with
      | of y => exact hs f
      | new l => exact PEmpty.elim f
    | new k =>
      cases y with
      | of y =>
        change G.map f ≫ s y = ν k ≫ G'.map f
        obtain f | f := f
        · have hf : (Sum.inl f : (new k : Spans a b) ⟶ of y) = fst k ≫ i f := inl_eq f
          rw [hf, G.map_comp, G'.map_comp, Category.assoc, hs, ← Category.assoc, ← h₁,
            Category.assoc]
        · have hf : (Sum.inr f : (new k : Spans a b) ⟶ of y) = snd k ≫ i f := inr_eq f
          rw [hf, G.map_comp, G'.map_comp, Category.assoc, hs, ← Category.assoc, ← h₂,
            Category.assoc]
      | new l =>
        obtain ⟨⟨rfl⟩⟩ := f
        change G.map (𝟙 _) ≫ ν k = ν k ≫ G'.map (𝟙 _)
        rw [G.map_id, G'.map_id, Category.id_comp, Category.comp_id]

instance [EssentiallySmall.{w} R] : EssentiallySmall.{w} (Spans a b) := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let q : SmallModel.{w} R ⊕ κ → Skeleton (Spans a b)
    | .inl x => toSkeleton (of ((equivSmallModel.{w} R).inverse.obj x))
    | .inr k => toSkeleton (new k)
  refine small_of_surjective (f := q) fun y => ?_
  obtain ⟨x | k, rfl⟩ := Quotient.mk_surjective y
  · exact ⟨.inl ((equivSmallModel.{w} R).functor.obj x), Quotient.sound
      ⟨(incl a b).mapIso ((equivSmallModel.{w} R).unitIso.app x).symm⟩⟩
  · exact ⟨.inr k, rfl⟩

end Spans

end Arrows

/-! ## Universal models -/

variable {D : ShapeClass.{w, w + 1}}

/-- The universal model of a small family of conditions on an essentially small category exists, and
has a small presentation. -/
theorem exists_isUniversalModel_hasSmallPresentation {B : Type u₀} [Category.{v₀} B]
    [EssentiallySmall.{w} B] (S : Sketch.{w, w + 1, v₀, u₀, w + 1} D B) [hL : Small.{w} S.cones.L]
    [hM : Small.{w} S.cones.M] : ∃ (R : Type (w + 1)) (_ : Category.{w} R) (j : B ⥤ R),
      IsUniversalModel S j ∧ HasSmallPresentation D R := by
  let e := equivSmallModel.{w} B
  have : Small.{w} (S.push e.functor).cones.L := hL
  have : Small.{w} (S.push e.functor).cones.M := hM
  obtain ⟨R, _, j, h, -⟩ := exists_isUniversalModel_of_small (S.push e.functor)
  have key (X : Type (w + 1)) [Category.{w} X] [HasDLimits D X] :
      IsUniversalFor S (e.functor ⋙ j) X := (h.isUniversalFor X).of_push
  exact ⟨R, _, e.functor ⋙ j, ⟨h.hasDLimits, (S.isModel_push_iff _ _).1 h.isModel,
    fun X _ _ => (key X).exists_lift, fun X _ _ => (key X).bijective⟩,
    _, _, _, j, hL, hM, h⟩

/-! ## The limits of a core as conditions -/

section CoreCones

variable (a : Set D.LimIndex) (b : Set D.ColimIndex) {P : Type u₁} [Category.{v₁} P]
  [EssentiallySmall.{w} P] [h : HasDLimits (D.subset a b) P] {B : Type u₀} [Category.{v₀} B]

/-- The images by `H : P ⥤ B` of the limits and the colimits of `P` with shapes in the subclass, for
the diagrams of a small model of `P`. -/
def coreCones (H : P ⥤ B) : ConeFamily.{w, w + 1, v₀, u₀, w + 1} D B where
  L := Σ i : a, (D.limShape i.val ⥤ SmallModel.{w} P)
  shapeL l := l.1.val
  diagL l := (l.2 ⋙ (equivSmallModel.{w} P).inverse) ⋙ H
  cone l :=
    have : HasLimitsOfShape (D.limShape l.1.val) P := h.hasLimitsOfShape l.1
    H.mapCone (limit.cone (l.2 ⋙ (equivSmallModel.{w} P).inverse))
  M := Σ i : b, (D.colimShape i.val ⥤ SmallModel.{w} P)
  shapeM l := l.1.val
  diagM l := (l.2 ⋙ (equivSmallModel.{w} P).inverse) ⋙ H
  cocone l :=
    have : HasColimitsOfShape (D.colimShape l.1.val) P := h.hasColimitsOfShape l.1
    H.mapCocone (colimit.cocone (l.2 ⋙ (equivSmallModel.{w} P).inverse))

variable {a b}

theorem small_coreCones_L (hs : (D.subset a b).IsSmall) (H : P ⥤ B) :
    Small.{w} (coreCones a b H).L :=
  have : Small.{w} a := hs.1
  inferInstanceAs (Small.{w} (Σ i : a, (D.limShape i.val ⥤ SmallModel.{w} P)))

theorem small_coreCones_M (hs : (D.subset a b).IsSmall) (H : P ⥤ B) :
    Small.{w} (coreCones a b H).M :=
  have : Small.{w} b := hs.2
  inferInstanceAs (Small.{w} (Σ i : b, (D.colimShape i.val ⥤ SmallModel.{w} P)))

theorem isModel_coreCones_iff {X : Type u} [Category.{v} X] {H : P ⥤ B} (G : B ⥤ X) :
    (coreCones a b H).IsModel G ↔ IsDFunctor (D.subset a b) (H ⋙ G) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i => ⟨fun {F} => ?_⟩, fun i => ⟨fun {F} => ?_⟩⟩
    · have := h.hasLimitsOfShape i
      have : PreservesLimit (F ⋙ (equivSmallModel.{w} P).functor ⋙
          (equivSmallModel.{w} P).inverse) (H ⋙ G) :=
        preservesLimit_of_preserves_limit_cone (limit.isLimit _)
          (h₁ ⟨i, F ⋙ (equivSmallModel.{w} P).functor⟩).some
      exact preservesLimit_of_iso_diagram (H ⋙ G)
        (isoWhiskerLeft F (equivSmallModel.{w} P).unitIso.symm)
    · have := h.hasColimitsOfShape i
      have : PreservesColimit (F ⋙ (equivSmallModel.{w} P).functor ⋙
          (equivSmallModel.{w} P).inverse) (H ⋙ G) :=
        preservesColimit_of_preserves_colimit_cocone (colimit.isColimit _)
          (h₂ ⟨i, F ⋙ (equivSmallModel.{w} P).functor⟩).some
      exact preservesColimit_of_iso_diagram (H ⋙ G)
        (isoWhiskerLeft F (equivSmallModel.{w} P).unitIso.symm)
  · intro hG
    refine ⟨fun ⟨i, F⟩ => ?_, fun ⟨i, F⟩ => ?_⟩
    · have : HasLimitsOfShape (D.limShape i.val) P := h.hasLimitsOfShape i
      have : PreservesLimitsOfShape (D.limShape i.val) (H ⋙ G) := hG.1 i
      have t := isLimitOfPreserves (H ⋙ G)
        (limit.isLimit (F ⋙ (equivSmallModel.{w} P).inverse))
      exact ⟨t⟩
    · have : HasColimitsOfShape (D.colimShape i.val) P := h.hasColimitsOfShape i
      have : PreservesColimitsOfShape (D.colimShape i.val) (H ⋙ G) := hG.2 i
      have t := isColimitOfPreserves (H ⋙ G)
        (colimit.isColimit (F ⋙ (equivSmallModel.{w} P).inverse))
      exact ⟨t⟩

end CoreCones

/-! ## The steps -/

section Steps

variable {R : Type (w + 1)} [Category.{w} R]

/-- Every small family of objects is in a core. -/
theorem HasSmallPresentation.exists_isCore (h : HasSmallPresentation D R) {κ : Type w}
    (X : κ → R) : ∃ (a : Set D.LimIndex) (b : Set D.ColimIndex) (P : ObjectProperty R),
      IsCore D a b P ∧ ∀ k, P (X k) := by
  obtain ⟨A, _, S, j, _, _, h⟩ := h
  have h₀ : (D.subset ∅ ∅).IsSmall :=
    ⟨inferInstanceAs (Small.{w} (∅ : Set _)), inferInstanceAs (Small.{w} (∅ : Set _))⟩
  obtain ⟨a, b, hs, -, -, ha, hb, hX⟩ := h.exists_generated h₀ X
  exact ⟨a, b, _, h.isCore_generated hs ha hb, hX⟩

variable {a : Set D.LimIndex} {b : Set D.ColimIndex} {P : ObjectProperty R}

/-- An isomorphism between the restrictions to a core extends. -/
theorem IsCore.exists_iso (hP : IsCore D a b P) {X : Type (w + 1)} [Category.{w} X]
    [HasDLimits D X] {r r' : R ⥤ X} (hr : IsDFunctor D r) (hr' : IsDFunctor D r')
    (σ : P.ι ⋙ r ≅ P.ι ⋙ r') : ∃ τ : r ≅ r', whiskerLeft P.ι τ.hom = σ.hom := by
  obtain ⟨τ, hτ⟩ := (hP.bijective X r r' hr hr').2 σ.hom
  obtain ⟨τ', hτ'⟩ := (hP.bijective X r' r hr' hr).2 σ.inv
  refine ⟨⟨τ, τ', (hP.bijective X r r hr hr).1 ?_, (hP.bijective X r' r' hr' hr').1 ?_⟩, hτ⟩
  · change whiskerLeft P.ι τ ≫ whiskerLeft P.ι τ' = 𝟙 _
    exact (congrArg₂ (· ≫ ·) hτ hτ').trans σ.hom_inv_id
  · change whiskerLeft P.ι τ' ≫ whiskerLeft P.ι τ = 𝟙 _
    exact (congrArg₂ (· ≫ ·) hτ' hτ).trans σ.inv_hom_id

/-- The universal model of conditions on a core, as a functor on the whole category. -/
theorem IsCore.exists_lift_model (hP : IsCore D a b P)
    {S : Sketch.{w, w + 1, w, w + 1, w + 1} D P.FullSubcategory}
    (hS : ∀ (X : Type (w + 1)) [Category.{w} X] (G : P.FullSubcategory ⥤ X), S.IsModel G →
      IsDFunctor (D.subset a b) G)
    {R' : Type (w + 1)} [Category.{w} R'] {j : P.FullSubcategory ⥤ R'}
    (h : IsUniversalModel S j) : ∃ F : R ⥤ R', IsDFunctor D F ∧ Nonempty (P.ι ⋙ F ≅ j) ∧
      (∀ (X : Type (w + 1)) [Category.{w} X] [HasDLimits D X] (ψ : R ⥤ X), IsDFunctor D ψ →
        S.IsModel (P.ι ⋙ ψ) → ∃ r : R' ⥤ X, IsDFunctor D r ∧ Nonempty (F ⋙ r ≅ ψ)) ∧
      ∀ (X : Type (w + 1)) [Category.{w} X] [HasDLimits D X], WhiskerBijective D F X := by
  have := h.hasDLimits
  obtain ⟨F, hF, ⟨c⟩⟩ := hP.exists_lift R' j (hS R' j h.isModel)
  refine ⟨F, hF, ⟨c⟩, fun X _ _ ψ hψ hm => ?_, fun X _ _ r r' hr hr' => ?_⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X _ hm
    obtain ⟨τ, -⟩ := hP.exists_iso (hF.comp D hr) hψ (isoWhiskerRight c r ≪≫ e)
    exact ⟨r, hr, ⟨τ⟩⟩
  · exact (Function.Bijective.of_comp_iff' (hP.bijective X (F ⋙ r) (F ⋙ r') (hF.comp D hr)
      (hF.comp D hr')) _).1 (((h.isUniversalFor X).of_iso c.symm).bijective r r' hr hr')

/-- The localisations of the categories with a small presentation. -/
theorem HasSmallPresentation.exists_isDLocalisation (h : HasSmallPresentation D R) {κ : Type w}
    (s : κ → Arrow R) : ∃ (R' : Type (w + 1)) (_ : Category.{w} R') (F : R ⥤ R'),
      HasSmallPresentation D R' ∧ IsDLocalisation D s F := by
  obtain ⟨a, b, P, hP, hX⟩ := h.exists_isCore (Sum.elim (fun k => (s k).left) fun k => (s k).right)
  have := hP.essentiallySmall
  have := hP.hasDLimits
  let s' (k : κ) : (⟨_, hX (.inl k)⟩ : P.FullSubcategory) ⟶ ⟨_, hX (.inr k)⟩ :=
    ObjectProperty.homMk (s k).hom
  let S : Sketch D P.FullSubcategory := ⟨coreCones a b (𝟭 _),
    fun _ _ f => ∃ k, Arrow.mk f = Arrow.mk (s' k), fun _ _ _ _ => False⟩
  have hS (X : Type (w + 1)) [Category.{w} X] (G : P.FullSubcategory ⥤ X) :
      S.IsModel G ↔ IsDFunctor (D.subset a b) G ∧ ∀ k, IsIso (G.map (s' k)) := by
    refine ⟨fun h => ⟨(isModel_coreCones_iff G).1 h.cones, fun k => h.inv _ ⟨k, rfl⟩⟩,
      fun h => ⟨(isModel_coreCones_iff G).2 h.1, ?_, fun _ _ hf => hf.elim⟩⟩
    rintro x y f ⟨k, hk⟩
    cases hk
    exact h.2 k
  have : Small.{w} S.cones.L := small_coreCones_L hP.small _
  have : Small.{w} S.cones.M := small_coreCones_M hP.small _
  obtain ⟨R', _, j, hj, hR'⟩ := exists_isUniversalModel_hasSmallPresentation S
  obtain ⟨F, hF, ⟨c⟩, h₁, h₂⟩ := hP.exists_lift_model (fun X _ G hG => ((hS X G).1 hG).1) hj
  exact ⟨R', _, F, hR', hj.hasDLimits, hF, fun k =>
    (NatIso.isIso_map_iff c (s' k)).2 (((hS R' j).1 hj.isModel).2 k),
    fun X _ _ ψ hψ hs => h₁ X ψ hψ ((hS X _).2 ⟨hP.isDFunctor_ι.comp _ hψ.subset, hs⟩), h₂⟩

/-- The equalisations of the categories with a small presentation. -/
theorem HasSmallPresentation.exists_isDEqualisation (h : HasSmallPresentation D R) {κ : Type w}
    {x y : κ → R} (f g : ∀ k, x k ⟶ y k) :
    ∃ (R' : Type (w + 1)) (_ : Category.{w} R') (F : R ⥤ R'),
      HasSmallPresentation D R' ∧ IsDEqualisation D f g F := by
  obtain ⟨a, b, P, hP, hX⟩ := h.exists_isCore (Sum.elim x y)
  have := hP.essentiallySmall
  have := hP.hasDLimits
  let f' (k : κ) : (⟨_, hX (.inl k)⟩ : P.FullSubcategory) ⟶ ⟨_, hX (.inr k)⟩ :=
    ObjectProperty.homMk (f k)
  let g' (k : κ) : (⟨_, hX (.inl k)⟩ : P.FullSubcategory) ⟶ ⟨_, hX (.inr k)⟩ :=
    ObjectProperty.homMk (g k)
  let S : Sketch D P.FullSubcategory := ⟨coreCones a b (𝟭 _), fun _ _ _ => False,
    fun _ _ p q => ∃ k, Arrow.mk p = Arrow.mk (f' k) ∧ Arrow.mk q = Arrow.mk (g' k)⟩
  have hS (X : Type (w + 1)) [Category.{w} X] (G : P.FullSubcategory ⥤ X) :
      S.IsModel G ↔ IsDFunctor (D.subset a b) G ∧ ∀ k, G.map (f' k) = G.map (g' k) := by
    refine ⟨fun h => ⟨(isModel_coreCones_iff G).1 h.cones, fun k => h.rel _ _ ⟨k, rfl, rfl⟩⟩,
      fun h => ⟨(isModel_coreCones_iff G).2 h.1, fun _ hf => hf.elim, ?_⟩⟩
    rintro x y p q ⟨k, hp, hq⟩
    cases hp
    cases eq_of_heq (heq_of_mk_eq hq)
    exact h.2 k
  have : Small.{w} S.cones.L := small_coreCones_L hP.small _
  have : Small.{w} S.cones.M := small_coreCones_M hP.small _
  obtain ⟨R', _, j, hj, hR'⟩ := exists_isUniversalModel_hasSmallPresentation S
  obtain ⟨F, hF, ⟨c⟩, h₁, h₂⟩ := hP.exists_lift_model (fun X _ G hG => ((hS X G).1 hG).1) hj
  refine ⟨R', _, F, hR', hj.hasDLimits, hF, fun k => ?_,
    fun X _ _ ψ hψ hs => h₁ X ψ hψ ((hS X _).2 ⟨hP.isDFunctor_ι.comp _ hψ.subset, hs⟩), h₂⟩
  have e₁ := c.hom.naturality (f' k)
  have e₂ := c.hom.naturality (g' k)
  rw [((hS R' j).1 hj.isModel).2 k, ← e₂] at e₁
  exact (cancel_mono (c.hom.app _)).1 e₁

/-- The adjunctions of arrows to the categories with a small presentation. -/
theorem HasSmallPresentation.exists_isArrowAdjunction (h : HasSmallPresentation D R) {κ : Type w}
    (x y : κ → R) : ∃ (R' : Type (w + 1)) (_ : Category.{w} R') (F : R ⥤ R')
      (γ : ∀ k, F.obj (x k) ⟶ F.obj (y k)),
      HasSmallPresentation D R' ∧ IsArrowAdjunction D x y F γ := by
  obtain ⟨a, b, P, hP, hX⟩ := h.exists_isCore (Sum.elim x y)
  have := hP.essentiallySmall
  have := hP.hasDLimits
  let x' (k : κ) : P.FullSubcategory := ⟨x k, hX (.inl k)⟩
  let y' (k : κ) : P.FullSubcategory := ⟨y k, hX (.inr k)⟩
  let S : Sketch D (Spans x' y') := ⟨coreCones a b (Spans.incl x' y'),
    fun _ _ f => ∃ k, Arrow.mk f = Arrow.mk (Spans.fst (a := x') (b := y') k),
    fun _ _ _ _ => False⟩
  have hS (X : Type (w + 1)) [Category.{w} X] (G : Spans x' y' ⥤ X) : S.IsModel G ↔
      IsDFunctor (D.subset a b) (Spans.incl x' y' ⋙ G) ∧
        ∀ k, IsIso (G.map (Spans.fst (a := x') (b := y') k)) := by
    refine ⟨fun h => ⟨(isModel_coreCones_iff G).1 h.cones, fun k => h.inv _ ⟨k, rfl⟩⟩,
      fun h => ⟨(isModel_coreCones_iff G).2 h.1, ?_, fun _ _ hf => hf.elim⟩⟩
    rintro x y f ⟨k, hk⟩
    cases hk
    exact h.2 k
  have : Small.{w} S.cones.L := small_coreCones_L hP.small _
  have : Small.{w} S.cones.M := small_coreCones_M hP.small _
  obtain ⟨R', _, j, hj, hR'⟩ := exists_isUniversalModel_hasSmallPresentation S
  have := hj.hasDLimits
  have hfst := ((hS R' j).1 hj.isModel).2
  obtain ⟨F, hF, ⟨c⟩⟩ := hP.exists_lift R' (Spans.incl x' y' ⋙ j) ((hS R' j).1 hj.isModel).1
  let γ' (k : κ) : j.obj (.of (x' k)) ⟶ j.obj (.of (y' k)) :=
    inv (j.map (Spans.fst k)) ≫ j.map (Spans.snd k)
  let cf (p : P.FullSubcategory) : F.obj p.obj ⟶ j.obj (.of p) := c.hom.app p
  let ci (p : P.FullSubcategory) : j.obj (.of p) ⟶ F.obj p.obj := c.inv.app p
  have hfi (p : P.FullSubcategory) : cf p ≫ ci p = 𝟙 _ := c.hom_inv_id_app p
  have hif (p : P.FullSubcategory) : ci p ≫ cf p = 𝟙 _ := c.inv_hom_id_app p
  have hepi (p : P.FullSubcategory) : IsIso (cf p) := ⟨ci p, hfi p, hif p⟩
  let γ (k : κ) : F.obj (x k) ⟶ F.obj (y k) := cf (x' k) ≫ γ' k ≫ ci (y' k)
  have hγ (k : κ) : γ k ≫ cf (y' k) = cf (x' k) ≫ γ' k := by
    change (cf (x' k) ≫ γ' k ≫ ci (y' k)) ≫ cf (y' k) = _
    rw [Category.assoc, Category.assoc, hif, Category.comp_id]
  refine ⟨R', _, F, γ, hR', hj.hasDLimits, hF, fun X _ _ ψ β hψ => ?_,
    fun X _ _ r r' hr hr' σ τ hστ => ?_, fun X _ _ r r' σ hr hr' hσ => ?_⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift X (Spans.desc (P.ι ⋙ ψ) β)
      ((hS X _).2 ⟨hP.isDFunctor_ι.comp _ hψ.subset, fun k => by
        change IsIso ((P.ι ⋙ ψ).map (𝟙 (x' k)))
        infer_instance⟩)
    obtain ⟨τ, hτ⟩ := hP.exists_iso (hF.comp D hr) hψ
      (isoWhiskerRight c r ≪≫ isoWhiskerLeft (Spans.incl x' y') e)
    let ε (p : P.FullSubcategory) : r.obj (j.obj (.of p)) ⟶ ψ.obj p.obj := e.hom.app (.of p)
    have hτ' (p : P.FullSubcategory) : τ.hom.app p.obj = r.map (cf p) ≫ ε p :=
      NatTrans.congr_app hτ p
    refine ⟨r, τ, hr, fun k => ?_⟩
    let ε₀ : r.obj (j.obj (.new k)) ⟶ ψ.obj (x k) := e.hom.app (.new k)
    have h₁ : r.map (j.map (Spans.fst k)) ≫ ε (x' k) = ε₀ :=
      (e.hom.naturality (Spans.fst (a := x') (b := y') k)).trans
        ((congrArg (ε₀ ≫ ·) (ψ.map_id (x k))).trans (Category.comp_id _))
    have h₂ : r.map (j.map (Spans.snd k)) ≫ ε (y' k) = ε₀ ≫ β k :=
      (e.hom.naturality (Spans.snd (a := x') (b := y') k)).trans (congrArg (ε₀ ≫ ·)
        ((congrArg (β k ≫ ·) (ψ.map_id (y k))).trans (Category.comp_id _)))
    have h₃ : r.map (γ' k) ≫ ε (y' k) = ε (x' k) ≫ β k := by
      rw [r.map_comp, r.map_inv, Category.assoc, IsIso.inv_comp_eq, h₂, ← h₁, Category.assoc]
    have hx : τ.hom.app (x k) = _ := hτ' (x' k)
    have hy : τ.hom.app (y k) = _ := hτ' (y' k)
    rw [hx, hy]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← h₃, ← Category.assoc, ← Category.assoc, ← r.map_comp, ← r.map_comp, hγ]
  · refine (hj.bijective X r r' hr hr').1 (NatTrans.ext (funext fun z => ?_))
    have key (p : P.FullSubcategory) : σ.app (j.obj (.of p)) = τ.app (j.obj (.of p)) := by
      have h₁ : σ.app (F.obj p.obj) = τ.app (F.obj p.obj) := NatTrans.congr_app hστ p.obj
      rw [← cancel_epi (r.map (cf p))]
      exact (σ.naturality (cf p)).trans ((congrArg (· ≫ _) h₁).trans
        (τ.naturality (cf p)).symm)
    cases z with
    | of p => exact key p
    | new k =>
      change σ.app _ = τ.app _
      rw [← cancel_mono (r'.map (j.map (Spans.fst k))), ← σ.naturality, ← τ.naturality, key]
  · let σ₀ : Spans.incl x' y' ⋙ j ⋙ r ⟶ Spans.incl x' y' ⋙ j ⋙ r' :=
      whiskerRight c.inv r ≫ whiskerLeft P.ι σ ≫ whiskerRight c.hom r'
    let s (p : P.FullSubcategory) : r.obj (j.obj (.of p)) ⟶ r'.obj (j.obj (.of p)) := σ₀.app p
    let σ₁ (p : P.FullSubcategory) : r.obj (F.obj p.obj) ⟶ r'.obj (F.obj p.obj) := σ.app p.obj
    have hσ₀ (p : P.FullSubcategory) : r.map (cf p) ≫ s p = σ₁ p ≫ r'.map (cf p) := by
      change r.map (cf p) ≫ r.map (ci p) ≫ σ₁ p ≫ r'.map (cf p) = _
      rw [← Category.assoc, ← r.map_comp, hfi, r.map_id, Category.id_comp]
    have hσ' (k : κ) : r.map (γ k) ≫ σ₁ (y' k) = σ₁ (x' k) ≫ r'.map (γ k) := hσ k
    have hγσ (k : κ) : r.map (γ' k) ≫ s (y' k) = s (x' k) ≫ r'.map (γ' k) := by
      rw [← cancel_epi (r.map (cf (x' k))), ← Category.assoc, ← r.map_comp, ← hγ,
        r.map_comp, Category.assoc, hσ₀, ← Category.assoc, hσ' k, Category.assoc, ← r'.map_comp,
        hγ, r'.map_comp, ← Category.assoc, ← hσ₀, Category.assoc]
    let σ' : j ⋙ r ⟶ j ⋙ r' := Spans.homMk σ₀
      (fun k => r.map (j.map (Spans.fst k)) ≫ s (x' k) ≫ inv (r'.map (j.map (Spans.fst k))))
      (fun k => by
        change (_ ≫ _ ≫ _) ≫ r'.map (j.map (Spans.fst k)) = _ ≫ s (x' k)
        rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rfl)
      (fun k => by
        have := hγσ k
        rw [r.map_comp, r'.map_comp, r.map_inv, r'.map_inv, Category.assoc,
          IsIso.inv_comp_eq] at this
        change (_ ≫ _ ≫ _) ≫ r'.map (j.map (Spans.snd k)) = _ ≫ s (y' k)
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans this.symm))
    obtain ⟨τ, hτ⟩ := (hj.bijective X r r' hr hr').2 σ'
    refine ⟨τ, (hP.bijective X (F ⋙ r) (F ⋙ r') (hF.comp D hr) (hF.comp D hr')).1
      (NatTrans.ext (funext fun p => ?_))⟩
    have h₁ : τ.app (j.obj (.of p)) = s p := NatTrans.congr_app hτ (.of p)
    change τ.app (F.obj p.obj) = σ₁ p
    rw [← cancel_mono (r'.map (cf p)), ← hσ₀, ← h₁]
    exact (τ.naturality (cf p)).symm

variable (D) in
/-- The free completions of the small sets have a small presentation. -/
theorem exists_isFreeCompletion_hasSmallPresentation (I : Type w) :
    ∃ (E : Type (w + 1)) (_ : Category.{w} E) (j : Discrete I ⥤ E),
      HasSmallPresentation D E ∧ IsFreeCompletion D j := by
  let S : Sketch.{w, w + 1, w, w, w + 1} D (Discrete I) :=
    ⟨ConeFamily.none _ _, fun _ _ _ => False, fun _ _ _ _ => False⟩
  have : Small.{w} S.cones.L := inferInstanceAs (Small.{w} PEmpty)
  have : Small.{w} S.cones.M := inferInstanceAs (Small.{w} PEmpty)
  obtain ⟨E, _, j, h, hE⟩ := exists_isUniversalModel_hasSmallPresentation S
  exact ⟨E, _, j, hE, h.hasDLimits, fun C _ _ G => h.exists_lift C G
    ⟨⟨fun l => l.elim, fun m => m.elim⟩, fun _ hf => hf.elim, fun _ _ hf => hf.elim⟩,
    h.bijective⟩

variable (D) in
/-- For every class `D`, the free completions of the small sets exist and have a small presentation;
for the categories with a small presentation, the adjunctions of arrows, the equalisations and the
localisations exist and have a small presentation. -/
theorem hasRules_hasSmallPresentation :
    HasRules.{w, w + 1, w + 1, w} D (fun R _ => HasSmallPresentation D R) where
  freeCompletion := exists_isFreeCompletion_hasSmallPresentation D
  arrowAdjunction _ _ _ x y h := h.exists_isArrowAdjunction x y
  equalisation _ _ _ _ _ f g h := h.exists_isDEqualisation f g
  localisation _ _ _ s h := h.exists_isDLocalisation s

end Steps

end

end LeanPool.FreeLimitCompletions
