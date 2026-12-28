/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.BasicGenerates
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Categories given by a small presentation are algebraic

Let `A` be a small category, with a small family of cones and cocones with types in `D`. A functor
`j : A ⥤ R` presents `R` if the `D`-functors `R ⥤ C` are the functors `A ⥤ C` that send the given
cones to limits and the given cocones to colimits. Then the family of the objects `j x` is basic.
The category `R` is obtained from the free completion of the set of the objects of `A` in three
steps: adjoin the arrows of `A`; make the composites and the identities equal to the given ones;
invert the comparison arrows of the given cones and cocones.

The steps are supposed to exist in a class `Good` of categories (`HasRules`). This hypothesis is
proved in `LeanPool.FreeLimitCompletions.Rules`.

## Main results

* `IsPresentedBy.isDBasic`: the theorem;
* `isDBasic_of_small`: if `D` is small, a small category with the limits and colimits of `D` is
  algebraic.
-/

@[expose] public section

universe w t u v u₀ v₀ ℓ

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

/-! ## The rules -/

/-- The free constructions exist for the categories satisfying `Good`, and give categories
satisfying `Good`: free completions of small sets, adjunctions of arrows, equalisations,
localisations. -/
structure HasRules (D : ShapeClass.{w, t}) (Good : ∀ (R : Type u) [Category.{v} R], Prop) :
    Prop where
  freeCompletion (I : Type w) :
    ∃ (R : Type u) (_ : Category.{v} R) (j : Discrete I ⥤ R), Good R ∧ IsFreeCompletion D j
  arrowAdjunction (R : Type u) [Category.{v} R] (κ : Type w) (a b : κ → R) : Good R →
    ∃ (R' : Type u) (_ : Category.{v} R') (F : R ⥤ R') (γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)),
      Good R' ∧ IsArrowAdjunction D a b F γ
  equalisation (R : Type u) [Category.{v} R] (κ : Type w) (a b : κ → R) (f g : ∀ k, a k ⟶ b k) :
    Good R → ∃ (R' : Type u) (_ : Category.{v} R') (F : R ⥤ R'), Good R' ∧ IsDEqualisation D f g F
  localisation (R : Type u) [Category.{v} R] (κ : Type w) (s : κ → Arrow R) : Good R →
    ∃ (R' : Type u) (_ : Category.{v} R') (F : R ⥤ R'), Good R' ∧ IsDLocalisation D s F

/-! ## Presentations -/

variable {D : ShapeClass.{w, t}}

section Models

variable {A : Type u₀} [Category.{v₀} A] (S : ConeFamily.{w, t, v₀, u₀, ℓ} D A)

/-- `j : A ⥤ R` presents `R` by the cones and cocones `S`: the `D`-functors `R ⥤ C` are, by
restriction, the models of `S` in `C`. -/
structure IsPresentedBy {R : Type u} [Category.{v} R] (j : A ⥤ R) : Prop where
  hasDLimits : HasDLimits D R
  isModel : S.IsModel j
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G : A ⥤ C) : S.IsModel G →
    ∃ r : R ⥤ C, IsDFunctor D r ∧ Nonempty (j ⋙ r ≅ G)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D j C

variable {R₂ : Type u} [Category.{v} R₂] (E : A ⥤ R₂) [HasDLimits D R₂]

instance (k : D.LimIndex) : HasLimitsOfShape (D.limShape k) R₂ := HasDLimits.hasLimitsOfShape k

instance (k : D.ColimIndex) : HasColimitsOfShape (D.colimShape k) R₂ :=
  HasDLimits.hasColimitsOfShape k

/-- The comparison arrows of the given cones and cocones. -/
def comparison : S.L ⊕ S.M → Arrow R₂
  | .inl l => Arrow.mk (limit.lift _ (E.mapCone (S.cone l)))
  | .inr m => Arrow.mk (colimit.desc _ (E.mapCocone (S.cocone m)))

/-- A `D`-functor inverts the comparison arrows if and only if the composite is a model. -/
theorem isModel_iff {C : Type u} [Category.{v} C] {F : R₂ ⥤ C} (hF : IsDFunctor D F) :
    S.IsModel (E ⋙ F) ↔ ∀ k, IsIso (F.map (comparison S E k).hom) := by
  have hl (l : S.L) : Nonempty (IsLimit ((E ⋙ F).mapCone (S.cone l))) ↔
      IsIso (F.map (comparison S E (.inl l)).hom) := by
    have := hF.1 (S.shapeL l)
    let t : IsLimit (F.mapCone (limit.cone (S.diagL l ⋙ E))) :=
      isLimitOfPreserves F (limit.isLimit _)
    have e : F.map (limit.lift _ (E.mapCone (S.cone l))) =
        t.lift (F.mapCone (E.mapCone (S.cone l))) := by
      refine t.hom_ext (fun k => ?_)
      rw [t.fac]
      change F.map (limit.lift _ (E.mapCone (S.cone l))) ≫ F.map (limit.π _ k) = _
      rw [← F.map_comp, limit.lift_π]
      rfl
    change _ ↔ IsIso (F.map (limit.lift _ (E.mapCone (S.cone l))))
    rw [e]
    exact ⟨fun ⟨h⟩ => (IsLimit.nonempty_isLimit_iff_isIso_lift t).1 ⟨h⟩,
      fun h => (IsLimit.nonempty_isLimit_iff_isIso_lift t).2 h⟩
  have hm (m : S.M) : Nonempty (IsColimit ((E ⋙ F).mapCocone (S.cocone m))) ↔
      IsIso (F.map (comparison S E (.inr m)).hom) := by
    have := hF.2 (S.shapeM m)
    let t : IsColimit (F.mapCocone (colimit.cocone (S.diagM m ⋙ E))) :=
      isColimitOfPreserves F (colimit.isColimit _)
    have e : F.map (colimit.desc _ (E.mapCocone (S.cocone m))) =
        t.desc (F.mapCocone (E.mapCocone (S.cocone m))) := by
      refine t.hom_ext (fun k => ?_)
      rw [t.fac]
      change F.map (colimit.ι _ k) ≫ F.map (colimit.desc _ (E.mapCocone (S.cocone m))) = _
      rw [← F.map_comp, colimit.ι_desc]
      rfl
    change _ ↔ IsIso (F.map (colimit.desc _ (E.mapCocone (S.cocone m))))
    rw [e]
    exact ⟨fun ⟨h⟩ => (IsColimit.nonempty_isColimit_iff_isIso_desc t).1 ⟨h⟩,
      fun h => (IsColimit.nonempty_isColimit_iff_isIso_desc t).2 h⟩
  constructor
  · rintro ⟨h, h'⟩ (l | m)
    · exact (hl l).1 (h l)
    · exact (hm m).1 (h' m)
  · exact fun h => ⟨fun l => (hl l).2 (h _), fun m => (hm m).2 (h _)⟩

end Models

variable {A : Type w} [SmallCategory A] (S : ConeFamily.{w, t, w, w, w} D A)

/-! ## The stages -/

section Stages

/-- The index of the arrows to adjoin. -/
abbrev Arr (A : Type w) [SmallCategory A] : Type w := Σ (p : A × A), (p.1 ⟶ p.2)

/-- The index of the equalities to impose: the identities and the composites. -/
abbrev Eqs (A : Type w) [SmallCategory A] : Type w :=
  A ⊕ Σ (p : A × A × A), (p.1 ⟶ p.2.1) × (p.2.1 ⟶ p.2.2)

variable {R₀ R₁ R₂ R₃ : Type u} [Category.{v} R₀] [Category.{v} R₁] [Category.{v} R₂]
  [Category.{v} R₃] {j₀ : Discrete A ⥤ R₀} {F₁ : R₀ ⥤ R₁}
  (γ : ∀ k : Arr A, F₁.obj (j₀.obj ⟨k.1.1⟩) ⟶ F₁.obj (j₀.obj ⟨k.1.2⟩))

/-- The adjoined arrow. -/
abbrev new {x y : A} (f : x ⟶ y) : F₁.obj (j₀.obj ⟨x⟩) ⟶ F₁.obj (j₀.obj ⟨y⟩) := γ ⟨(x, y), f⟩

/-- The source of an equality. -/
@[reducible]
def eqSrc (j₀ : Discrete A ⥤ R₀) (F₁ : R₀ ⥤ R₁) : Eqs A → R₁
  | .inl x => F₁.obj (j₀.obj ⟨x⟩)
  | .inr k => F₁.obj (j₀.obj ⟨k.1.1⟩)

/-- The target of an equality. -/
@[reducible]
def eqTgt (j₀ : Discrete A ⥤ R₀) (F₁ : R₀ ⥤ R₁) : Eqs A → R₁
  | .inl x => F₁.obj (j₀.obj ⟨x⟩)
  | .inr k => F₁.obj (j₀.obj ⟨k.1.2.2⟩)

/-- The left hand side of an equality. -/
def eqLhs : ∀ k : Eqs A, eqSrc j₀ F₁ k ⟶ eqTgt j₀ F₁ k
  | .inl x => new γ (𝟙 x)
  | .inr k => new γ (k.2.1 ≫ k.2.2)

/-- The right hand side of an equality. -/
def eqRhs : ∀ k : Eqs A, eqSrc j₀ F₁ k ⟶ eqTgt j₀ F₁ k
  | .inl _ => 𝟙 _
  | .inr k => new γ k.2.1 ≫ new γ k.2.2

variable {F₂ : R₁ ⥤ R₂}

/-- The functor `A ⥤ R₂` at the third stage. -/
@[simps]
def stageFunctor (h : ∀ k, F₂.map (eqLhs γ k) = F₂.map (eqRhs γ k)) : A ⥤ R₂ where
  obj x := F₂.obj (F₁.obj (j₀.obj ⟨x⟩))
  map f := F₂.map (new γ f)
  map_id x := (h (.inl x)).trans (F₂.map_id _)
  map_comp {x y z} f g := (h (.inr ⟨(x, y, z), (f, g)⟩)).trans (F₂.map_comp _ _)

variable [HasDLimits D R₂]

variable {F₃ : R₂ ⥤ R₃} (hj : IsFreeCompletion D j₀)
  (hF₁ : IsArrowAdjunction D (fun k : Arr A => j₀.obj ⟨k.1.1⟩) (fun k : Arr A => j₀.obj ⟨k.1.2⟩)
    F₁ γ)
  (hF₂ : IsDEqualisation D (eqLhs γ) (eqRhs γ) F₂)
  (hF₃ : IsDLocalisation D (comparison S (stageFunctor γ hF₂.map_eq)) F₃)

include hj hF₁ hF₃

theorem stage_exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G : A ⥤ C)
    (hG : S.IsModel G) :
    ∃ r : R₃ ⥤ C, IsDFunctor D r ∧ Nonempty ((stageFunctor γ hF₂.map_eq ⋙ F₃) ⋙ r ≅ G) := by
  obtain ⟨r₀, h₀, ⟨e₀⟩⟩ := hj.exists_lift C (Discrete.functor G.obj)
  let θ (x : A) : r₀.obj (j₀.obj ⟨x⟩) ≅ G.obj x := e₀.app ⟨x⟩
  obtain ⟨r₁, e₁, h₁, he₁⟩ := hF₁.exists_lift C r₀
    (fun k => (θ k.1.1).hom ≫ G.map k.2 ≫ (θ k.1.2).inv) h₀
  let ω (x : A) : r₁.obj (F₁.obj (j₀.obj ⟨x⟩)) ≅ G.obj x := e₁.app _ ≪≫ θ x
  have hω {x y : A} (f : x ⟶ y) : r₁.map (new γ f) ≫ (ω y).hom = (ω x).hom ≫ G.map f := by
    have h := he₁ ⟨(x, y), f⟩
    change r₁.map (new γ f) ≫ e₁.hom.app _ ≫ (θ y).hom = (e₁.hom.app _ ≫ (θ x).hom) ≫ G.map f
    rw [← Category.assoc]
    refine (congrArg (· ≫ (θ y).hom) h).trans ?_
    simp
  obtain ⟨r₂, h₂, ⟨e₂⟩⟩ := hF₂.exists_lift C r₁ h₁ (fun k => by
    rcases k with x | ⟨⟨x, y, z⟩, f, g⟩
    · rw [← cancel_mono (ω x).hom]
      refine (hω (𝟙 x)).trans ?_
      rw [G.map_id, Category.comp_id]
      exact ((congrArg (· ≫ (ω x).hom) (r₁.map_id _)).trans (Category.id_comp _)).symm
    · rw [← cancel_mono (ω z).hom]
      refine (hω (f ≫ g)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ (ω z).hom) (r₁.map_comp (new γ f) (new γ g))).symm
      rw [Category.assoc, hω, ← Category.assoc, hω, G.map_comp, Category.assoc])
  let e : stageFunctor γ hF₂.map_eq ⋙ r₂ ≅ G := NatIso.ofComponents
    (fun x => e₂.app _ ≪≫ ω x) (fun {x y} f => by
      change r₂.map (F₂.map (new γ f)) ≫ e₂.hom.app _ ≫ (ω y).hom =
        (e₂.hom.app _ ≫ (ω x).hom) ≫ G.map f
      rw [Category.assoc, ← hω, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ (ω y).hom) (e₂.hom.naturality (new γ f)))
  obtain ⟨r₃, h₃, ⟨e₃⟩⟩ := hF₃.exists_lift C r₂ h₂
    ((isModel_iff S _ h₂).1 (hG.of_iso e.symm))
  exact ⟨r₃, h₃, ⟨Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ e₃ ≪≫ e⟩⟩

theorem stage_bijective (C : Type u) [Category.{v} C] [HasDLimits D C] :
    WhiskerBijective D (stageFunctor γ hF₂.map_eq ⋙ F₃) C := by
  intro r r' hr hr'
  have h₂ := hF₃.isDFunctor.comp D hr
  have h₂' := hF₃.isDFunctor.comp D hr'
  have h₁ := hF₂.isDFunctor.comp D h₂
  have h₁' := hF₂.isDFunctor.comp D h₂'
  have h₀ := hF₁.isDFunctor.comp D h₁
  have h₀' := hF₁.isDFunctor.comp D h₁'
  constructor
  · intro τ τ' h
    refine (hF₃.bijective C r r' hr hr').1 ?_
    refine (hF₂.bijective C _ _ h₂ h₂').1 ?_
    refine hF₁.injective C _ _ h₁ h₁' ?_
    refine (hj.bijective C _ _ h₀ h₀').1 ?_
    ext ⟨x⟩
    exact congrArg (fun t => NatTrans.app t x) h
  · intro σ
    obtain ⟨τ₀, hτ₀⟩ := (hj.bijective C _ _ h₀ h₀').2 (Discrete.natTrans fun x => σ.app x.as)
    have h₀ (x : A) : τ₀.app (j₀.obj ⟨x⟩) = σ.app x := congrArg (fun t => NatTrans.app t ⟨x⟩) hτ₀
    obtain ⟨τ₁, hτ₁⟩ := hF₁.surjective C _ _ τ₀ h₁ h₁' (fun k => by
      rw [h₀, h₀]
      exact σ.naturality k.2)
    obtain ⟨τ₂, hτ₂⟩ := (hF₂.bijective C _ _ h₂ h₂').2 τ₁
    obtain ⟨τ₃, hτ₃⟩ := (hF₃.bijective C _ _ hr hr').2 τ₂
    refine ⟨τ₃, ?_⟩
    ext x
    refine Eq.trans ?_ (h₀ x)
    refine Eq.trans ?_ (congrArg (fun t => NatTrans.app t (j₀.obj ⟨x⟩)) hτ₁)
    refine Eq.trans ?_ (congrArg (fun t => NatTrans.app t (F₁.obj (j₀.obj ⟨x⟩))) hτ₂)
    exact congrArg (fun t => NatTrans.app t (F₂.obj (F₁.obj (j₀.obj ⟨x⟩)))) hτ₃

/-- The last stage is presented by `A` and the given cones and cocones. -/
theorem stage_isPresentedBy : IsPresentedBy S (stageFunctor γ hF₂.map_eq ⋙ F₃) where
  hasDLimits := hF₃.hasDLimits
  isModel := (isModel_iff S _ hF₃.isDFunctor).2 hF₃.isIso_map
  exists_lift := stage_exists_lift S γ hj hF₁ hF₂ hF₃
  bijective := stage_bijective S γ hj hF₁ hF₂ hF₃

end Stages

/-! ## The basic sequence with four stages -/

section Chain

variable {I : Type w} {R₀ R₁ R₂ R₃ R : Type u} [Category.{v} R₀] [Category.{v} R₁]
  [Category.{v} R₂] [Category.{v} R₃] [Category.{v} R]

/-- The chain `R₀ ⥤ R₁ ⥤ R₂ ⥤ R₃`. -/
abbrev chain (F₁ : R₀ ⥤ R₁) (F₂ : R₁ ⥤ R₂) (F₃ : R₂ ⥤ R₃) : Fin 4 ⥤ Cat.{v, u} :=
  ComposableArrows.mk₃ (X₀ := Cat.of R₀) (X₁ := Cat.of R₁) (X₂ := Cat.of R₂) (X₃ := Cat.of R₃)
    F₁.toCatHom F₂.toCatHom F₃.toCatHom

/-- The index of the chain, in the universe of the small sets. -/
abbrev downFunctor : ULift.{w} (Fin 4) ⥤ Fin 4 where
  obj := ULift.down
  map {i j} f := homOfLE (show i.down ≤ j.down from (leOfHom f : i ≤ j))

theorem chain_hasDLimits (F₁ : R₀ ⥤ R₁) (F₂ : R₁ ⥤ R₂) (F₃ : R₂ ⥤ R₃) [h₀ : HasDLimits D R₀]
    [h₁ : HasDLimits D R₁] [h₂ : HasDLimits D R₂] [h₃ : HasDLimits D R₃] (j : Fin 4) :
    HasDLimits D ((chain F₁ F₂ F₃).obj j) := by
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem chain_isDFunctor {F₁ : R₀ ⥤ R₁} {F₂ : R₁ ⥤ R₂} {F₃ : R₂ ⥤ R₃} (h₁ : IsDFunctor D F₁)
    (h₂ : IsDFunctor D F₂) (h₃ : IsDFunctor D F₃) {i j : Fin 4} (f : i ⟶ j) :
    IsDFunctor D ((chain F₁ F₂ F₃).map f).toFunctor := by
  have hij := leOfHom f
  obtain rfl : f = homOfLE hij := Subsingleton.elim _ _
  fin_cases i <;> fin_cases j <;>
    first
    | exact isDFunctor_id D _
    | exact h₁
    | exact h₂
    | exact h₃
    | exact h₁.comp D h₂
    | exact h₂.comp D h₃
    | exact h₁.comp D (h₂.comp D h₃)
    | exact absurd hij (by decide)

/-- Three steps from the free completion of a small set give a basic sequence. -/
theorem isDBasic_of_steps {j₀ : Discrete I ⥤ R₀} {F₁ : R₀ ⥤ R₁} {F₂ : R₁ ⥤ R₂} {F₃ : R₂ ⥤ R₃}
    [HasDLimits D R₁] [HasDLimits D R₂] [HasDLimits D R₃] (hj : IsFreeCompletion D j₀)
    (h₁ : IsDFunctor D F₁) (h₂ : IsDFunctor D F₂) (h₃ : IsDFunctor D F₃) (s₁ : IsStep D F₁)
    (s₂ : IsStep D F₂) (s₃ : IsStep D F₃) (e : R₃ ≌ R) (i : I → R)
    (c : j₀ ⋙ F₁ ⋙ F₂ ⋙ F₃ ⋙ e.functor ≅ Discrete.functor i) : IsDBasic D i := by
  have := hj.hasDLimits
  let : SuccOrder (ULift.{w} (Fin 4)) := SuccOrder.ofLinearWellFoundedLT _
  have hs (j : ULift.{w} (Fin 4)) (hj : ¬ IsMax j) :
      ∃ k : Fin 3, j = ⟨k.castSucc⟩ ∧ Order.succ j = ⟨k.succ⟩ := by
    obtain ⟨j⟩ := j
    have hj' : j ≠ Fin.last 3 := fun h => hj (fun x _ => by
      subst h
      exact Fin.le_last x.down)
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hj'
    refine ⟨k, rfl, le_antisymm (Order.succ_le_of_lt ?_) ?_⟩
    · exact Fin.castSucc_lt_succ
    · have h : (⟨k.castSucc⟩ : ULift.{w} (Fin 4)) < Order.succ ⟨k.castSucc⟩ :=
        Order.lt_succ_of_not_isMax hj
      exact Fin.castSucc_lt_iff_succ_le.1 h
  refine ⟨{
    J := ULift.{w} (Fin 4)
    orderBot := { bot := ⟨0⟩, bot_le := fun x => Fin.zero_le x.down }
    orderTop := { top := ⟨3⟩, le_top := fun x => Fin.le_last x.down }
    Φ := downFunctor ⋙ chain F₁ F₂ F₃
    hasDLimits := fun j => chain_hasDLimits F₁ F₂ F₃ j.down
    isDFunctor := fun f => chain_isDFunctor h₁ h₂ h₃ (downFunctor.map f)
    base := j₀
    isFreeCompletion := hj
    isStep := fun j hj => ?_
    isBicolimit := fun j hj => ?_
    equiv := e
    compat := ⟨c⟩ }⟩
  · obtain ⟨k, h, h'⟩ := hs j hj
    have key : ∀ j' (hle : j ≤ j'), j' = ⟨k.succ⟩ → IsStep D
        ((downFunctor ⋙ chain F₁ F₂ F₃).map (homOfLE hle)).toFunctor := by
      rintro j' hle rfl
      subst h
      fin_cases k
      · exact s₁
      · exact s₂
      · exact s₃
    exact key _ (Order.le_succ j) h'
  · exfalso
    obtain ⟨j⟩ := j
    by_cases h0 : j = 0
    · subst h0
      exact hj.not_isMin (fun x _ => Fin.zero_le x.down)
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h0
      refine hj.isSuccPrelimit ⟨k.castSucc⟩ ⟨Fin.castSucc_lt_succ, fun x hx hx' => ?_⟩
      exact absurd (Fin.castSucc_lt_iff_succ_le.1 hx) (not_le.2 hx')

end Chain

/-- **A category given by a small presentation is algebraic**, with the objects of `A` as base: the
functor `A ⥤ R` which presents `R` is basic. -/
theorem IsPresentedBy.isDBasic {Good : ∀ (R : Type u) [Category.{v} R], Prop}
    (hD : HasRules.{w, t, u, v} D Good) {R : Type u} [Category.{v} R] {j : A ⥤ R}
    (h : IsPresentedBy S j) : IsDBasic D j.obj := by
  obtain ⟨R₀, _, j₀, g₀, hj⟩ := hD.freeCompletion A
  obtain ⟨R₁, _, F₁, γ, g₁, hF₁⟩ := hD.arrowAdjunction R₀ (Arr A) (fun k => j₀.obj ⟨k.1.1⟩)
    (fun k => j₀.obj ⟨k.1.2⟩) g₀
  obtain ⟨R₂, _, F₂, g₂, hF₂⟩ := hD.equalisation R₁ (Eqs A) _ _ (eqLhs γ) (eqRhs γ) g₁
  have := hF₁.hasDLimits
  have := hF₂.hasDLimits
  obtain ⟨R₃, _, F₃, g₃, hF₃⟩ := hD.localisation R₂ _
    (comparison S (stageFunctor γ hF₂.map_eq)) g₂
  have := hF₃.hasDLimits
  have := h.hasDLimits
  have h' := stage_isPresentedBy S γ hj hF₁ hF₂ hF₃
  obtain ⟨r, hr, ⟨e⟩⟩ := h'.exists_lift R j h.isModel
  obtain ⟨r', hr', ⟨e'⟩⟩ := h.exists_lift R₃ _ h'.isModel
  obtain ⟨i⟩ := (h'.bijective R₃).nonempty_iso D (hr.comp D hr') (isDFunctor_id D R₃)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e r' ≪≫ e' ≪≫ (rightUnitor _).symm)
  obtain ⟨i'⟩ := (h.bijective R).nonempty_iso D (hr'.comp D hr) (isDFunctor_id D R)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e' r ≪≫ e ≪≫ (rightUnitor _).symm)
  exact isDBasic_of_steps hj hF₁.isDFunctor hF₂.isDFunctor hF₃.isDFunctor
    (.inr (.inr ⟨_, _, _, γ, hF₁⟩)) (.inr (.inl ⟨_, _, _, _, _, hF₂⟩)) (.inl ⟨_, _, hF₃⟩)
    (CategoryTheory.Equivalence.mk r r' i.symm i') j.obj
    (Discrete.natIso (fun x => e.app x.as))

/-! ## Small categories -/

section Small

/-- For a small class `D` and a small category `A` with these limits and colimits, the cones and
cocones which say that they are all preserved. -/
def allCones (hD : D.IsSmall) (A : Type w) [SmallCategory A] [HasDLimits D A] :
    ConeFamily.{w, t, w, w, w} D A :=
  have := hD.1
  have := hD.2
  { L := Σ i : Shrink.{w} D.LimIndex, D.limShape ((equivShrink _).symm i) ⥤ A
    shapeL := fun l => (equivShrink _).symm l.1
    diagL := fun l => l.2
    cone := fun l =>
      have := HasDLimits.hasLimitsOfShape (D := D) (C := A) ((equivShrink _).symm l.1)
      limit.cone l.2
    M := Σ i : Shrink.{w} D.ColimIndex, D.colimShape ((equivShrink _).symm i) ⥤ A
    shapeM := fun m => (equivShrink _).symm m.1
    diagM := fun m => m.2
    cocone := fun m =>
      have := HasDLimits.hasColimitsOfShape (D := D) (C := A) ((equivShrink _).symm m.1)
      colimit.cocone m.2 }

variable {A : Type w} [SmallCategory A] [HasDLimits D A]

/-- The models of `allCones` are the `D`-functors. -/
theorem isModel_allCones_iff (hD : D.IsSmall) {C : Type u} [Category.{v} C] (G : A ⥤ C) :
    (allCones hD A).IsModel G ↔ IsDFunctor D G := by
  have := hD.1
  have := hD.2
  constructor
  · rintro ⟨h, h'⟩
    constructor
    · intro i
      have h (F : D.limShape i ⥤ A) (hF : HasLimit F) : Nonempty (IsLimit (G.mapCone
          (limit.cone F))) := by
        obtain ⟨i, rfl⟩ := (equivShrink D.LimIndex).symm.surjective i
        exact h ⟨i, F⟩
      have := HasDLimits.hasLimitsOfShape (D := D) (C := A) i
      exact ⟨fun {F} => preservesLimit_of_preserves_limit_cone (limit.isLimit F) (h F _).some⟩
    · intro i
      have h (F : D.colimShape i ⥤ A) (hF : HasColimit F) : Nonempty (IsColimit (G.mapCocone
          (colimit.cocone F))) := by
        obtain ⟨i, rfl⟩ := (equivShrink D.ColimIndex).symm.surjective i
        exact h' ⟨i, F⟩
      have := HasDLimits.hasColimitsOfShape (D := D) (C := A) i
      exact ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
        (h F _).some⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun l => ?_, fun m => ?_⟩
    · have := h ((equivShrink _).symm l.1)
      have := HasDLimits.hasLimitsOfShape (D := D) (C := A) ((equivShrink _).symm l.1)
      exact ⟨isLimitOfPreserves G (limit.isLimit l.2)⟩
    · have := h' ((equivShrink _).symm m.1)
      have := HasDLimits.hasColimitsOfShape (D := D) (C := A) ((equivShrink _).symm m.1)
      exact ⟨isColimitOfPreserves G (colimit.isColimit m.2)⟩

/-- A category equivalent to a small one, with the limits and colimits of a small class `D`, is
presented by its small model and by all these limits and colimits. -/
theorem isPresentedBy_equivalence (hD : D.IsSmall) {R : Type u} [Category.{v} R] [HasDLimits D R]
    (e : A ≌ R) : IsPresentedBy (allCones hD A) e.functor where
  hasDLimits := inferInstance
  isModel := (isModel_allCones_iff hD _).2 (isDFunctor_equivalence _)
  exists_lift C _ _ G hG :=
    ⟨e.inverse ⋙ G, (isDFunctor_equivalence _).comp D ((isModel_allCones_iff hD _).1 hG),
      ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e.unitIso.symm G ≪≫ leftUnitor G⟩⟩
  bijective C _ _ r r' _ _ := by
    let W := (whiskeringLeft A R C).obj e.functor
    exact ⟨W.map_injective (X := r) (Y := r'), W.map_surjective (X := r) (Y := r')⟩

/-- If `D` is small and `R` is equivalent to a small category `A`, then `R` is algebraic, with the
set of the objects of `A` as base: one starts from the free completion of this set, adjoins the
arrows of `A`, makes the composites and the identities equal to those of `A`, and inverts the
comparison arrows of the limits and colimits of `A`. -/
theorem isDBasic_of_small (hD : D.IsSmall) {Good : ∀ (R : Type u) [Category.{v} R], Prop}
    (hG : HasRules.{w, t, u, v} D Good) {R : Type u} [Category.{v} R] [HasDLimits D R]
    (e : A ≌ R) : IsDBasic D e.functor.obj :=
  (isPresentedBy_equivalence hD e).isDBasic _ hG

end Small

end

end LeanPool.FreeLimitCompletions
