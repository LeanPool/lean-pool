/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.Rules

/-!
# The 2-colimits of the categories with a small presentation

Let `D` be a class of limits and colimits, small or not. A small diagram in `Cat_D` of categories
with a small presentation has a 2-colimit in `Cat_D`, which has a small presentation. One chooses
cores of the categories of the diagram, for the same small subclass of `D`, which are stable under
the transition functors (`CoreDiagram`). The 2-colimit is the universal model of a sketch on the
Grothendieck construction of the diagram of the cores.

## Main results

* `CoreDiagram.bijective`, `CoreDiagram.exists_extension`: the pseudo-cocones on the diagram are, by
  restriction, the functors on the total category of the cores which satisfy the conditions;
* `exists_isBicolimitD_hasSmallPresentation`: the theorem.
-/

@[expose] public section

universe w t u v

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

variable {D : ShapeClass.{w, w + 1}} {K : Type w} [SmallCategory K]

/-- Cores of the categories of a diagram, for the same subclass of `D`, which are stable under the
transition functors. -/
structure CoreDiagram (D : ShapeClass.{w, w + 1}) (Ψ : K ⥤ Cat.{w, w + 1})
    (a : Set D.LimIndex) (b : Set D.ColimIndex) (P : ∀ k, ObjectProperty (Ψ.obj k)) : Prop where
  isDFunctor_map {k l : K} (f : k ⟶ l) : IsDFunctor D (Ψ.map f).toFunctor
  isCore (k : K) : IsCore D a b (P k)
  map_mem {k l : K} (f : k ⟶ l) (x : Ψ.obj k) : P k x → P l ((Ψ.map f).toFunctor.obj x)

namespace CoreDiagram

variable {Ψ : K ⥤ Cat.{w, w + 1}} {a : Set D.LimIndex} {b : Set D.ColimIndex}
  {P : ∀ k, ObjectProperty (Ψ.obj k)}

variable (P) in
/-- The objects `(k, x)` with `x` in the core `P k`. -/
def total : ObjectProperty (Grothendieck Ψ) := fun p => P p.base p.fiber

variable (P) in
/-- The inclusion of the fibre `P k`. -/
def fibre (k : K) : (P k).FullSubcategory ⥤ (total P).FullSubcategory :=
  (total P).lift ((P k).ι ⋙ Grothendieck.ι Ψ k) fun x => x.property

/-- The transition functor between the cores. -/
def trans (h : CoreDiagram D Ψ a b P) {k l : K} (f : k ⟶ l) :
    (P k).FullSubcategory ⥤ (P l).FullSubcategory :=
  (P l).lift ((P k).ι ⋙ (Ψ.map f).toFunctor) fun x => h.map_mem f x.obj x.property

/-- The cocartesian arrow from an object of the core `P k`. -/
def cocart (h : CoreDiagram D Ψ a b P) {k l : K} (f : k ⟶ l) (x : (P k).FullSubcategory) :
    (fibre P k).obj x ⟶ (fibre P l).obj ((h.trans f).obj x) :=
  ObjectProperty.homMk ((Grothendieck.ιNatTrans f).app x.obj)

theorem cocart_naturality (h : CoreDiagram D Ψ a b P) {k l : K} (f : k ⟶ l)
    {x y : (P k).FullSubcategory} (φ : x ⟶ y) :
    (fibre P k).map φ ≫ h.cocart f y = h.cocart f x ≫ (fibre P l).map ((h.trans f).map φ) :=
  ObjectProperty.hom_ext _ ((Grothendieck.ιNatTrans f).naturality φ.hom)

/-- An arrow of the Grothendieck construction is a cocartesian arrow followed by an arrow of the
fibre. -/
theorem eq_ιNatTrans_comp {p q : Grothendieck Ψ} (f : p ⟶ q) :
    f = (show p ⟶ (Grothendieck.ι Ψ q.base).obj ((Ψ.map f.base).toFunctor.obj p.fiber) from
      (Grothendieck.ιNatTrans f.base).app p.fiber) ≫ (Grothendieck.ι Ψ q.base).map f.fiber := by
  refine Grothendieck.ext _ _ (Category.comp_id _).symm ?_
  change eqToHom _ ≫ f.fiber = eqToHom _ ≫ (Ψ.map (𝟙 _)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫
    f.fiber
  have h₁ {X Y Z : Ψ.obj q.base} (e : X = Y) (e' : Y = Z) (e'' : X = Z) (m : Z ⟶ q.fiber) :
      eqToHom e'' ≫ m = eqToHom e ≫ 𝟙 _ ≫ eqToHom e' ≫ m := by
    subst e e'
    simp
  exact (h₁ _ _ _ _).trans (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _ ≫ f.fiber)
    ((Ψ.map (𝟙 _)).toFunctor.map_id _).symm)

theorem cocart_id (h : CoreDiagram D Ψ a b P) {k : K} (x : (P k).FullSubcategory)
    (e : x = (h.trans (𝟙 k)).obj x) : h.cocart (𝟙 k) x = (fibre P k).map (eqToHom e) := by
  apply ObjectProperty.hom_ext
  refine Grothendieck.ext _ _ rfl ?_
  change eqToHom _ ≫ 𝟙 _ = eqToHom _ ≫ (P k).ι.map (eqToHom e)
  refine (Category.comp_id _).trans (Eq.trans ?_
    (congrArg (eqToHom _ ≫ ·) (eqToHom_map (P k).ι e)).symm)
  exact (eqToHom_trans _ _).symm

theorem cocart_comp (h : CoreDiagram D Ψ a b P) {k l m : K} (f : k ⟶ l) (g : l ⟶ m)
    (x : (P k).FullSubcategory)
    (e : (h.trans g).obj ((h.trans f).obj x) = (h.trans (f ≫ g)).obj x) :
    h.cocart (f ≫ g) x =
      h.cocart f x ≫ h.cocart g ((h.trans f).obj x) ≫ (fibre P m).map (eqToHom e) := by
  apply ObjectProperty.hom_ext
  refine Grothendieck.ext _ _ (by
    change f ≫ g = f ≫ g ≫ 𝟙 m
    rw [Category.comp_id]) ?_
  change eqToHom _ ≫ 𝟙 _ = eqToHom _ ≫ (Ψ.map (g ≫ 𝟙 m)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫
    (Ψ.map (𝟙 m)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ (P m).ι.map (eqToHom e)
  have h₁ {X Y Z T U : Ψ.obj m} (e₁ : X = Y) (e₂ : Y = Z) (e₃ : Z = T) (e₄ : T = U) (e₅ : X = U)
      {u : Y ⟶ Y} (hu : u = 𝟙 Y) {v : Z ⟶ Z} (hv : v = 𝟙 Z) {s : T ⟶ U} (hs : s = eqToHom e₄) :
      eqToHom e₅ ≫ 𝟙 _ = eqToHom e₁ ≫ u ≫ eqToHom e₂ ≫ v ≫ eqToHom e₃ ≫ s := by
    subst e₁ e₂ e₃ e₄ hu hv hs
    simp
  exact h₁ _ _ _ _ _ ((Ψ.map (g ≫ 𝟙 m)).toFunctor.map_id _) ((Ψ.map (𝟙 m)).toFunctor.map_id _)
    (eqToHom_map (P m).ι e)

theorem eq_cocart_comp (h : CoreDiagram D Ψ a b P) {p q : (total P).FullSubcategory} (f : p ⟶ q) :
    f = h.cocart f.hom.base ⟨p.obj.fiber, p.property⟩ ≫
      (fibre P q.obj.base).map (ObjectProperty.homMk f.hom.fiber :
        (h.trans f.hom.base).obj ⟨p.obj.fiber, p.property⟩ ⟶ ⟨q.obj.fiber, q.property⟩) := by
  exact ObjectProperty.hom_ext _ (eq_ιNatTrans_comp f.hom)

/-! ### Extension of the functors -/

section Extension

variable {C : Type (w + 1)} [Category.{w} C]

/-- The conditions on the functors on the total category of the cores. -/
def IsCoreCocone (a : Set D.LimIndex) (b : Set D.ColimIndex)
    (G : (total P).FullSubcategory ⥤ C) : Prop :=
  (∀ {p q : (total P).FullSubcategory} (f : p ⟶ q), IsIso f.hom.fiber → IsIso (G.map f)) ∧
    ∀ k, IsDFunctor (D.subset a b) (fibre P k ⋙ G)

/-- The restriction of a pseudo-cocone to the cores. -/
theorem isCoreCocone_restrict (h : CoreDiagram D Ψ a b P) {G : Grothendieck Ψ ⥤ C}
    (hG : IsPseudoCoconeD D Ψ G) : IsCoreCocone a b ((total P).ι ⋙ G) :=
  ⟨fun f hf => hG.1 f.hom hf, fun k => (h.isCore k).isDFunctor_ι.comp _ (hG.2 k).subset⟩

variable [HasDLimits D C]

/-- **Two transformations between pseudo-cocones which agree on the cores are equal, and every
transformation on the cores extends.** -/
theorem bijective (h : CoreDiagram D Ψ a b P) {G G' : Grothendieck Ψ ⥤ C}
    (hG : IsPseudoCoconeD D Ψ G) (hG' : IsPseudoCoconeD D Ψ G') :
    Function.Bijective (fun τ : G ⟶ G' => whiskerLeft (total P).ι τ) := by
  refine ⟨fun τ τ' e => NatTrans.ext (funext fun ⟨k, x⟩ => ?_), fun σ => ?_⟩
  · have h₁ : whiskerLeft (Grothendieck.ι Ψ k) τ = whiskerLeft (Grothendieck.ι Ψ k) τ' :=
      ((h.isCore k).bijective C _ _ (hG.2 k) (hG'.2 k)).1 (NatTrans.ext (funext fun y =>
        NatTrans.congr_app e ((fibre P k).obj y)))
    exact NatTrans.congr_app h₁ x
  · have h₁ (k : K) := ((h.isCore k).bijective C _ _ (hG.2 k) (hG'.2 k)).2
      (whiskerLeft (fibre P k) σ)
    choose τ hτ using h₁
    have hτ' (k : K) (y : (P k).FullSubcategory) :
        (τ k).app y.obj = σ.app ((fibre P k).obj y) := NatTrans.congr_app (hτ k) y
    have key {k l : K} (f : k ⟶ l) :
        whiskerRight (Grothendieck.ιNatTrans f) G ≫ whiskerLeft (Ψ.map f).toFunctor (τ l) =
          τ k ≫ whiskerRight (Grothendieck.ιNatTrans f) G' := by
      refine ((h.isCore k).bijective C (Grothendieck.ι Ψ k ⋙ G)
        ((Ψ.map f).toFunctor ⋙ Grothendieck.ι Ψ l ⋙ G') (hG.2 k)
        ((h.isDFunctor_map f).comp D (hG'.2 l))).1 (NatTrans.ext (funext fun y => ?_))
      change G.map ((Grothendieck.ιNatTrans f).app y.obj) ≫ (τ l).app ((h.trans f).obj y).obj =
        (τ k).app y.obj ≫ G'.map ((Grothendieck.ιNatTrans f).app y.obj)
      rw [hτ', hτ']
      exact σ.naturality (h.cocart f y)
    refine ⟨{ app := fun p => (τ p.base).app p.fiber, naturality := fun p q f => ?_ },
      NatTrans.ext (funext fun p => hτ' p.obj.base ⟨p.obj.fiber, p.property⟩)⟩
    let c : p ⟶ (Grothendieck.ι Ψ q.base).obj ((Ψ.map f.base).toFunctor.obj p.fiber) :=
      (Grothendieck.ιNatTrans f.base).app p.fiber
    have hf : f = c ≫ (Grothendieck.ι Ψ q.base).map f.fiber := eq_ιNatTrans_comp f
    let t (k : K) (x : Ψ.obj k) : G.obj ((Grothendieck.ι Ψ k).obj x) ⟶
      G'.obj ((Grothendieck.ι Ψ k).obj x) := (τ k).app x
    have n₁ : G.map c ≫ t _ _ = t p.base p.fiber ≫ G'.map c :=
      NatTrans.congr_app (key f.base) p.fiber
    have n₂ : G.map ((Grothendieck.ι Ψ q.base).map f.fiber) ≫ t _ _ =
      t _ _ ≫ G'.map ((Grothendieck.ι Ψ q.base).map f.fiber) := (τ q.base).naturality f.fiber
    change G.map f ≫ t q.base q.fiber = t p.base p.fiber ≫ G'.map f
    have h₂ : G.map f = G.map c ≫ G.map ((Grothendieck.ι Ψ q.base).map f.fiber) :=
      (congrArg G.map hf).trans (G.map_comp _ _)
    have h₃ : G'.map f = G'.map c ≫ G'.map ((Grothendieck.ι Ψ q.base).map f.fiber) :=
      (congrArg G'.map hf).trans (G'.map_comp _ _)
    refine (congrArg (· ≫ _) h₂).trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₃).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n₂).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁).trans ?_)
    exact Category.assoc _ _ _

omit [HasDLimits D C] in
/-- A cancellation in a composite of arrows. -/
theorem comp_cancel {A B X X' Y Y' Z Z' : C} (u : A ⟶ B) (v : B ⟶ X) (n : X ⟶ Y) {q : Y ⟶ Y'}
    {q' : Y' ⟶ Z'} {s : Y ⟶ Z} {s' : Z ⟶ Z'} (hq : q ≫ q' = s ≫ s') {i : X ⟶ X'} {j : X' ⟶ X}
    (hi : i ≫ j = 𝟙 X) : u ≫ (v ≫ n ≫ q) ≫ q' = (u ≫ v ≫ i) ≫ (j ≫ n ≫ s) ≫ s' := by
  simp only [Category.assoc]
  rw [hq, reassoc_of% hi]

omit [HasDLimits D C] in
/-- A cancellation in a composite of arrows. -/
theorem comp_cancel' {A B X X' Y Z : C} (u : A ⟶ B) (v : B ⟶ X) {i : X ⟶ X'} {j : X' ⟶ X}
    {m : X' ⟶ Y} {n : Y ⟶ Z} {s : X ⟶ Z} (hn : m ≫ n = j ≫ s) (hi : i ≫ j = 𝟙 X) {t : B ⟶ Z}
    (ht : t = v ≫ s) : ((u ≫ v ≫ i) ≫ m) ≫ n = u ≫ t := by
  simp only [Category.assoc]
  rw [hn, reassoc_of% hi, ht]

/-- **Every functor on the cores which satisfies the conditions extends to a pseudo-cocone.** -/
theorem exists_extension (h : CoreDiagram D Ψ a b P) {G : (total P).FullSubcategory ⥤ C}
    (hG : IsCoreCocone a b G) :
    ∃ H : Grothendieck Ψ ⥤ C, IsPseudoCoconeD D Ψ H ∧ Nonempty ((total P).ι ⋙ H ≅ G) := by
  have h₁ (k : K) := (h.isCore k).exists_lift C _ (hG.2 k)
  choose H hH e using h₁
  replace e (k : K) := (e k).some
  have hc {k l : K} (f : k ⟶ l) (x : (P k).FullSubcategory) : IsIso (G.map (h.cocart f x)) :=
    hG.1 _ (inferInstanceAs (IsIso (𝟙 _)))
  let σ {k l : K} (f : k ⟶ l) : (P k).ι ⋙ H k ≅ (P k).ι ⋙ (Ψ.map f).toFunctor ⋙ H l :=
    NatIso.ofComponents (fun x => (e k).app x ≪≫ asIso (G.map (h.cocart f x)) ≪≫
      ((e l).app ((h.trans f).obj x)).symm) fun {x y} φ => by
        have n₁ := (e k).hom.naturality φ
        have n₂ := congrArg G.map (h.cocart_naturality f φ)
        have n₃ := (e l).inv.naturality ((h.trans f).map φ)
        rw [G.map_comp, G.map_comp] at n₂
        change (H k).map φ.hom ≫ (e k).hom.app y ≫ G.map (h.cocart f y) ≫
            (e l).inv.app ((h.trans f).obj y) =
          ((e k).hom.app x ≫ G.map (h.cocart f x) ≫ (e l).inv.app ((h.trans f).obj x)) ≫
            (H l).map ((Ψ.map f).toFunctor.map φ.hom)
        rw [Category.assoc, Category.assoc]
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁).trans ?_)
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₂).trans ?_)
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) n₃)
  have h₂ {k l : K} (f : k ⟶ l) := (h.isCore k).exists_iso (hH k)
    ((h.isDFunctor_map f).comp D (hH l)) (σ f)
  choose θ hθ using @h₂
  have hθ' {k l : K} (f : k ⟶ l) (x : (P k).FullSubcategory) :
      (θ f).hom.app x.obj = (e k).hom.app x ≫ G.map (h.cocart f x) ≫
        (e l).inv.app ((h.trans f).obj x) := NatTrans.congr_app (hθ f) x
  have heq {k : K} {x y : (P k).FullSubcategory} (E : x = y) :
      (e k).hom.app x ≫ G.map ((fibre P k).map (eqToHom E)) ≫ (e k).inv.app y =
        eqToHom (congrArg (fun z => (H k).obj z.obj) E) := by
    subst E
    simp
  have hid (k : K) (x : Ψ.obj k) (E : (H k).obj x = (H k).obj ((Ψ.map (𝟙 k)).toFunctor.obj x)) :
      (θ (𝟙 k)).hom.app x = eqToHom E := by
    have E' : H k = (Ψ.map (𝟙 k)).toFunctor ⋙ H k := by
      rw [Ψ.map_id]
      rfl
    have h₃ : (θ (𝟙 k)).hom = eqToHom E' := by
      refine ((h.isCore k).bijective C _ _ (hH k) ((h.isDFunctor_map (𝟙 k)).comp D (hH k))).1
        (NatTrans.ext (funext fun y => ?_))
      change (θ (𝟙 k)).hom.app y.obj = (eqToHom E').app y.obj
      have E₁ : y = (h.trans (𝟙 k)).obj y := ObjectProperty.FullSubcategory.ext (by
        change y.obj = (Ψ.map (𝟙 k)).toFunctor.obj y.obj
        rw [Ψ.map_id]
        rfl)
      rw [hθ', h.cocart_id y E₁, eqToHom_app]
      exact heq E₁
    rw [h₃, eqToHom_app]
  have hcomp {k l m : K} (f : k ⟶ l) (g : l ⟶ m) (x : Ψ.obj k)
      (E : (H m).obj ((Ψ.map g).toFunctor.obj ((Ψ.map f).toFunctor.obj x)) =
        (H m).obj ((Ψ.map (f ≫ g)).toFunctor.obj x)) :
      (θ (f ≫ g)).hom.app x =
        (θ f).hom.app x ≫ (θ g).hom.app ((Ψ.map f).toFunctor.obj x) ≫ eqToHom E := by
    have E' : (Ψ.map f).toFunctor ⋙ (Ψ.map g).toFunctor ⋙ H m =
        (Ψ.map (f ≫ g)).toFunctor ⋙ H m := by
      rw [Ψ.map_comp]
      rfl
    have h₃ : (θ (f ≫ g)).hom =
        (θ f).hom ≫ whiskerLeft (Ψ.map f).toFunctor (θ g).hom ≫ eqToHom E' := by
      refine ((h.isCore k).bijective C _ _ (hH k)
        ((h.isDFunctor_map (f ≫ g)).comp D (hH m))).1 (NatTrans.ext (funext fun y => ?_))
      have E₁ : (h.trans g).obj ((h.trans f).obj y) = (h.trans (f ≫ g)).obj y :=
        ObjectProperty.FullSubcategory.ext (by
          change (Ψ.map g).toFunctor.obj ((Ψ.map f).toFunctor.obj y.obj) =
            (Ψ.map (f ≫ g)).toFunctor.obj y.obj
          rw [Ψ.map_comp]
          rfl)
      have h₄ : (θ g).hom.app ((Ψ.map f).toFunctor.obj y.obj) = _ := hθ' g ((h.trans f).obj y)
      change (θ (f ≫ g)).hom.app y.obj = (θ f).hom.app y.obj ≫
        (θ g).hom.app ((Ψ.map f).toFunctor.obj y.obj) ≫ (eqToHom E').app y.obj
      rw [hθ', h₄, hθ', h.cocart_comp f g y E₁, eqToHom_app, G.map_comp, G.map_comp]
      have h₅ := heq E₁
      have h₆ : G.map ((fibre P m).map (eqToHom E₁)) ≫ (e m).inv.app ((h.trans (f ≫ g)).obj y) =
          (e m).inv.app ((h.trans g).obj ((h.trans f).obj y)) ≫
            eqToHom (congrArg ((P m).ι ⋙ H m).obj E₁) := by
        rw [← h₅, ← Category.assoc, Iso.inv_hom_id_app]
        exact (Category.id_comp _).symm
      exact comp_cancel _ _ _ h₆ ((e l).inv_hom_id_app _)
    rw [h₃]
    simp only [NatTrans.comp_app, eqToHom_app]
    rfl
  have E₀ (k : K) (x : Ψ.obj k) : (Ψ.map (𝟙 k)).toFunctor.obj x = x := by
    rw [Ψ.map_id]
    rfl
  let Φ : Grothendieck Ψ ⥤ C :=
    { obj := fun p => (H p.base).obj p.fiber
      map := fun {p q} f => (θ f.base).hom.app p.fiber ≫ (H q.base).map f.fiber
      map_id := fun p => by
        change (θ (𝟙 p.base)).hom.app p.fiber ≫ (H p.base).map
          (eqToHom (E₀ p.base p.fiber)) = _
        rw [hid _ _ (congrArg (H p.base).obj (E₀ p.base p.fiber)).symm, eqToHom_map, eqToHom_trans,
          eqToHom_refl]
      map_comp := fun {p q r} f g => by
        change (θ (f.base ≫ g.base)).hom.app p.fiber ≫ (H r.base).map
          (eqToHom _ ≫ (Ψ.map g.base).toFunctor.map f.fiber ≫ g.fiber) = _
        have n := (θ g.base).hom.naturality f.fiber
        rw [hcomp _ _ _ (by rw [Ψ.map_comp]; rfl), (H r.base).map_comp, (H r.base).map_comp,
          eqToHom_map]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        refine congrArg (_ ≫ ·) ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n.symm).trans
          (Category.assoc _ _ _)) }
  have hΦ (k : K) : H k ≅ Grothendieck.ι Ψ k ⋙ Φ := NatIso.ofComponents (fun _ => Iso.refl _)
    fun {x y} φ => by
      change (H k).map φ ≫ 𝟙 _ = 𝟙 _ ≫ (θ (𝟙 k)).hom.app x ≫ (H k).map
        (eqToHom (E₀ k x) ≫ φ)
      rw [hid _ _ (congrArg (H k).obj (E₀ k x)).symm, (H k).map_comp, eqToHom_map,
        eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp, Category.id_comp]
  refine ⟨Φ, ⟨fun {p q} f hf => ?_, fun k => (hH k).of_iso D (hΦ k)⟩, ⟨NatIso.ofComponents
    (fun p => (e p.obj.base).app ⟨p.obj.fiber, p.property⟩) fun {p q} f => ?_⟩⟩
  · change IsIso ((θ f.base).hom.app p.fiber ≫ (H q.base).map f.fiber)
    infer_instance
  · let x : (P p.obj.base).FullSubcategory := ⟨p.obj.fiber, p.property⟩
    let y : (P q.obj.base).FullSubcategory := ⟨q.obj.fiber, q.property⟩
    let φ : (h.trans f.hom.base).obj x ⟶ y := ObjectProperty.homMk f.hom.fiber
    have h₃ : (θ f.hom.base).hom.app p.obj.fiber = _ := hθ' f.hom.base x
    have n : (H q.obj.base).map f.hom.fiber ≫ (e q.obj.base).hom.app y =
      (e q.obj.base).hom.app _ ≫ G.map ((fibre P q.obj.base).map φ) :=
        (e q.obj.base).hom.naturality φ
    change ((θ f.hom.base).hom.app p.obj.fiber ≫ (H q.obj.base).map f.hom.fiber) ≫
      (e q.obj.base).hom.app y = (e p.obj.base).hom.app x ≫ G.map f
    refine (congrArg (fun m => (m ≫ _) ≫ _) h₃).trans ?_
    exact comp_cancel' _ _ n ((e q.obj.base).inv_hom_id_app _)
      ((congrArg G.map (h.eq_cocart_comp f)).trans (G.map_comp _ _))

end Extension

/-! ### The conditions on the total category -/

theorem essentiallySmall_total (h : CoreDiagram D Ψ a b P) :
    EssentiallySmall.{w} (total P).FullSubcategory := by
  have (k : K) := (h.isCore k).essentiallySmall
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let q (x : Σ k, SmallModel.{w} (P k).FullSubcategory) : Skeleton (total P).FullSubcategory :=
    toSkeleton ((fibre P x.1).obj ((equivSmallModel.{w} (P x.1).FullSubcategory).inverse.obj x.2))
  refine small_of_surjective (f := q) fun y => ?_
  obtain ⟨⟨⟨k, p⟩, hp⟩, rfl⟩ := Quotient.mk_surjective y
  let e := equivSmallModel.{w} (P k).FullSubcategory
  exact ⟨⟨k, e.functor.obj ⟨p, hp⟩⟩,
    Quotient.sound ⟨(fibre P k).mapIso (e.unitIso.app ⟨p, hp⟩).symm⟩⟩

/-- The conditions on the total category of the cores. -/
def spec (h : CoreDiagram D Ψ a b P) :
    Sketch.{w, w + 1, w, w + 1, w + 1} D (total P).FullSubcategory :=
  have (k : K) := (h.isCore k).essentiallySmall
  have (k : K) := (h.isCore k).hasDLimits
  { cones :=
          { L := Σ k, (coreCones a b (fibre P k)).L
            shapeL := fun l => (coreCones a b (fibre P l.1)).shapeL l.2
            diagL := fun l => (coreCones a b (fibre P l.1)).diagL l.2
            cone := fun l => (coreCones a b (fibre P l.1)).cone l.2
            M := Σ k, (coreCones a b (fibre P k)).M
            shapeM := fun m => (coreCones a b (fibre P m.1)).shapeM m.2
            diagM := fun m => (coreCones a b (fibre P m.1)).diagM m.2
            cocone := fun m => (coreCones a b (fibre P m.1)).cocone m.2 }
    inv := fun _ _ f => IsIso f.hom.fiber
    rel := fun _ _ _ _ => False }

theorem isModel_spec_iff (h : CoreDiagram D Ψ a b P) {C : Type (w + 1)} [Category.{w} C]
    (G : (total P).FullSubcategory ⥤ C) : h.spec.IsModel G ↔ IsCoreCocone a b G := by
  have (k : K) := (h.isCore k).essentiallySmall
  have (k : K) := (h.isCore k).hasDLimits
  constructor
  · intro hG
    exact ⟨fun f hf => hG.inv f hf, fun k => (isModel_coreCones_iff (H := fibre P k) G).1
      ⟨fun l => hG.cones.1 ⟨k, l⟩, fun m => hG.cones.2 ⟨k, m⟩⟩⟩
  · intro hG
    exact ⟨⟨fun l => ((isModel_coreCones_iff (H := fibre P l.1) G).2 (hG.2 l.1)).1 l.2,
      fun m => ((isModel_coreCones_iff (H := fibre P m.1) G).2 (hG.2 m.1)).2 m.2⟩,
      fun f hf => hG.1 f hf, fun _ _ hf => hf.elim⟩

/-- **The 2-colimit of a diagram of cores**, which has a small presentation. -/
theorem exists_isBicolimitD (h : CoreDiagram D Ψ a b P) :
    ∃ (X : Type (w + 1)) (_ : Category.{w} X) (G : Grothendieck Ψ ⥤ X),
      IsBicolimitD D Ψ X G ∧ HasSmallPresentation D X := by
  have := h.essentiallySmall_total
  have h₁ (k : K) := (h.isCore k).essentiallySmall
  have h₂ (k : K) := (h.isCore k).hasDLimits
  have : Small.{w} h.spec.cones.L :=
    have (k : K) : Small.{w} (coreCones a b (fibre P k)).L :=
      small_coreCones_L (h.isCore k).small _
    inferInstanceAs (Small.{w} (Σ k, (coreCones a b (fibre P k)).L))
  have : Small.{w} h.spec.cones.M :=
    have (k : K) : Small.{w} (coreCones a b (fibre P k)).M :=
      small_coreCones_M (h.isCore k).small _
    inferInstanceAs (Small.{w} (Σ k, (coreCones a b (fibre P k)).M))
  obtain ⟨X, _, j, hj, hX⟩ := exists_isUniversalModel_hasSmallPresentation h.spec
  have := hj.hasDLimits
  obtain ⟨G, hG, ⟨c⟩⟩ := h.exists_extension ((h.isModel_spec_iff j).1 hj.isModel)
  have hcomp {C : Type (w + 1)} [Category.{w} C] {r : X ⥤ C} (hr : IsDFunctor D r) :
      IsPseudoCoconeD D Ψ (G ⋙ r) :=
    ⟨fun f hf => have := hG.1 f hf; inferInstanceAs (IsIso (r.map (G.map f))),
      fun k => (hG.2 k).comp D hr⟩
  refine ⟨X, _, G, ⟨hj.hasDLimits, hG, fun C _ _ G' hG' => ?_, fun C _ _ r r' hr hr' => ?_⟩, hX⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift C _
      ((h.isModel_spec_iff _).2 (h.isCoreCocone_restrict hG'))
    let σ : (total P).ι ⋙ G ⋙ r ≅ (total P).ι ⋙ G' := isoWhiskerRight c r ≪≫ e
    obtain ⟨τ, hτ⟩ := (h.bijective (hcomp hr) hG').2 σ.hom
    obtain ⟨τ', hτ'⟩ := (h.bijective hG' (hcomp hr)).2 σ.inv
    refine ⟨r, hr, ⟨⟨τ, τ', (h.bijective (hcomp hr) (hcomp hr)).1 ?_,
      (h.bijective hG' hG').1 ?_⟩⟩⟩
    · change whiskerLeft (total P).ι τ ≫ whiskerLeft (total P).ι τ' = 𝟙 _
      exact (congrArg₂ (· ≫ ·) hτ hτ').trans σ.hom_inv_id
    · change whiskerLeft (total P).ι τ' ≫ whiskerLeft (total P).ι τ = 𝟙 _
      exact (congrArg₂ (· ≫ ·) hτ' hτ).trans σ.inv_hom_id
  · exact (Function.Bijective.of_comp_iff' (h.bijective (hcomp hr) (hcomp hr')) _).1
      (((hj.isUniversalFor C).of_iso c.symm).bijective r r' hr hr')

end CoreDiagram

/-! ## The 2-colimits -/

/-- **Existence of 2-colimits in `Cat_D`, for every
class `D`.** Every small diagram of categories of `Cat_D` with a small presentation, whose
transition functors are `D`-functors, has a 2-colimit in `Cat_D`, which has a small presentation.
The class `D` is not supposed to be small. -/
theorem exists_isBicolimitD_hasSmallPresentation (Ψ : K ⥤ Cat.{w, w + 1})
    (hΨ : ∀ k, HasSmallPresentation D (Ψ.obj k))
    (hΨ' : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) :
    ∃ (X : Type (w + 1)) (_ : Category.{w} X) (G : Grothendieck Ψ ⥤ X),
      IsBicolimitD D Ψ X G ∧ HasSmallPresentation D X := by
  choose A hA S j hL hM hj using hΨ
  have h₀ : (D.subset ∅ ∅).IsSmall :=
    ⟨inferInstanceAs (Small.{w} (∅ : Set _)), inferInstanceAs (Small.{w} (∅ : Set _))⟩
  have h₁ (l : K) := (hj l).exists_generated h₀ (κ := Σ (k : K) (_ : k ⟶ l), A k)
    fun x => (Ψ.map x.2.1).toFunctor.obj ((j x.1).obj x.2.2)
  choose α β hs _ _ ha hb hX using h₁
  refine CoreDiagram.exists_isBicolimitD (a := ⋃ l, α l) (b := ⋃ l, β l)
    (P := fun k => generated (D.subset (⋃ l, α l) (⋃ l, β l)) (j k).obj)
    ⟨hΨ', fun k => (hj k).isCore_generated (subset_isSmall_iUnion hs)
      (fun l => Set.mem_iUnion.2 ⟨k, ha k l⟩) fun m => Set.mem_iUnion.2 ⟨k, hb k m⟩,
    fun {k l} f => ?_⟩
  let P := generated (D.subset (⋃ l, α l) (⋃ l, β l)) (j l).obj
  have hf := (hΨ' f).subset (a := ⋃ l, α l) (b := ⋃ l, β l)
  exact generated_le (P := P.inverseImage (Ψ.map f).toFunctor)
    (fun x => generated_mono (Set.subset_iUnion α l) (Set.subset_iUnion β l) _ (hX l ⟨k, f, x⟩))
    (fun i => by
      have := isClosedUnderLimitsOfShape_generated
        (D := D.subset (⋃ l, α l) (⋃ l, β l)) (j l).obj i
      have := hf.1 i
      infer_instance)
    fun i => by
      have := isClosedUnderColimitsOfShape_generated
        (D := D.subset (⋃ l, α l) (⋃ l, β l)) (j l).obj i
      have := hf.2 i
      infer_instance

end

end LeanPool.FreeLimitCompletions
