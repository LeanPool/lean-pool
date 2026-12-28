/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.StacksDenseSubsite.Morphisms

/-!
# Extension of a stack from a dense subsite

Let `i : C ⥤ S` be a fully faithful functor and `Z` a fibred category over `C`. The extension of
`Z` to `S` is the category over `S` whose objects over `E` are the cartesian functors to `Z` from
the category of the arrows `i(U) ⟶ E`. When `C` is a dense subsite of `S` and `Z` is a stack, the
extension is a stack, whose restriction to `C` is equivalent to `Z`: the first point is proved in
`LeanPool.StacksDenseSubsite.Equivalence`.

## Main definitions

* `Extension`, `Extension.proj`: the extension of a category over `C`;
* `Extension.eval`: the evaluation, from the restriction of the extension.

## Main results

* `Extension.isCartesian_of_isIso`, `Extension.isIso_app_of_isCartesian`: the cartesian arrows of
  the extension are those whose components are isomorphisms;
* `Extension.eval_isEquivalence`: the restriction of the extension is equivalent to `Z`.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory

namespace LeanPool.StacksDenseSubsite

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] {Z : Type u₂}
  [Category.{v₂} Z]

/-- The objects of the extension: an object `E` of `S`, and a cartesian functor to `Z` from the
category of the arrows `i(U) ⟶ E`. -/
structure Extension (q : Z ⥤ C) (i : C ⥤ S) where
  /-- The object of `S`. -/
  base : S
  /-- The functor. -/
  F : CostructuredArrow i base ⥤ Z
  cart : ∀ {s s' : CostructuredArrow i base} (h : s ⟶ s'), q.IsCartesian h.left (F.map h)

namespace Extension

variable {q : Z ⥤ C} {i : C ⥤ S}

/-- The arrow of `C/E` given by the equality of two arrows. -/
abbrev eqArrow {E : S} (s : CostructuredArrow i E) (t : i.obj s.left ⟶ E) (e : s.hom = t) :
    s ⟶ CostructuredArrow.mk t := CostructuredArrow.homMk (𝟙 _) (by simp [e])

/-- The arrow of `C/E` given by an arrow of `C`. -/
abbrev arrow {E : S} {U V : C} (h : U ⟶ V) (s : i.obj U ⟶ E) (t : i.obj V ⟶ E)
    (e : i.map h ≫ t = s) :
    (CostructuredArrow.mk s : CostructuredArrow i E) ⟶ CostructuredArrow.mk t :=
  CostructuredArrow.homMk h e

/-- The arrows of the extension. -/
structure Hom (a b : Extension q i) where
  /-- The arrow of `S`. -/
  base : a.base ⟶ b.base
  /-- The components. -/
  app : ∀ {U : C} (s : i.obj U ⟶ a.base) (t : i.obj U ⟶ b.base), s ≫ base = t →
    (a.F.obj (CostructuredArrow.mk s) ⟶ b.F.obj (CostructuredArrow.mk t))
  isOver : ∀ {U : C} (s : i.obj U ⟶ a.base) (t : i.obj U ⟶ b.base) (e : s ≫ base = t),
    q.IsHomLift (𝟙 U) (app s t e)
  nat : ∀ {U V : C} (h : U ⟶ V) (s : i.obj U ⟶ a.base) (s' : i.obj V ⟶ a.base)
    (t : i.obj U ⟶ b.base) (t' : i.obj V ⟶ b.base) (e : s ≫ base = t) (e' : s' ≫ base = t')
    (k : i.map h ≫ s' = s) (k' : i.map h ≫ t' = t),
    a.F.map (arrow h s s' k) ≫ app s' t' e' = app s t e ≫ b.F.map (arrow h t t' k')

theorem Hom.ext' {a b : Extension q i} {f g : Hom a b} (h : f.base = g.base)
    (h' : ∀ {U : C} (s : i.obj U ⟶ a.base) (t : i.obj U ⟶ b.base) (e : s ≫ f.base = t)
      (e' : s ≫ g.base = t), f.app s t e = g.app s t e') : f = g := by
  obtain ⟨f, φ, _, _⟩ := f
  obtain ⟨g, ψ, _, _⟩ := g
  obtain rfl : f = g := h
  congr
  funext U s t e
  exact h' s t e e

theorem over_obj (a : Extension q i) {U : C} (s : i.obj U ⟶ a.base) :
    q.obj (a.F.obj (CostructuredArrow.mk s)) = U := by
  have : q.IsHomLift (𝟙 U) (a.F.map (𝟙 (CostructuredArrow.mk s))) :=
    (a.cart (𝟙 (CostructuredArrow.mk s))).toIsHomLift
  exact IsHomLift.domain_eq q (𝟙 U) (a.F.map (𝟙 (CostructuredArrow.mk s)))

theorem map_arrow_id (a : Extension q i) {U : C} (s : i.obj U ⟶ a.base)
    (e : i.map (𝟙 U) ≫ s = s) : a.F.map (arrow (𝟙 U) s s e) = 𝟙 _ :=
  (congrArg a.F.map (by ext; rfl)).trans (a.F.map_id _)

theorem map_arrow_comp (a : Extension q i) {U V W : C} {h : U ⟶ V} {k : V ⟶ W}
    {s : i.obj U ⟶ a.base} {s' : i.obj V ⟶ a.base} {s'' : i.obj W ⟶ a.base}
    (e : i.map h ≫ s' = s) (e' : i.map k ≫ s'' = s') (e'' : i.map (h ≫ k) ≫ s'' = s) :
    a.F.map (arrow h s s' e) ≫ a.F.map (arrow k s' s'' e') = a.F.map (arrow (h ≫ k) s s'' e'') :=
  (a.F.map_comp _ _).symm.trans (congrArg a.F.map (by ext; rfl))

/-- The composition of two arrows of the extension. -/
@[implicit_reducible]
def Hom.comp {a b c : Extension q i} (f : Hom a b) (g : Hom b c) : Hom a c where
  base := f.base ≫ g.base
  app s t e := f.app s (s ≫ f.base) rfl ≫ g.app (s ≫ f.base) t (by rw [Category.assoc, e])
  isOver s t e := by
    have := f.isOver s (s ≫ f.base) rfl
    have := g.isOver (s ≫ f.base) t (by rw [Category.assoc, e])
    infer_instance
  nat h s s' t t' e e' k k' := by
    have k'' : i.map h ≫ s' ≫ f.base = s ≫ f.base := by rw [← Category.assoc, k]
    rw [← Category.assoc, f.nat h s s' _ _ rfl rfl k k'',
      Category.assoc, Category.assoc, g.nat h]

instance : Category (Extension q i) where
  Hom := Hom
  id a :=
    { base := 𝟙 _
      app := fun s t e => a.F.map (arrow (𝟙 _) s t (by simp [← e]))
      isOver := fun s t e => (a.cart (arrow (𝟙 _) s t (by simp [← e]))).toIsHomLift
      nat := fun h s s' t t' e e' k k' => by
        simp only [← a.F.map_comp]
        exact congrArg a.F.map (by ext; simp) }
  comp := Hom.comp
  id_comp {a b} f := Hom.ext' (Category.id_comp _) fun s t e e' => by
    obtain rfl : t = s ≫ f.base := e'.symm
    refine (f.nat (𝟙 _) s (s ≫ 𝟙 _) (s ≫ f.base) _ rfl _ _ (by simp)).trans ?_
    rw [map_arrow_id, Category.comp_id]
  comp_id {a b} f := Hom.ext' (Category.comp_id _) fun s t e e' => by
    obtain rfl : t = s ≫ f.base := e'.symm
    change f.app s _ rfl ≫ b.F.map _ = _
    rw [map_arrow_id, Category.comp_id]
  assoc {a b c d} f g h := Hom.ext' (Category.assoc _ _ _) fun s t e e' => by
    have key {t' : _} (h1 : s ≫ f.base ≫ g.base = t') (h2 : (s ≫ f.base) ≫ g.base = t')
        (h3 : t' ≫ h.base = t) (h4 : ((s ≫ f.base) ≫ g.base) ≫ h.base = t) :
        (f.app s (s ≫ f.base) rfl ≫ g.app (s ≫ f.base) t' h2) ≫ h.app t' t h3 =
          f.app s (s ≫ f.base) rfl ≫ g.app (s ≫ f.base) _ rfl ≫ h.app _ t h4 := by
      subst h2
      exact Category.assoc _ _ _
    exact key rfl (Category.assoc _ _ _) _ _

theorem comp_app {a b c : Extension q i} (f : a ⟶ b) (g : b ⟶ c) {U : C} (s : i.obj U ⟶ a.base)
    (t : i.obj U ⟶ b.base) (t' : i.obj U ⟶ c.base) (e : s ≫ f.base = t) (e' : t ≫ g.base = t')
    (e'' : s ≫ (f ≫ g).base = t') : (f ≫ g).app s t' e'' = f.app s t e ≫ g.app t t' e' := by
  subst e
  rfl

theorem id_app (a : Extension q i) {U : C} (s : i.obj U ⟶ a.base) (e : s ≫ (𝟙 a : a ⟶ a).base = s) :
    (𝟙 a : a ⟶ a).app s s e = 𝟙 _ := map_arrow_id a s _

theorem app_congr {a b : Extension q i} {f g : a ⟶ b} (h : f = g) {U : C} (s : i.obj U ⟶ a.base)
    (t : i.obj U ⟶ b.base) (e : s ≫ f.base = t) (e' : s ≫ g.base = t) :
    f.app s t e = g.app s t e' := by
  subst h; rfl

variable (q i)

/-- The projection of the extension to `S`. -/
@[simps, implicit_reducible]
def proj : Extension q i ⥤ S where
  obj a := a.base
  map f := f.base

variable {q i}

theorem isHomLift_base {a b : Extension q i} (φ : a ⟶ b) : (proj q i).IsHomLift φ.base φ :=
  IsHomLift.map (proj q i) φ

theorem cartesian_base {T : Type u₁} [Category.{v₁} T] {W : Type u₂} [Category.{v₂} W]
    {p : W ⥤ T} {a b : W} {R R' : T} {f : R ⟶ R'} {φ : a ⟶ b} (h : p.IsCartesian f φ) :
    p.IsCartesian (p.map φ) φ := by
  obtain rfl : p.obj a = R := IsHomLift.domain_eq p f φ
  obtain rfl : p.obj b = R' := IsHomLift.codomain_eq p f φ
  rwa [← IsHomLift.eq_of_isHomLift p f φ]

theorem base_eq {a b : Extension q i} {f : a.base ⟶ b.base} {φ : a ⟶ b}
    (h : (proj q i).IsHomLift f φ) : f = φ.base :=
  IsHomLift.eq_of_isHomLift (proj q i) f φ

section Cartesian

theorem isIso_app {a b : Extension q i} (φ : a ⟶ b) [IsIso φ] {U : C} (s : i.obj U ⟶ a.base)
    (t : i.obj U ⟶ b.base) (e : s ≫ φ.base = t) : IsIso (φ.app s t e) := by
  have h1 : φ.base ≫ (inv φ).base = 𝟙 _ := congrArg Hom.base (IsIso.hom_inv_id φ)
  have h2 : (inv φ).base ≫ φ.base = 𝟙 _ := congrArg Hom.base (IsIso.inv_hom_id φ)
  have e' : t ≫ (inv φ).base = s := by rw [← e, Category.assoc, h1, Category.comp_id]
  refine ⟨(inv φ).app t s e', ?_, ?_⟩
  · rw [← comp_app φ (inv φ) s t s e e' (by rw [IsIso.hom_inv_id]; exact Category.comp_id _),
      app_congr (IsIso.hom_inv_id φ) s s _ (Category.comp_id _), id_app]
  · rw [← comp_app (inv φ) φ t s t e' e (by rw [IsIso.inv_hom_id]; exact Category.comp_id _),
      app_congr (IsIso.inv_hom_id φ) t t _ (Category.comp_id _), id_app]

/-- The factorisation of an arrow through an arrow whose components are isomorphisms. -/
noncomputable def factorIso {a b c : Extension q i} (φ : a ⟶ b)
    (h : ∀ {U : C} (s : i.obj U ⟶ a.base) (t) (e : s ≫ φ.base = t), IsIso (φ.app s t e))
    (g : c.base ⟶ a.base) (ψ : c ⟶ b) (e : ψ.base = g ≫ φ.base) : c ⟶ a where
  base := g
  app s t k := ψ.app s (t ≫ φ.base) (by rw [e, ← Category.assoc, k]) ≫
    (have := h t _ rfl; inv (φ.app t (t ≫ φ.base) rfl))
  isOver s t k := by
    have := h t _ rfl
    have := ψ.isOver s (t ≫ φ.base) (by rw [e, ← Category.assoc, k])
    have := φ.isOver t _ rfl
    infer_instance
  nat {U V} m s s' t t' k k' l l' := by
    have := h t _ rfl
    have := h t' _ rfl
    rw [← cancel_mono (φ.app t' _ rfl)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [φ.nat m t t' (t ≫ φ.base) _ rfl rfl l' (by rw [← l', Category.assoc]),
      IsIso.inv_hom_id_assoc, ψ.nat m s s' (t ≫ φ.base)]

theorem isStronglyCartesian_of_isIso {a b : Extension q i} (φ : a ⟶ b)
    (h : ∀ {U : C} (s : i.obj U ⟶ a.base) (t) (e : s ≫ φ.base = t), IsIso (φ.app s t e)) :
    (proj q i).IsStronglyCartesian φ.base φ where
  toIsHomLift := isHomLift_base φ
  universal_property' {c} g ψ hψ := by
    have hb : ψ.base = g ≫ φ.base := (base_eq hψ).symm
    refine ⟨factorIso φ h g ψ hb, ⟨isHomLift_base (factorIso φ h g ψ hb), ?_⟩, ?_⟩
    · refine Hom.ext' hb.symm fun s t e e' => ?_
      obtain rfl : (s ≫ g) ≫ φ.base = t := by rw [Category.assoc]; exact e
      have := h (s ≫ g) _ rfl
      refine (comp_app _ _ s (s ≫ g) _ rfl rfl _).trans ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg _ (IsIso.inv_hom_id _)).trans (Category.comp_id _))
    · rintro χ ⟨hχ, rfl⟩
      have hg : g = χ.base := base_eq hχ
      refine Hom.ext' hg.symm fun s t e e' => ?_
      have := h t _ rfl
      change _ = (χ ≫ φ).app s _ _ ≫ inv _
      rw [comp_app χ φ s t _ e rfl, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The inverse image of an object of the extension. -/
@[simps, implicit_reducible]
def pull (b : Extension q i) {E : S} (f : E ⟶ b.base) : Extension q i where
  base := E
  F := CostructuredArrow.map f ⋙ b.F
  cart h := b.cart ((CostructuredArrow.map f).map h)

/-- The cartesian arrow from the inverse image. -/
@[implicit_reducible]
def pullHom (b : Extension q i) {E : S} (f : E ⟶ b.base) : b.pull f ⟶ b where
  base := f
  app s t e := b.F.map (arrow (𝟙 _) (s ≫ f) t (by simp [← e]))
  isOver s t e := (b.cart (arrow (𝟙 _) (s ≫ f) t (by simp [← e]))).toIsHomLift
  nat h s s' t t' e e' k k' := by
    change b.F.map _ ≫ b.F.map _ = _
    simp only [← b.F.map_comp]
    exact congrArg b.F.map (by ext; simp)

theorem isIso_map (b : Extension q i) {U : C} {s t : i.obj U ⟶ b.base}
    (e : i.map (𝟙 U) ≫ t = s) : IsIso (b.F.map (arrow (𝟙 U) s t e)) := by
  obtain rfl : t = s := by simpa using e
  rw [map_arrow_id]; infer_instance

instance pullHom_isIso (b : Extension q i) {E : S} (f : E ⟶ b.base) {U : C}
    (s : i.obj U ⟶ (b.pull f).base) (t : i.obj U ⟶ b.base) (e : s ≫ (b.pullHom f).base = t) :
    IsIso ((b.pullHom f).app s t e) := by
  change IsIso (b.F.map _)
  exact b.isIso_map _

theorem pullHom_cart (b : Extension q i) {E : S} (f : E ⟶ b.base) :
    (proj q i).IsStronglyCartesian f (b.pullHom f) :=
  isStronglyCartesian_of_isIso (b.pullHom f) fun s t e => b.pullHom_isIso f s t e

instance : (proj q i).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun b _ f =>
    ⟨b.pull f, b.pullHom f, b.pullHom_cart f⟩

/-- The components of a cartesian arrow of the extension are isomorphisms. -/
theorem isIso_app_of_isCartesian {a b : Extension q i} {E E' : S} {f : E ⟶ E'} {φ : a ⟶ b}
    (h0 : (proj q i).IsCartesian f φ) {U : C} (s : i.obj U ⟶ a.base) (t : i.obj U ⟶ b.base)
    (e : s ≫ φ.base = t) : IsIso (φ.app s t e) := by
  have h := cartesian_base h0
  have h1 := b.pullHom_cart φ.base
  have h1' : (proj q i).IsCartesian φ.base (b.pullHom φ.base) :=
    h1.isCartesian_of_isStronglyCartesian
  have h2 : (proj q i).IsCartesian φ.base φ := h
  let m := Functor.IsCartesian.domainUniqueUpToIso (proj q i) φ.base (b.pullHom φ.base) φ
  have h3 : m.hom ≫ b.pullHom φ.base = φ :=
    Functor.IsCartesian.fac (proj q i) φ.base (b.pullHom φ.base) φ
  have h4 : s ≫ m.hom.base ≫ (b.pullHom φ.base).base = t :=
    (congrArg (fun k : a ⟶ b => s ≫ k.base) h3).trans e
  rw [← app_congr h3 s t h4 e, comp_app _ _ s _ t rfl (by rw [Category.assoc, h4]) h4]
  have := isIso_app m.hom s _ rfl
  have := b.pullHom_isIso φ.base (s ≫ m.hom.base) t (by rw [Category.assoc, h4])
  infer_instance

theorem isCartesian_of_isIso {a b : Extension q i} {E E' : S} {f : E ⟶ E'} {φ : a ⟶ b}
    (hφ : (proj q i).IsHomLift f φ)
    (h : ∀ {U : C} (s : i.obj U ⟶ a.base) (t) (e : s ≫ φ.base = t), IsIso (φ.app s t e)) :
    (proj q i).IsCartesian f φ := by
  obtain ⟨⟩ := hφ
  have := isStronglyCartesian_of_isIso φ h
  exact this.isCartesian_of_isStronglyCartesian

end Cartesian

/-! ## The restriction of the extension -/

section Eval

variable (q i)

/-- The arrow given by the equality of the object below `a` with `i(U)`. -/
abbrev unit {q : Z ⥤ C} {i : C ⥤ S} (a : Restr (proj q i) i) : i.obj a.base ⟶ a.pt.base :=
  eqToHom a.isOver.symm

variable {q i}

theorem unit_w {a b : Restr (proj q i) i} (φ : a ⟶ b) :
    unit a ≫ φ.map.base = i.map φ.base ≫ unit b := by
  have := φ.lift
  have h := IsHomLift.fac' (proj q i) (i.map φ.base) φ.map
  change φ.map.base = _ at h
  rw [h]
  simp

/-- The evaluation on the arrows. -/
@[implicit_reducible]
def evalMap {a b : Restr (proj q i) i} (φ : a ⟶ b) :
    a.pt.F.obj (CostructuredArrow.mk (unit a)) ⟶ b.pt.F.obj (CostructuredArrow.mk (unit b)) :=
  φ.map.app (unit a) (i.map φ.base ≫ unit b) (unit_w φ) ≫
    b.pt.F.map (arrow φ.base (i.map φ.base ≫ unit b) (unit b) rfl)

theorem evalMap_eq {a b : Restr (proj q i) i} (φ : a ⟶ b) (t : i.obj a.base ⟶ b.pt.base)
    (e : unit a ≫ φ.map.base = t) (e' : i.map φ.base ≫ unit b = t) :
    evalMap φ = φ.map.app (unit a) t e ≫ b.pt.F.map (arrow φ.base t (unit b) e') := by
  subst e'; rfl

theorem evalMap_over {a b : Restr (proj q i) i} (φ : a ⟶ b) :
    q.IsHomLift φ.base (evalMap φ) := by
  have h1 := φ.map.isOver (unit a) (i.map φ.base ≫ unit b) (unit_w φ)
  have h2 : q.IsHomLift φ.base (b.pt.F.map (arrow φ.base (i.map φ.base ≫ unit b) (unit b) rfl)) :=
    (b.pt.cart (arrow φ.base (i.map φ.base ≫ unit b) (unit b) rfl)).toIsHomLift
  exact IsHomLift.comp_lift_id_left q φ.base _ _

/-- The evaluation, from the restriction of the extension. -/
@[implicit_reducible]
def eval : Restr (proj q i) i ⥤ Z where
  obj a := a.pt.F.obj (CostructuredArrow.mk (unit a))
  map φ := evalMap φ
  map_id a := by
    refine (evalMap_eq (𝟙 a) (unit a) (Category.comp_id _) (by
      change i.map (𝟙 _) ≫ _ = _; simp)).trans ?_
    change (𝟙 a.pt : a.pt ⟶ a.pt).app _ _ _ ≫ a.pt.F.map (arrow (𝟙 _) _ _ _) = _
    rw [id_app, map_arrow_id, Category.comp_id]
  map_comp {a b c} φ ψ := by
    have h1 := unit_w φ
    have h2 := unit_w ψ
    have h3 : (i.map φ.base ≫ unit b) ≫ ψ.map.base = i.map φ.base ≫ i.map ψ.base ≫ unit c := by
      rw [Category.assoc, h2]
    have h4 : i.map (φ ≫ ψ).base ≫ unit c = i.map φ.base ≫ i.map ψ.base ≫ unit c := by
      change i.map (φ.base ≫ ψ.base) ≫ _ = _
      rw [i.map_comp, Category.assoc]
    have h5 : unit a ≫ (φ.map ≫ ψ.map).base = i.map φ.base ≫ i.map ψ.base ≫ unit c :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h3)
    refine (evalMap_eq (φ ≫ ψ) _ h5 h4).trans ?_
    change (φ.map ≫ ψ.map).app _ _ _ ≫ _ = _
    rw [comp_app φ.map ψ.map (unit a) _ _ h1 h3 h5]
    change _ = (φ.map.app _ _ _ ≫ b.pt.F.map _) ≫ ψ.map.app _ _ _ ≫ c.pt.F.map _
    rw [Category.assoc, Category.assoc, ← Category.assoc (b.pt.F.map _),
      ψ.map.nat φ.base _ (unit b) _ (i.map ψ.base ≫ unit c) h3 h2 rfl rfl, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (map_arrow_comp c.pt rfl rfl h4).symm

theorem eval_w : eval ⋙ q = Restr.proj (proj q i) i :=
  CategoryTheory.Functor.ext (fun a => a.pt.over_obj (unit a)) fun a b φ => by
    have := evalMap_over φ
    exact IsHomLift.fac' q φ.base (evalMap φ)

theorem eval_cart {a b : Restr (proj q i) i} {U V : C} {f : U ⟶ V} {φ : a ⟶ b}
    (h : (Restr.proj (proj q i) i).IsCartesian f φ) : q.IsCartesian f (eval.map φ) := by
  have h0 := Restr.isCartesian_map h
  have key : q.IsCartesian φ.base (evalMap φ) := by
    have h1 := isIso_app_of_isCartesian h0 (unit a) (i.map φ.base ≫ unit b) (unit_w φ)
    have h2 := φ.map.isOver (unit a) (i.map φ.base ≫ unit b) (unit_w φ)
    have h3 : q.IsCartesian φ.base
        (b.pt.F.map (arrow φ.base (i.map φ.base ≫ unit b) (unit b) rfl)) :=
      b.pt.cart (arrow φ.base (i.map φ.base ≫ unit b) (unit b) rfl)
    let e := @asIso _ _ _ _ (φ.map.app (unit a) (i.map φ.base ≫ unit b) (unit_w φ)) h1
    have h4 : q.IsHomLift (𝟙 a.base) e.hom := h2
    exact Functor.IsCartesian.of_iso_comp q φ.base _ e
  obtain rfl : a.base = U := IsHomLift.domain_eq (Restr.proj (proj q i) i) f φ
  obtain rfl : b.base = V := IsHomLift.codomain_eq (Restr.proj (proj q i) i) f φ
  obtain rfl : f = φ.base := IsHomLift.eq_of_isHomLift (Restr.proj (proj q i) i) f φ
  exact key

/-- An arrow is determined by its evaluation. -/
theorem app_evalMap {a b : Restr (proj q i) i} (φ : a ⟶ b) {V : C} (k : V ⟶ a.base)
    (s : i.obj V ⟶ a.pt.base) (hk : i.map k ≫ unit a = s) (t : i.obj V ⟶ b.pt.base)
    (e : s ≫ φ.map.base = t) (e' : i.map (k ≫ φ.base) ≫ unit b = t) :
    φ.map.app s t e ≫ b.pt.F.map (arrow (k ≫ φ.base) t (unit b) e') =
      a.pt.F.map (arrow k s (unit a) hk) ≫ evalMap φ := by
  have h1 : i.map k ≫ i.map φ.base ≫ unit b = t := by rw [← e', i.map_comp, Category.assoc]
  rw [← map_arrow_comp b.pt h1 rfl e', ← Category.assoc,
    ← φ.map.nat k s (unit a) t _ e (unit_w φ) hk h1, Category.assoc]
  rfl

theorem eval_faithful [q.IsFibered] [i.Full] : (eval : Restr (proj q i) i ⥤ Z).Faithful where
  map_injective {a b} φ ψ e := by
    have h1 := evalMap_over φ
    have h2 := evalMap_over ψ
    have e : evalMap φ = evalMap ψ := e
    have hb : φ.base = ψ.base := by
      rw [e] at h1
      rw [IsHomLift.fac q φ.base (evalMap ψ), IsHomLift.fac q ψ.base (evalMap ψ)]
    have hb' : φ.map.base = ψ.map.base := by
      rw [← cancel_epi (unit a), unit_w, unit_w, hb]
    refine Restr.Hom.ext hb (Hom.ext' hb' fun {V} s t h h' => ?_)
    let k := i.preimage (s ≫ eqToHom a.isOver)
    have hk : i.map k ≫ unit a = s := by simp [k]
    have ht (θ : a ⟶ b) (hθ : s ≫ θ.map.base = t) : i.map (k ≫ θ.base) ≫ unit b = t := by
      rw [i.map_comp, Category.assoc, ← unit_w, ← Category.assoc, hk, hθ]
    have h3 := app_evalMap φ k s hk t h (ht φ h)
    have h4 := app_evalMap ψ k s hk t h' (ht ψ h')
    refine cart_ext (b.pt.cart (arrow (k ≫ φ.base) t (unit b) (ht φ h))) (𝟙 V)
      (φ.map.isOver s t h) (ψ.map.isOver s t h') ?_
    rw [h3, e, ← h4]
    exact congrArg (_ ≫ b.pt.F.map ·) (by ext; exact congrArg (k ≫ ·) hb.symm)

section Full

variable [q.IsFibered] [i.Full] [i.Faithful] {a b : Restr (proj q i) i} {h : a.base ⟶ b.base}
  {ψ : eval.obj a ⟶ eval.obj b} (hψ : q.IsHomLift h ψ)

/-- The arrow of `C` below an arrow to an object of the restriction. -/
noncomputable def below (a : Restr (proj q i) i) {V : C} (s : i.obj V ⟶ a.pt.base) :
    V ⟶ a.base := i.preimage (s ≫ eqToHom a.isOver)

omit [q.IsFibered] [i.Faithful] in
theorem below_w (a : Restr (proj q i) i) {V : C} (s : i.obj V ⟶ a.pt.base) :
    i.map (below a s) ≫ unit a = s := by simp [below]

omit [q.IsFibered] in
theorem comp_below (a : Restr (proj q i) i) {U V : C} (k : U ⟶ V) (s : i.obj V ⟶ a.pt.base)
    (s' : i.obj U ⟶ a.pt.base) (e : i.map k ≫ s = s') : k ≫ below a s = below a s' :=
  i.map_injective (by simp [below, ← e])

omit [q.IsFibered] [i.Faithful] in
theorem preimage_w {V : C} (s : i.obj V ⟶ a.pt.base) (t : i.obj V ⟶ b.pt.base)
    (e : s ≫ eqToHom a.isOver ≫ i.map h ≫ unit b = t) :
    i.map (below a s ≫ h) ≫ unit b = t := by
  rw [← e]; simp [below]

include hψ in
omit [q.IsFibered] [i.Faithful] in
theorem preimage_over {V : C} (s : i.obj V ⟶ a.pt.base) :
    q.IsHomLift (𝟙 V ≫ below a s ≫ h)
      (a.pt.F.map (arrow (below a s) s (unit a) (below_w a s)) ≫ ψ) := by
  rw [Category.id_comp]
  exact comp_over (a.pt.cart (arrow (below a s) s (unit a) (below_w a s))).toIsHomLift hψ

/-- The components of the arrow with a given evaluation. -/
noncomputable def preimageApp {V : C} (s : i.obj V ⟶ a.pt.base) (t : i.obj V ⟶ b.pt.base)
    (e : s ≫ eqToHom a.isOver ≫ i.map h ≫ unit b = t) :
    a.pt.F.obj (CostructuredArrow.mk s) ⟶ b.pt.F.obj (CostructuredArrow.mk t) :=
  lift (b.pt.cart (arrow (below a s ≫ h) t (unit b) (preimage_w s t e))) (𝟙 V) _
    (preimage_over hψ s)

omit [i.Faithful] in
@[reassoc]
theorem preimageApp_fac {V : C} (s : i.obj V ⟶ a.pt.base) (t : i.obj V ⟶ b.pt.base)
    (e : s ≫ eqToHom a.isOver ≫ i.map h ≫ unit b = t) :
    preimageApp hψ s t e ≫ b.pt.F.map (arrow (below a s ≫ h) t (unit b) (preimage_w s t e)) =
      a.pt.F.map (arrow (below a s) s (unit a) (below_w a s)) ≫ ψ := lift_fac ..

/-- The arrow with a given evaluation. -/
noncomputable def preimageHom : a.pt ⟶ b.pt where
  base := eqToHom a.isOver ≫ i.map h ≫ unit b
  app s t e := preimageApp hψ s t e
  isOver s t e := lift_over ..
  nat {U V} k s s' t t' e e' l l' := by
    have h1 : below a s ≫ h = k ≫ below a s' ≫ h := by
      rw [← Category.assoc, comp_below a k s' s l]
    refine cart_ext (b.pt.cart (arrow (below a s' ≫ h) t' (unit b) (preimage_w s' t' e'))) k
      ?_ ?_ ?_
    · have h2 := comp_over (a.pt.cart (arrow k s s' l)).toIsHomLift
        (lift_over (b.pt.cart (arrow (below a s' ≫ h) t' (unit b) (preimage_w s' t' e'))) (𝟙 V) _
          (preimage_over hψ s'))
      have h3 : (arrow k s s' l).left ≫ 𝟙 V = k := Category.comp_id _
      rw [h3] at h2
      exact h2
    · have h2 := comp_over
        (lift_over (b.pt.cart (arrow (below a s ≫ h) t (unit b) (preimage_w s t e))) (𝟙 U) _
          (preimage_over hψ s)) (b.pt.cart (arrow k t t' l')).toIsHomLift
      have h3 : 𝟙 U ≫ (arrow k t t' l').left = k := Category.id_comp _
      rw [h3] at h2
      exact h2
    · rw [Category.assoc, Category.assoc, preimageApp_fac, ← Category.assoc]
      have h4 := preimage_w s t e
      have h5 : i.map (k ≫ below a s' ≫ h) ≫ unit b = t := by rw [← h1]; exact h4
      have h6 : i.map (k ≫ below a s') ≫ unit a = s := by
        rw [comp_below a k s' s l]; exact below_w a s
      rw [map_arrow_comp a.pt l (below_w a s') h6,
        map_arrow_comp b.pt l' (preimage_w s' t' e') h5]
      refine Eq.trans ?_ ((preimageApp_fac hψ s t e).symm.trans ?_)
      · exact congrArg (a.pt.F.map · ≫ ψ) (by ext; exact comp_below a k s' s l)
      · exact congrArg (_ ≫ b.pt.F.map ·) (by ext; exact h1)

theorem eval_full : (eval : Restr (proj q i) i ⥤ Z).Full where
  map_surjective {a b} ψ := by
    let h : a.base ⟶ b.base := eqToHom (a.pt.over_obj (unit a)).symm ≫ q.map ψ ≫
      eqToHom (b.pt.over_obj (unit b))
    have hψ : q.IsHomLift h ψ := IsHomLift.of_fac q h ψ (a.pt.over_obj (unit a))
      (b.pt.over_obj (unit b)) rfl
    let φ : a ⟶ b := ⟨h, preimageHom hψ, IsHomLift.of_fac' (proj q i) _ _ a.isOver b.isOver rfl⟩
    have h1 : below a (unit a) = 𝟙 _ := i.map_injective (by simp [below])
    have h2 : unit a ≫ eqToHom a.isOver ≫ i.map h ≫ unit b = i.map h ≫ unit b := by simp
    refine ⟨φ, (evalMap_eq φ _ h2 rfl).trans ?_⟩
    refine Eq.trans ?_ ((preimageApp_fac hψ (unit a) (i.map h ≫ unit b) h2).trans ?_)
    · exact congrArg (_ ≫ b.pt.F.map ·) (by ext; simp [h1, φ])
    · refine Eq.trans (congrArg (a.pt.F.map · ≫ ψ) (by ext; exact h1)) ((congrArg (· ≫ ψ)
        (a.pt.map_arrow_id (unit a) (by simp))).trans (Category.id_comp _))

end Full

section EssSurj

variable [q.IsFibered] [i.Full] [i.Faithful]

variable (i) in
/-- The arrows to `i(U)`, as arrows to `U`. -/
@[implicit_reducible]
noncomputable def toOverBase (U : C) : CostructuredArrow i (i.obj U) ⥤ Over U where
  obj s := Over.mk (i.preimage s.hom)
  map {s s'} h := Over.homMk h.left (i.map_injective (by simp))

/-- An object of `Z`, as an object of the restriction of the extension. -/
@[implicit_reducible]
noncomputable def ofObj (z : Z) : Restr (proj q i) i where
  base := q.obj z
  pt :=
    { base := i.obj (q.obj z)
      F := (CartSection.ofObj (p := q) (toOverBase i (q.obj z)) rfl).F
      cart := (CartSection.ofObj (p := q) (toOverBase i (q.obj z)) rfl).cart }
  isOver := rfl

/-- Every object of `Z` is the evaluation of an object, up to an isomorphism over the identity. -/
theorem exists_eval_iso (z : Z) :
    ∃ e : eval.obj (ofObj (q := q) (i := i) z) ≅ z, q.IsHomLift (𝟙 (q.obj z)) e.hom := by
  let c := CartSection.ofObjGlue (p := q) (toOverBase i (q.obj z)) (y := z) rfl
  have h1 : q.IsCartesian (i.preimage (𝟙 (i.obj (q.obj z)))) (c.leg (CostructuredArrow.mk (𝟙 _))) :=
    c.cart (CostructuredArrow.mk (𝟙 _))
  rw [i.preimage_id] at h1
  have := Functor.IsStronglyCartesian.isIso_of_base_isIso q (𝟙 (q.obj z))
    (c.leg (CostructuredArrow.mk (𝟙 _)))
  exact ⟨@asIso _ _ _ _ (c.leg (CostructuredArrow.mk (𝟙 _))) this, h1.toIsHomLift⟩

/-- The restriction of the extension is equivalent to `Z`. -/
theorem eval_isEquivalence : (eval : Restr (proj q i) i ⥤ Z).IsEquivalence where
  faithful := eval_faithful
  full := eval_full
  essSurj := ⟨fun z => ⟨ofObj z, ⟨(exists_eval_iso z).choose⟩⟩⟩

end EssSurj

end Eval

end Extension

end LeanPool.StacksDenseSubsite
