/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.StacksDenseSubsite.Converse
public import LeanPool.StacksDenseSubsite.Extension

/-!
# The extension of a stack is a stack

Let `C` be a dense subsite of `S`, with a fully faithful functor `i : C ⥤ S`. We show that the
extension to `S` of a stack over `C` is a stack. A fibred category equivalent to a stack is a stack,
thus the restriction to `C` of the extension is a stack; and the arrows and the objects of the
extension are glued along the objects of `C`.

## Main definitions

* `IsEquivOver`: the equivalences between two categories over a base.

## Main results

* `IsDescentStack.of_equiv`: a fibred category equivalent to a stack is a stack;
* `Extension.gluesHom`, `Extension.gluesObj`: gluing in the extension;
* `Extension.isDescentStack`: the extension of a stack is a stack.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory

open scoped CategoryTheory.BasedFunctor

namespace LeanPool.StacksDenseSubsite

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S]

/-! ## Equivalences over a base -/

/-- A functor over `C` is an equivalence over `C` if it is fully faithful, and if every object is
isomorphic to an image by an isomorphism over an identity. -/
structure IsEquivOver {A : BasedCategory.{v₂, u₂} C} {B : BasedCategory.{v₃, u₃} C}
    (Θ : A ⥤ᵇ B) : Prop where
  full : Θ.toFunctor.Full
  faithful : Θ.toFunctor.Faithful
  exists_iso : ∀ b : B.obj, ∃ (a : A.obj) (e : Θ.obj a ≅ b), A.p.obj a = B.p.obj b ∧
    B.p.IsHomLift (𝟙 (B.p.obj b)) e.hom

section Transfer

variable {A : BasedCategory.{v₂, u₂} C} {B : BasedCategory.{v₃, u₃} C} {Θ : A ⥤ᵇ B}
  (hΘ : IsEquivOver Θ)

include hΘ

/-- An equivalence over `C` reflects the cartesian arrows. -/
theorem IsEquivOver.reflects_cart {R T : C} {f : R ⟶ T} {a b : A.obj} {φ : a ⟶ b}
    (h : B.p.IsCartesian f (Θ.map φ)) : A.p.IsCartesian f φ where
  toIsHomLift := (Θ.isHomLift_iff f φ).1 h.toIsHomLift
  universal_property {a'} φ' h' := by
    have := hΘ.full
    have := hΘ.faithful
    have h1 := Θ.preserves_isHomLift f φ'
    let χ := Functor.IsCartesian.map B.p f (Θ.map φ) (Θ.map φ')
    have hχ : B.p.IsHomLift (𝟙 R) χ := inferInstance
    have eχ : χ ≫ Θ.map φ = Θ.map φ' := Functor.IsCartesian.fac ..
    obtain ⟨ψ, hψ⟩ := Θ.toFunctor.map_surjective χ
    refine ⟨ψ, ⟨(Θ.isHomLift_iff _ ψ).1 (by rw [hψ]; exact hχ), Θ.toFunctor.map_injective (by
      rw [Θ.map_comp, hψ, eχ])⟩, ?_⟩
    rintro ψ' ⟨h2, h3⟩
    refine Θ.toFunctor.map_injective ?_
    have h4 := Θ.preserves_isHomLift (𝟙 R) ψ'
    rw [hψ]
    exact Functor.IsCartesian.map_uniq B.p f (Θ.map φ) (Θ.map φ') (Θ.map ψ')
      (by rw [← Θ.map_comp, h3])

variable (hc : ∀ ⦃R T : C⦄ (f : R ⟶ T) ⦃a b : A.obj⦄ (φ : a ⟶ b), A.p.IsCartesian f φ →
  B.p.IsCartesian f (Θ.map φ))

variable {U : C} {I : Type u₁} [Category.{v₁} I] {P : I ⥤ Over U}

include hc in
/-- The objects are glued in a category equivalent to a category where they are glued. -/
theorem IsEquivOver.gluesObj (h : GluesObj B.p P) : GluesObj A.p P := fun D => by
  have := hΘ.full
  have := hΘ.faithful
  obtain ⟨c⟩ := h ⟨D.F ⋙ Θ.toFunctor, fun k => hc _ _ (D.cart k)⟩
  obtain ⟨a, e, ha, he⟩ := hΘ.exists_iso c.pt
  obtain ⟨pt, isOver, leg, cart, w⟩ := c
  subst isOver
  have he' : B.p.IsHomLift (𝟙 (B.p.obj pt)) e.symm.hom := IsHomLift.lift_id_inv ..
  have h1 (j : I) : Θ.map (Θ.toFunctor.preimage (leg j ≫ e.inv)) = leg j ≫ e.inv :=
    Θ.toFunctor.map_preimage _
  exact ⟨{
    pt := a
    isOver := ha
    leg := fun j => Θ.toFunctor.preimage (leg j ≫ e.inv)
    cart := fun j => hΘ.reflects_cart (by
      rw [h1]
      have := cart j
      exact Functor.IsCartesian.of_comp_iso B.p (P.obj j).hom (leg j) e.symm)
    w := fun {j j'} k => Θ.toFunctor.map_injective (by
      rw [Θ.map_comp, h1, h1, ← Category.assoc]
      exact congrArg (· ≫ e.inv) (w k)) }⟩

include hc in
/-- The arrows are glued in a category equivalent to a category where they are glued. -/
theorem IsEquivOver.gluesHom (h : GluesHom B.p P) : GluesHom A.p P := by
  intro D c E' g w hw β hβ hβw
  have := hΘ.full
  have := hΘ.faithful
  let D' : CartSection B.p P := ⟨D.F ⋙ Θ.toFunctor, fun k => hc _ _ (D.cart k)⟩
  let c' : D'.Glue :=
    { pt := Θ.obj c.pt
      isOver := (Θ.w_obj _).trans c.isOver
      leg := fun j => Θ.map (c.leg j)
      cart := fun j => hc _ _ (c.cart j)
      w := fun k => (Θ.map_comp _ _).symm.trans (congrArg Θ.map (c.w k)) }
  obtain ⟨φ, ⟨hφ, eφ⟩, hu⟩ := h D' c' g (w := Θ.obj w) ((Θ.w_obj _).trans hw)
    (fun j => Θ.map (β j)) (fun j => have := hβ j; Θ.preserves_isHomLift _ (β j))
    (fun k => (Θ.map_comp _ _).symm.trans (congrArg Θ.map (hβw k)))
  obtain ⟨ψ, rfl⟩ := Θ.toFunctor.map_surjective φ
  refine ⟨ψ, ⟨(Θ.isHomLift_iff g ψ).1 hφ, fun j => Θ.toFunctor.map_injective
    ((Θ.map_comp _ _).trans (eφ j))⟩, fun ψ' h' => Θ.toFunctor.map_injective (hu _
    ⟨have := h'.1; Θ.preserves_isHomLift g ψ', fun j => (Θ.map_comp _ _).symm.trans
      (congrArg Θ.map (h'.2 j))⟩)⟩

end Transfer

/-- A fibred category which is equivalent to a stack is a stack. -/
theorem IsDescentStack.of_equiv {A : BasedCategory.{v₂, u₂} C} {B : BasedCategory.{v₃, u₃} C}
    {Θ : A ⥤ᵇ B} (hΘ : IsEquivOver Θ) (hA : A.p.IsFibered)
    (hc : ∀ ⦃R T : C⦄ (f : R ⟶ T) ⦃a b : A.obj⦄ (φ : a ⟶ b), A.p.IsCartesian f φ →
      B.p.IsCartesian f (Θ.map φ)) {J : GrothendieckTopology C} (hB : IsDescentStack B.p J) :
    IsDescentStack A.p J where
  isFibered := hA
  gluesHom _ R hR := hΘ.gluesHom hc (hB.gluesHom R hR)
  gluesObj _ R hR := hΘ.gluesObj hc (hB.gluesObj R hR)

/-! ## Gluing in the extension -/

namespace Extension

variable {Z : Type u₂} [Category.{v₂} Z] {q : Z ⥤ C} {i : C ⥤ S}

theorem inv_over {V : C} {x y : Z} {φ : x ⟶ y} (h : q.IsHomLift (𝟙 V) φ) (h' : IsIso φ) :
    q.IsHomLift (𝟙 V) (inv φ) := IsHomLift.lift_id_inv_isIso q V φ

theorem base_of_lift {a : Restr (proj q i) i} {b : Extension q i} {f : i.obj a.base ⟶ b.base}
    {φ : a.pt ⟶ b} (h : (proj q i).IsHomLift f φ) : unit a ≫ φ.base = f := by
  have h1 := IsHomLift.fac' (proj q i) f φ
  change φ.base = _ at h1
  rw [h1]
  simp

/-- Compatibility of the components with the arrows of the restriction. -/
theorem app_unit_nat {a a' : Restr (proj q i) i} (ψ : a ⟶ a') {b : Extension q i} {γ : a.pt ⟶ b}
    {γ' : a'.pt ⟶ b} (h : ψ.map ≫ γ' = γ) (t : i.obj a.base ⟶ b.base)
    (t' : i.obj a'.base ⟶ b.base) (e : unit a ≫ γ.base = t) (e' : unit a' ≫ γ'.base = t')
    (k : i.map ψ.base ≫ t' = t) :
    γ.app (unit a) t e ≫ b.F.map (arrow ψ.base t t' k) =
      evalMap ψ ≫ γ'.app (unit a') t' e' := by
  subst h
  have h1 : (i.map ψ.base ≫ unit a') ≫ γ'.base = t := by rw [Category.assoc, e', k]
  rw [comp_app ψ.map γ' (unit a) _ t (unit_w ψ) h1 e, Category.assoc,
    ← γ'.nat ψ.base _ (unit a') t t' h1 e' rfl k, ← Category.assoc]
  rfl

variable {E : S} (D : CartSection (proj q i) (CostructuredArrow.toOver i E))

/-- A cartesian section of the extension, with values in the restriction. -/
@[implicit_reducible]
def sectionRestr : CostructuredArrow i E ⥤ Restr (proj q i) i where
  obj s := ⟨s.left, D.F.obj s, D.over_left s⟩
  map h := ⟨h.left, D.F.map h, (D.cart h).toIsHomLift⟩
  map_id s := Restr.Hom.ext rfl (D.F.map_id s)
  map_comp h k := Restr.Hom.ext rfl (D.F.map_comp h k)

theorem sectionRestr_cart {s s' : CostructuredArrow i E} (h : s ⟶ s') :
    (Restr.proj (proj q i) i).IsCartesian h.left ((sectionRestr D).map h) :=
  Restr.isCartesian_of_map (Restr.isHomLift_base ((sectionRestr D).map h)) (D.cart h)

/-- The object of the extension which glues a cartesian section. -/
@[implicit_reducible]
def glued : Extension q i where
  base := E
  F := sectionRestr D ⋙ eval
  cart h := eval_cart (sectionRestr_cart D h)

section

variable {D}

theorem isIso_section {s s' : CostructuredArrow i E} (h : s ⟶ s') {V : C}
    (r : i.obj V ⟶ (D.F.obj s).base) (r' : i.obj V ⟶ (D.F.obj s').base)
    (e : r ≫ (D.F.map h).base = r') : IsIso ((D.F.map h).app r r' e) :=
  isIso_app_of_isCartesian (D.cart h) r r' e

end

section Hom

variable [q.IsFibered]

omit [q.IsFibered] in
/-- The arrows are glued in the extension along the arrows from the objects of `C`. -/
theorem gluesHom [i.Full] (E : S) :
    GluesHom (proj q i) (CostructuredArrow.toOver i E) := GluesHom.of_id fun D c w hw β hβ hβw => by
  obtain ⟨pt, isOver, leg, cart, lw⟩ := c
  subst isOver
  let R := sectionRestr D
  have hl {V : C} (s : i.obj V ⟶ pt.base) :
      unit (R.obj (CostructuredArrow.mk s)) ≫ (leg (CostructuredArrow.mk s)).base = s :=
    base_of_lift (a := R.obj (CostructuredArrow.mk s)) (cart (CostructuredArrow.mk s)).toIsHomLift
  let j : pt.base ⟶ w.base := eqToHom hw.symm
  have hj {V : C} (s : i.obj V ⟶ pt.base) :
      unit (R.obj (CostructuredArrow.mk s)) ≫ (β (CostructuredArrow.mk s)).base = s ≫ j := by
    have h1 : (proj q i).IsHomLift s (β (CostructuredArrow.mk s)) := hβ (CostructuredArrow.mk s)
    exact base_of_lift (a := R.obj (CostructuredArrow.mk s))
      (IsHomLift.lift_comp_eqToHom (proj q i) s (β (CostructuredArrow.mk s)) hw.symm)
  have iso {V : C} (s : i.obj V ⟶ pt.base) :
      IsIso ((leg (CostructuredArrow.mk s)).app (unit (R.obj (CostructuredArrow.mk s))) s (hl s)) :=
    isIso_app_of_isCartesian (cart (CostructuredArrow.mk s)) _ _ _
  let f : pt ⟶ w :=
    { base := j
      app := fun {V} s t e => have := iso s
        inv ((leg (CostructuredArrow.mk s)).app (unit (R.obj (CostructuredArrow.mk s))) s (hl s)) ≫
          (β (CostructuredArrow.mk s)).app (unit (R.obj (CostructuredArrow.mk s))) t
            ((hj s).trans e)
      isOver := fun {V} s t e => by
        have h1 := iso s
        have h2 := (leg (CostructuredArrow.mk s)).isOver (unit (R.obj (CostructuredArrow.mk s))) s
          (hl s)
        have h3 := (β (CostructuredArrow.mk s)).isOver (unit (R.obj (CostructuredArrow.mk s))) t
          ((hj s).trans e)
        have h4 := comp_over (inv_over h2 h1) h3
        rwa [Category.id_comp] at h4
      nat := fun {V V'} k s s' t t' e e' l l' => by
        have h1 := iso s
        have h2 := iso s'
        let ψ : R.obj (CostructuredArrow.mk s) ⟶ R.obj (CostructuredArrow.mk s') :=
          R.map (arrow k s s' l)
        have h3 := app_unit_nat ψ (γ := leg (CostructuredArrow.mk s))
          (γ' := leg (CostructuredArrow.mk s')) (lw (arrow k s s' l)) s s' (hl s) (hl s') l
        have h4 := app_unit_nat ψ (γ := β (CostructuredArrow.mk s))
          (γ' := β (CostructuredArrow.mk s')) (hβw (arrow k s s' l)) t t' ((hj s).trans e)
          ((hj s').trans e') l'
        have h5 : arrow ψ.base s s' l = arrow k s s' l := rfl
        rw [← cancel_epi ((leg (CostructuredArrow.mk s)).app
          (unit (R.obj (CostructuredArrow.mk s))) s (hl s)), Category.assoc,
          IsIso.hom_inv_id_assoc]
        refine Eq.trans ?_ h4.symm
        rw [← Category.assoc]
        refine (congrArg (· ≫ _) h3).trans ?_
        rw [Category.assoc, IsIso.hom_inv_id_assoc] }
  have hf (s : CostructuredArrow i pt.base) : leg s ≫ f = β s := by
    have h0 : (β s).base = (leg s).base ≫ j := by
      refine (cancel_epi (unit (R.obj s))).1 ?_
      rw [← Category.assoc]
      exact (hj s.hom).trans (congrArg (· ≫ j) (hl s.hom)).symm
    refine Hom.ext' h0.symm fun {V} r t e e' => ?_
    let m := r ≫ (leg s).base
    have e'' : m ≫ j = t := by rw [← e', h0, Category.assoc]
    have hk := below_w (R.obj s) r
    have hs : i.map (below (R.obj s) r) ≫ s.hom = m := by
      have h1 : unit (R.obj s) ≫ (leg s).base = s.hom := hl s.hom
      rw [← h1, ← Category.assoc, hk]
    let k : CostructuredArrow.mk m ⟶ s := CostructuredArrow.homMk (below (R.obj s) r) hs
    have e1 : unit (R.obj (CostructuredArrow.mk m)) ≫ (D.F.map k).base = r :=
      (unit_w (R.map k)).trans hk
    have h1 := isIso_section k _ _ e1
    have h2 := iso m
    have h3 : (D.F.map k).app _ r e1 ≫ (leg s).app r m rfl = (leg (CostructuredArrow.mk m)).app _ m
        (hl m) :=
      (comp_app _ _ _ _ _ e1 rfl (by rw [lw k]; exact hl m)).symm.trans
        (app_congr (lw k) _ _ _ _)
    have h4 : (D.F.map k).app _ r e1 ≫ (β s).app r t e' = (β (CostructuredArrow.mk m)).app _ t
        ((hj m).trans e'') :=
      (comp_app _ _ _ _ _ e1 e' (by rw [hβw k]; exact (hj m).trans e'')).symm.trans
        (app_congr (hβw k) _ _ _ _)
    rw [comp_app (leg s) f r m t rfl e'' e, ← cancel_epi ((D.F.map k).app _ r e1), ← Category.assoc,
      h3, h4]
    exact IsIso.hom_inv_id_assoc _ _
  refine ⟨f, ⟨IsHomLift.of_fac' (proj q i) _ _ rfl hw (by change j = _; simp [j]), hf⟩, ?_⟩
  rintro f' ⟨h1, h2⟩
  have hb : f'.base = j := by
    have h1 : (proj q i).IsHomLift (𝟙 ((proj q i).obj pt)) f' := h1
    refine (IsHomLift.fac' (proj q i) (𝟙 ((proj q i).obj pt)) f').trans ?_
    simp [j]
  refine Hom.ext' hb fun {V} s t e e' => ?_
  have h3 := iso s
  have h4 := comp_app (leg (CostructuredArrow.mk s)) f' _ s t (hl s) e
    (by rw [h2]; exact (hj s).trans e')
  have h5 := comp_app (leg (CostructuredArrow.mk s)) f _ s t (hl s) e'
    (by rw [hf]; exact (hj s).trans e')
  rw [← cancel_epi ((leg (CostructuredArrow.mk s)).app
    (unit (R.obj (CostructuredArrow.mk s))) s (hl s)), ← h4, ← h5]
  exact app_congr ((h2 _).trans (hf _).symm) _ _ _ _

end Hom

section Obj

variable [i.Full]

/-- The arrow to `s` given by an arrow to the object below its value. -/
noncomputable def secArrow (s : CostructuredArrow i E) {V : C} (r : i.obj V ⟶ (D.F.obj s).base)
    (t : i.obj V ⟶ E) (e : r ≫ eqToHom (D.over_left s) ≫ s.hom = t) :
    CostructuredArrow.mk t ⟶ s :=
  CostructuredArrow.homMk (below ((sectionRestr D).obj s) r) (by
    rw [← e]
    simp [below])

theorem secArrow_base (s : CostructuredArrow i E) {V : C} (r : i.obj V ⟶ (D.F.obj s).base)
    (t : i.obj V ⟶ E) (e : r ≫ eqToHom (D.over_left s) ≫ s.hom = t) :
    unit ((sectionRestr D).obj (CostructuredArrow.mk t)) ≫ (D.F.map (secArrow D s r t e)).base =
      r :=
  by
    change unit ((sectionRestr D).obj (CostructuredArrow.mk t)) ≫
      ((sectionRestr D).map (secArrow D s r t e)).map.base = r
    exact (unit_w ((sectionRestr D).map (secArrow D s r t e))).trans
      (below_w ((sectionRestr D).obj s) r)

/-- The comparison of the values of a cartesian section. -/
noncomputable def secApp (s : CostructuredArrow i E) {V : C} (r : i.obj V ⟶ (D.F.obj s).base)
    (t : i.obj V ⟶ E) (e : r ≫ eqToHom (D.over_left s) ≫ s.hom = t) :
    (glued D).F.obj (CostructuredArrow.mk t) ⟶ (D.F.obj s).F.obj (CostructuredArrow.mk r) :=
  (D.F.map (secArrow D s r t e)).app (unit ((sectionRestr D).obj (CostructuredArrow.mk t))) r
    (secArrow_base D s r t e)

instance (s : CostructuredArrow i E) {V : C} (r : i.obj V ⟶ (D.F.obj s).base)
    (t : i.obj V ⟶ E) (e : r ≫ eqToHom (D.over_left s) ≫ s.hom = t) :
    IsIso (secApp D s r t e) := isIso_section _ _ _ _

theorem secApp_over (s : CostructuredArrow i E) {V : C} (r : i.obj V ⟶ (D.F.obj s).base)
    (t : i.obj V ⟶ E) (e : r ≫ eqToHom (D.over_left s) ≫ s.hom = t) :
    q.IsHomLift (𝟙 V) (secApp D s r t e) := Hom.isOver ..

variable [i.Faithful]

theorem comp_secArrow (s : CostructuredArrow i E) {U V : C} (k : U ⟶ V)
    (r : i.obj U ⟶ (D.F.obj s).base) (r' : i.obj V ⟶ (D.F.obj s).base) (t : i.obj U ⟶ E)
    (t' : i.obj V ⟶ E) (e : r ≫ eqToHom (D.over_left s) ≫ s.hom = t)
    (e' : r' ≫ eqToHom (D.over_left s) ≫ s.hom = t') (l : i.map k ≫ r' = r)
    (l' : i.map k ≫ t' = t) : arrow k t t' l' ≫ secArrow D s r' t' e' = secArrow D s r t e := by
  apply CostructuredArrow.hom_ext _ _
  exact comp_below ((sectionRestr D).obj s) k r' r l

/-- The arrow from the value of a cartesian section to the glued object. -/
@[implicit_reducible]
noncomputable def gluedLeg (s : CostructuredArrow i E) : D.F.obj s ⟶ glued D where
  base := eqToHom (D.over_left s) ≫ s.hom
  app r t e := inv (secApp D s r t e)
  isOver {V} r t e := by
    have := secApp_over D s r t e
    exact IsHomLift.lift_id_inv_isIso q V _
  nat {U V} k r r' t t' e e' l l' := by
    have h := app_unit_nat ((sectionRestr D).map (arrow k t t' l'))
      (γ := D.F.map (secArrow D s r t e)) (γ' := D.F.map (secArrow D s r' t' e'))
      ((D.F.map_comp _ _).symm.trans (congrArg D.F.map (comp_secArrow D s k r r' t t' e e' l l')))
      r r' (secArrow_base D s r t e) (secArrow_base D s r' t' e') l
    have h' : secApp D s r t e ≫ (D.F.obj s).F.map (arrow k r r' l) =
        (glued D).F.map (arrow k t t' l') ≫ secApp D s r' t' e' := h
    rw [IsIso.comp_inv_eq, Category.assoc, ← h', IsIso.inv_hom_id_assoc]

theorem gluedLeg_over (s : CostructuredArrow i E) :
    (proj q i).IsHomLift s.hom (gluedLeg D s) :=
  IsHomLift.of_fac' (proj q i) _ _ (D.over_left s) rfl (by
    change eqToHom _ ≫ s.hom = _; simp)

theorem map_gluedLeg {s s' : CostructuredArrow i E} (h : s ⟶ s') :
    D.F.map h ≫ gluedLeg D s' = gluedLeg D s := by
  have hb : (D.F.map h).base ≫ (gluedLeg D s').base = (gluedLeg D s).base := by
    have h1 := (D.cart h).toIsHomLift
    have h2 := comp_over h1 (gluedLeg_over D s')
    have h3 : ((CostructuredArrow.toOver i E).map h).left ≫ s'.hom = s.hom :=
      CostructuredArrow.w h
    rw [h3] at h2
    have h4 := @IsHomLift.fac' _ _ _ _ (proj q i) _ _ _ _ s.hom _ h2
    have h5 := gluedLeg_over D s
    exact h4.trans (IsHomLift.fac' (proj q i) s.hom (gluedLeg D s)).symm
  refine Hom.ext' hb fun {V} r t e e' => ?_
  let r' := r ≫ (D.F.map h).base
  have e2 : r' ≫ (gluedLeg D s').base = t := by
    rw [Category.assoc, hb]; exact e'
  rw [comp_app (D.F.map h) (gluedLeg D s') r r' t rfl e2 e]
  change _ ≫ inv (secApp D s' r' t e2) = inv (secApp D s r t e')
  rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp]
  have h6 : secArrow D s r t e' ≫ h = secArrow D s' r' t e2 := by
    ext
    refine i.map_injective ?_
    have h7 := unit_w ((sectionRestr D).map h)
    refine (cancel_mono (unit ((sectionRestr D).obj s'))).1 ?_
    refine Eq.trans ?_ (below_w ((sectionRestr D).obj s') r').symm
    change i.map (below ((sectionRestr D).obj s) r ≫ h.left) ≫ _ = _
    rw [i.map_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) h7.symm).trans ?_
    rw [← Category.assoc, below_w]
    rfl
  exact (comp_app _ _ _ _ _ (secArrow_base D s r t e') rfl
    (by rw [← D.F.map_comp, h6]; exact secArrow_base D s' r' t e2)).symm.trans
      (app_congr ((D.F.map_comp _ _).symm.trans (congrArg D.F.map h6)) _ _ _ _)

/-- The objects are glued in the extension along the arrows from the objects of `C`. -/
theorem gluesObj (E : S) : GluesObj (proj q i) (CostructuredArrow.toOver i E) :=
  fun D => ⟨{
    pt := glued D
    isOver := rfl
    leg := gluedLeg D
    cart := fun s => isCartesian_of_isIso (gluedLeg_over D s) fun r t e => by
      change IsIso (inv (secApp D s r t e))
      infer_instance
    w := fun h => map_gluedLeg D h }⟩

end Obj

/-! ## The equivalence -/

section Main

variable [i.Full] [i.Faithful]

/-- The evaluation, as a functor over `C`. -/
@[implicit_reducible]
def evalBased (q : Z ⥤ C) (i : C ⥤ S) : BasedCategory.ofFunctor (Restr.proj (proj q i) i) ⥤ᵇ
    BasedCategory.ofFunctor q where
  toFunctor := eval
  w := eval_w

theorem evalBased_isEquivOver [q.IsFibered] : IsEquivOver (evalBased q i) where
  full := eval_full (q := q) (i := i)
  faithful := eval_faithful (q := q) (i := i)
  exists_iso z := by
    obtain ⟨e, he⟩ := exists_eval_iso (q := q) (i := i) z
    exact ⟨ofObj z, e, rfl, he⟩

/-- The extension of a stack over a dense subsite is a stack. -/
theorem isDescentStack {J : GrothendieckTopology C} {K : GrothendieckTopology S}
    [i.IsDenseSubsite J K] (hq : IsDescentStack q J) : IsDescentStack (proj q i) K :=
  have := hq.isFibered
  isDescentStack_of_restr (J := J)
    (IsDescentStack.of_equiv (A := BasedCategory.ofFunctor (Restr.proj (proj q i) i))
      (B := BasedCategory.ofFunctor q) (evalBased_isEquivOver (q := q) (i := i))
      (inferInstanceAs (Restr.proj (proj q i) i).IsFibered)
      (fun _ _ _ _ _ _ h => eval_cart h) hq)
    (fun E => gluesHom E) (fun E => gluesObj E)

end Main

end Extension

end LeanPool.StacksDenseSubsite
