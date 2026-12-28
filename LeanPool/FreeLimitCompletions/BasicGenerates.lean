/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.Existence
public import LeanPool.FreeLimitCompletions.Steps
public import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# A basic family generates

If a family of objects of `R` is basic relative to the class `D`, every object of `R` is obtained
from the objects of the family by limits and colimits with types in `D`, for every class `D`. At
each stage of a basic sequence, the universal property is applied to the full subcategory generated
by the images of the objects of the family: the stage is a retract of this subcategory, hence is
equal to it.

## Main results

* `IsFreeCompletion.dGenerates`: a set generates its free completion;
* `IsStep.dGenerates`, `IsBicolimitD.dGenerates`: the steps and the 2-colimits;
* `IsDBasic.dGenerates`: the theorem;
* `IsDLocalisation.nonempty_equiv` and similar statements: two solutions of the same universal
  problem are equivalent.
-/

@[expose] public section

universe w t u v u' v' u₀ v₀ u₁ u₂ w'

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

variable (D : ShapeClass.{w, t})

section DGenerates

variable {I : Type w} {R : Type u} [Category.{v} R]

/-- A set generates its free completion: a replete full subcategory of the free completion of `I`
which contains `I` and is closed under the limits and the colimits of `D` is the whole category. -/
theorem IsFreeCompletion.dGenerates {j : Discrete I ⥤ R} (hj : IsFreeCompletion D j) :
    DGenerates D (fun x => j.obj ⟨x⟩) := by
  intro P hiso hI hlim hcolim X
  have hR := hj.hasDLimits
  have : HasDLimits D P.FullSubcategory :=
    ⟨fun k => have := hR.hasLimitsOfShape k; have := hlim k; inferInstance,
      fun k => have := hR.hasColimitsOfShape k; have := hcolim k; inferInstance⟩
  have hι : IsDFunctor D P.ι :=
    ⟨fun k => have := hR.hasLimitsOfShape k; have := hlim k; inferInstance,
      fun k => have := hR.hasColimitsOfShape k; have := hcolim k; inferInstance⟩
  obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift P.FullSubcategory (P.lift j fun ⟨x⟩ => hI x)
  have hrι : IsDFunctor D (r ⋙ P.ι) := hr.comp D hι
  let e' : j ⋙ r ⋙ P.ι ≅ j ⋙ 𝟭 R :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e P.ι ≪≫ P.liftCompιIso j _ ≪≫
      (Functor.rightUnitor j).symm
  obtain ⟨α, hα⟩ := (hj.bijective R _ _ hrι (isDFunctor_id D R)).2 e'.hom
  obtain ⟨β, hβ⟩ := (hj.bijective R _ _ (isDFunctor_id D R) hrι).2 e'.inv
  dsimp only at hα hβ
  have hαβ : α ≫ β = 𝟙 _ := (hj.bijective R _ _ hrι hrι).1 (by
    change whiskerLeft j (α ≫ β) = whiskerLeft j (𝟙 _)
    rw [whiskerLeft_comp, hα, hβ, e'.hom_inv_id, whiskerLeft_id'])
  have hβα : β ≫ α = 𝟙 _ := (hj.bijective R _ _ (isDFunctor_id D R) (isDFunctor_id D R)).1 (by
    change whiskerLeft j (β ≫ α) = whiskerLeft j (𝟙 _)
    rw [whiskerLeft_comp, hα, hβ, e'.inv_hom_id, whiskerLeft_id'])
  exact P.prop_of_iso ⟨α.app X, β.app X, congrArg (fun τ => NatTrans.app τ X) hαβ,
    congrArg (fun τ => NatTrans.app τ X) hβα⟩ (r.obj X).property

end DGenerates

/-! ## The steps preserve generation -/

section BasicConditionG

variable {R : Type u} [Category.{v} R]

/-- A functor into a full subcategory is a `D`-functor as soon as its composite with the
inclusion is one: the fully faithful inclusion reflects limits and colimits. -/
lemma isDFunctor_of_comp_ι {X : Type u'} [Category.{v'} X] {P : ObjectProperty R}
    {F : X ⥤ P.FullSubcategory} (h : IsDFunctor D (F ⋙ P.ι)) : IsDFunctor D F :=
  ⟨fun k => have := h.1 k; preservesLimitsOfShape_of_reflects_of_preserves F P.ι,
    fun k => have := h.2 k; preservesColimitsOfShape_of_reflects_of_preserves F P.ι⟩

lemma isDFunctor_lift {X : Type u'} [Category.{v'} X] (P : ObjectProperty R) {F : X ⥤ R}
    (hP : ∀ Y, P (F.obj Y)) (hF : IsDFunctor D F) : IsDFunctor D (P.lift F hP) :=
  isDFunctor_of_comp_ι D (hF.of_iso D (P.liftCompιIso F hP).symm)

lemma hasDLimits_fullSubcategory [hR : HasDLimits D R] (P : ObjectProperty R)
    (hlim : ∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k))
    (hcolim : ∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) :
    HasDLimits D P.FullSubcategory :=
  ⟨fun k => have := hR.hasLimitsOfShape k; have := hlim k; inferInstance,
    fun k => have := hR.hasColimitsOfShape k; have := hcolim k; inferInstance⟩

lemma isDFunctor_ι [hR : HasDLimits D R] (P : ObjectProperty R)
    (hlim : ∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k))
    (hcolim : ∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) : IsDFunctor D P.ι :=
  ⟨fun k => have := hR.hasLimitsOfShape k; have := hlim k; inferInstance,
    fun k => have := hR.hasColimitsOfShape k; have := hcolim k; inferInstance⟩

/-- If restriction along `F` is fully faithful on the `D`-functors `R ⥤ R`, two `D`-functors
`R ⥤ R` that are isomorphic after restriction along `F` are isomorphic. -/
lemma WhiskerBijective.nonempty_iso {R₀ : Type u₀} [Category.{v₀} R₀] {F : R₀ ⥤ R}
    (hF : WhiskerBijective D F R) {G H : R ⥤ R} (hG : IsDFunctor D G) (hH : IsDFunctor D H)
    (e : F ⋙ G ≅ F ⋙ H) : Nonempty (G ≅ H) := by
  obtain ⟨α, hα⟩ := (hF G H hG hH).2 e.hom
  obtain ⟨β, hβ⟩ := (hF H G hH hG).2 e.inv
  dsimp only at hα hβ
  refine ⟨⟨α, β, (hF G G hG hG).1 ?_, (hF H H hH hH).1 ?_⟩⟩
  · change whiskerLeft F (α ≫ β) = whiskerLeft F (𝟙 G)
    rw [whiskerLeft_comp, hα, hβ, e.hom_inv_id, whiskerLeft_id']
  · change whiskerLeft F (β ≫ α) = whiskerLeft F (𝟙 H)
    rw [whiskerLeft_comp, hα, hβ, e.inv_hom_id, whiskerLeft_id']

/-- The same for an adjunction of arrows, whose universal property only reaches the
isomorphisms compatible with the adjoined arrows. -/
lemma IsArrowAdjunction.nonempty_iso [HasDLimits D R] {R₀ : Type u} [Category.{v} R₀]
    {κ : Type w'} {a b : κ → R₀} {F : R₀ ⥤ R} {γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)}
    (hF : IsArrowAdjunction D a b F γ) {G H : R ⥤ R} (hG : IsDFunctor D G)
    (hH : IsDFunctor D H) (e : F ⋙ G ≅ F ⋙ H)
    (he : ∀ k, G.map (γ k) ≫ e.hom.app (b k) = e.hom.app (a k) ≫ H.map (γ k)) :
    Nonempty (G ≅ H) := by
  have he' (k : κ) : H.map (γ k) ≫ e.inv.app (b k) = e.inv.app (a k) ≫ G.map (γ k) := by
    rw [← cancel_epi (e.hom.app (a k)), ← reassoc_of% (he k)]
    simp
  obtain ⟨α, hα⟩ := hF.surjective R G H e.hom hG hH he
  obtain ⟨β, hβ⟩ := hF.surjective R H G e.inv hH hG he'
  refine ⟨⟨α, β, hF.injective R G G hG hG ?_, hF.injective R H H hH hH ?_⟩⟩
  · change whiskerLeft F (α ≫ β) = whiskerLeft F (𝟙 G)
    rw [whiskerLeft_comp, hα, hβ, e.hom_inv_id, whiskerLeft_id']
  · change whiskerLeft F (β ≫ α) = whiskerLeft F (𝟙 H)
    rw [whiskerLeft_comp, hα, hβ, e.inv_hom_id, whiskerLeft_id']

/-- The isomorphism `F ⋙ (r ⋙ P.ι) ≅ F ⋙ 𝟭 R` given by an isomorphism `F ⋙ r ≅ P.lift F hP`. -/
def liftIso {X : Type u'} [Category.{v'} X] {P : ObjectProperty R} {F : X ⥤ R}
    (hP : ∀ Y, P (F.obj Y)) {r : R ⥤ P.FullSubcategory} (e : F ⋙ r ≅ P.lift F hP) :
    F ⋙ r ⋙ P.ι ≅ F ⋙ 𝟭 R :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e P.ι ≪≫ P.liftCompιIso F hP ≪≫
    (Functor.rightUnitor F).symm

@[simp]
lemma liftIso_hom_app {X : Type u'} [Category.{v'} X] {P : ObjectProperty R} {F : X ⥤ R}
    (hP : ∀ Y, P (F.obj Y)) {r : R ⥤ P.FullSubcategory} (e : F ⋙ r ≅ P.lift F hP) (Y : X) :
    (liftIso hP e).hom.app Y = P.ι.map (e.hom.app Y) := by
  simp [liftIso, ObjectProperty.liftCompιIso]

/-- If the family `i₀ : I → R₀` generates `R₀` and if `F : R₀ ⥤ R` is a localisation, an
equalisation or an adjunction of arrows, then the family `F ∘ i₀` generates `R`. -/
theorem IsStep.dGenerates [HasDLimits D R] {R₀ : Type u} [Category.{v} R₀] {I : Type w}
    {i₀ : I → R₀} (hi : DGenerates D i₀) {F : R₀ ⥤ R} (hF : IsStep D F) :
    DGenerates D (fun x => F.obj (i₀ x)) := by
  intro P _ hI hlim hcolim X
  have hFD : IsDFunctor D F := by
    rcases hF with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h.isDFunctor
  have hP : ∀ Y, P (F.obj Y) := hi (P.inverseImage F) inferInstance hI
    (fun k => have := hlim k; have := hFD.1 k; inferInstance)
    (fun k => have := hcolim k; have := hFD.2 k; inferInstance)
  have := hasDLimits_fullSubcategory D P hlim hcolim
  have hι := isDFunctor_ι D P hlim hcolim
  have hψ := isDFunctor_lift D P hP hFD
  have key : ∀ r : R ⥤ P.FullSubcategory, Nonempty (r ⋙ P.ι ≅ 𝟭 R) → P X :=
    fun r ⟨e⟩ => P.prop_of_iso (e.app X) (r.obj X).property
  rcases hF with ⟨κ, s, h⟩ | ⟨κ, a, b, f, g, h⟩ | ⟨κ, a, b, γ, h⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift P.FullSubcategory (P.lift F hP) hψ fun k =>
      (isIso_iff_of_reflects_iso _ P.ι).1 (h.isIso_map k)
    exact key r ((h.bijective R).nonempty_iso D (hr.comp D hι) (isDFunctor_id D R)
      (liftIso hP e))
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift P.FullSubcategory (P.lift F hP) hψ fun k =>
      P.ι.map_injective (h.map_eq k)
    exact key r ((h.bijective R).nonempty_iso D (hr.comp D hι) (isDFunctor_id D R)
      (liftIso hP e))
  · let β (k : κ) : (P.lift F hP).obj (a k) ⟶ (P.lift F hP).obj (b k) :=
      P.fullyFaithfulι.preimage (γ k)
    obtain ⟨r, e, hr, he⟩ := h.exists_lift P.FullSubcategory (P.lift F hP) β hψ
    refine key r (h.nonempty_iso D (hr.comp D hι) (isDFunctor_id D R) (liftIso hP e) ?_)
    intro k
    have := congrArg P.ι.map (he k)
    simp only [Functor.map_comp] at this
    simpa [β] using this

/-- If `G : ∫ Ψ ⥤ R` is a 2-colimit in `Cat_D` and if, on each fibre `Ψ k`, a family `i' k : I → Ψ
k` generates and is carried by `G` to `i` up to isomorphism, then `i` generates `R`. -/
theorem IsBicolimitD.dGenerates {K : Type*} [Category K] {Ψ : K ⥤ Cat.{v, u}}
    {G : Grothendieck Ψ ⥤ R} (hG : IsBicolimitD D Ψ R G) {I : Type w} {i : I → R}
    (i' : ∀ k, I → Ψ.obj k) (hi' : ∀ k, DGenerates D (i' k))
    (e : ∀ k x, G.obj ⟨k, i' k x⟩ ≅ i x) : DGenerates D i := by
  intro P _ hI hlim hcolim X
  have := hG.hasDLimits
  have hP : ∀ p, P (G.obj p) := by
    rintro ⟨k, y⟩
    have hk := hG.isPseudoCocone.2 k
    exact hi' k (P.inverseImage (Grothendieck.ι Ψ k ⋙ G)) inferInstance
      (fun x => P.prop_of_iso (e k x).symm (hI x))
      (fun k' => have := hlim k'; have := hk.1 k'; inferInstance)
      (fun k' => have := hcolim k'; have := hk.2 k'; inferInstance) y
  have hι := isDFunctor_ι D P hlim hcolim
  have := hasDLimits_fullSubcategory D P hlim hcolim
  have hG' : IsPseudoCoconeD D Ψ (P.lift G hP) := by
    refine ⟨fun f hf => ?_, fun k => isDFunctor_of_comp_ι D ?_⟩
    · have : IsIso (P.ι.map ((P.lift G hP).map f)) := hG.isPseudoCocone.1 f hf
      exact isIso_of_reflects_iso _ P.ι
    · exact (hG.isPseudoCocone.2 k).of_iso D
        (isoWhiskerLeft _ (P.liftCompιIso G hP).symm ≪≫ (Functor.associator _ _ _).symm)
  obtain ⟨r, hr, ⟨e'⟩⟩ := hG.exists_lift P.FullSubcategory (P.lift G hP) hG'
  obtain ⟨f⟩ := (hG.bijective R).nonempty_iso D (hr.comp D hι) (isDFunctor_id D R)
    (liftIso hP e')
  exact P.prop_of_iso (f.app X) (r.obj X).property

lemma obj_map_comp_eq {J : Type*} [Preorder J] (Φ : J ⥤ Cat.{v, u}) {a b c : J} (h₁ : a ⟶ b)
    (h₂ : b ⟶ c) (h : a ⟶ c) (y : Φ.obj a) :
    (Φ.map h₂).toFunctor.obj ((Φ.map h₁).toFunctor.obj y) = (Φ.map h).toFunctor.obj y := by
  rw [Subsingleton.elim h (h₁ ≫ h₂), Φ.map_comp, Cat.Hom.comp_toFunctor]
  rfl

namespace BasicSequence

attribute [local instance] linearOrder orderBot orderTop succOrder wellFoundedLT

variable {D} {I : Type w} {i : I → R} (s : BasicSequence D i)

/-- The image of the base in the stage `j`. -/
def stage (j : s.J) (x : I) : s.Φ.obj j :=
  (s.Φ.map (homOfLE bot_le : ⊥ ⟶ j)).toFunctor.obj (s.base.obj ⟨x⟩)

/-- Every stage of a basic sequence is generated by the image of the base. -/
theorem dGenerates_stage (j : s.J) : DGenerates D (s.stage j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    refine (s.isFreeCompletion.dGenerates D).of_iso D fun x => eqToIso ?_
    simp [stage]
  | succ j hj ih =>
    have := s.hasDLimits (Order.succ j)
    refine (IsStep.dGenerates D (R := s.Φ.obj (Order.succ j)) ih (s.isStep j hj)).of_iso D
      fun x => eqToIso (obj_map_comp_eq _ _ _ _ _)
  | isSuccLimit j hj ih =>
    refine IsBicolimitD.dGenerates D (s.isBicolimit j hj) (fun k => s.stage k.val)
      (fun k => ih k.val k.property) fun k x => eqToIso ?_
    exact obj_map_comp_eq _ _ _ _ _

include s in
/-- The base of a basic sequence generates the last stage. The proof uses only the universal
properties of the stages. -/
theorem dGenerates : DGenerates D i := by
  obtain ⟨e⟩ := s.compat
  exact ((s.dGenerates_stage ⊤).comp_equivalence s.equiv).of_iso D fun x => e.app ⟨x⟩

end BasicSequence

/-- **A basic family generates**, for every class `D`: if `i : I → R` is basic, then every object
of `R` is obtained from the objects `i x` by limits and colimits with shapes in `D`. -/
theorem IsDBasic.dGenerates {I : Type w} {i : I → R} (hi : IsDBasic D i) : DGenerates D i :=
  hi.some.dGenerates

end BasicConditionG

/-! ## Uniqueness -/

section Unique

variable (D : ShapeClass.{w, w + 1}) {X X' : Type u} [Category.{v} X] [Category.{v} X']

/-- Two solutions of the same universal problem in `Cat_D` are equivalent. -/
theorem nonempty_equiv_of_bijective {A : Type u₁} [Category.{u₂} A] {F : A ⥤ X} {F' : A ⥤ X'}
    (hX : WhiskerBijective D F X) (hX' : WhiskerBijective D F' X') {r : X ⥤ X'} {r' : X' ⥤ X}
    (hr : IsDFunctor D r) (hr' : IsDFunctor D r') (e : F ⋙ r ≅ F') (e' : F' ⋙ r' ≅ F) :
    Nonempty (X ≌ X') := by
  obtain ⟨i⟩ := hX.nonempty_iso D (hr.comp D hr') (isDFunctor_id D X)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e r' ≪≫ e' ≪≫ (rightUnitor F).symm)
  obtain ⟨i'⟩ := hX'.nonempty_iso D (hr'.comp D hr) (isDFunctor_id D X')
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e' r ≪≫ e ≪≫ (rightUnitor F').symm)
  exact ⟨CategoryTheory.Equivalence.mk r r' i.symm i'⟩

variable {D}

theorem IsFreeCompletion.nonempty_equiv {A : Type u₁} [Category.{u₂} A] {F : A ⥤ X} {F' : A ⥤ X'}
    (h : IsFreeCompletion D F) (h' : IsFreeCompletion D F') : Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X' F'
  obtain ⟨r', hr', ⟨e'⟩⟩ := h'.exists_lift X F
  exact nonempty_equiv_of_bijective D (h.bijective X) (h'.bijective X') hr hr' e e'

theorem IsBicolimitD.nonempty_equiv {K : Type u₁} [Category.{u₂} K] {Ψ : K ⥤ Cat.{v, u}}
    {F : Grothendieck Ψ ⥤ X} {F' : Grothendieck Ψ ⥤ X'}
    (h : IsBicolimitD D Ψ X F) (h' : IsBicolimitD D Ψ X' F') : Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X' F' h'.isPseudoCocone
  obtain ⟨r', hr', ⟨e'⟩⟩ := h'.exists_lift X F h.isPseudoCocone
  exact nonempty_equiv_of_bijective D (h.bijective X) (h'.bijective X') hr hr' e e'

variable {R : Type u} [Category.{v} R] {κ : Type w}

theorem IsDLocalisation.nonempty_equiv {s : κ → Arrow R} {F : R ⥤ X} {F' : R ⥤ X'}
    (h : IsDLocalisation D s F) (h' : IsDLocalisation D s F') : Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X' F' h'.isDFunctor h'.isIso_map
  obtain ⟨r', hr', ⟨e'⟩⟩ := h'.exists_lift X F h.isDFunctor h.isIso_map
  exact nonempty_equiv_of_bijective D (h.bijective X) (h'.bijective X') hr hr' e e'

theorem IsDEqualisation.nonempty_equiv {a b : κ → R} {f g : ∀ k, a k ⟶ b k} {F : R ⥤ X}
    {F' : R ⥤ X'} (h : IsDEqualisation D f g F) (h' : IsDEqualisation D f g F') :
    Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X' F' h'.isDFunctor h'.map_eq
  obtain ⟨r', hr', ⟨e'⟩⟩ := h'.exists_lift X F h.isDFunctor h.map_eq
  exact nonempty_equiv_of_bijective D (h.bijective X) (h'.bijective X') hr hr' e e'

theorem IsArrowAdjunction.nonempty_equiv {a b : κ → R} {F : R ⥤ X} {F' : R ⥤ X'}
    {γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)} {γ' : ∀ k, F'.obj (a k) ⟶ F'.obj (b k)}
    (h : IsArrowAdjunction D a b F γ) (h' : IsArrowAdjunction D a b F' γ') :
    Nonempty (X ≌ X') := by
  have := h.hasDLimits
  have := h'.hasDLimits
  obtain ⟨r, e, hr, he⟩ := h.exists_lift X' F' γ' h'.isDFunctor
  obtain ⟨r', e', hr', he'⟩ := h'.exists_lift X F γ h.isDFunctor
  obtain ⟨i⟩ := h.nonempty_iso D (hr.comp D hr') (isDFunctor_id D X)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e r' ≪≫ e' ≪≫ (rightUnitor F).symm)
    (fun k => by simp [he', ← Functor.map_comp_assoc, he])
  obtain ⟨i'⟩ := h'.nonempty_iso D (hr'.comp D hr) (isDFunctor_id D X')
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e' r ≪≫ e ≪≫ (rightUnitor F').symm)
    (fun k => by simp [he, ← Functor.map_comp_assoc, he'])
  exact ⟨CategoryTheory.Equivalence.mk r r' i.symm i'⟩

end Unique

end

end LeanPool.FreeLimitCompletions
