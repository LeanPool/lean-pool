/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GiraudTheorem.Basic
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Exactness properties of the categories of presheaves of sets

## Main results

* `isUniversalColimit_type`, `isUniversalColimit_presheaf`: the colimits of sets, and those of
  presheaves of sets, are universal.
* `coproductDisjoint_presheaf`: the coproducts of presheaves of sets are disjoint.
* `isPullback_type`, `isPullback_presheaf`: an equivalence relation in the category of sets, or of
  presheaves of sets, is the kernel pair of its coequalizer.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite TypeCat

namespace LeanPool.GiraudTheorem

/-! ## Sets -/

/-- Colimits of sets are universal: a cocone cartesian over a colimit cocone is a colimit. -/
theorem isUniversalColimit_type {K : Type u} [Category.{w} K] {F : K ⥤ Type v} {c : Cocone F}
    (hc : IsColimit c) : IsUniversalColimit c := by
  classical
  intro F' c' α f h _ H
  have hsurj : ∀ y : c'.pt, ∃ (j : K) (x : F'.obj j), c'.ι.app j x = y := fun y => by
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hc (f y)
    obtain ⟨z, hz, -⟩ := Types.exists_of_isPullback (H j) y x hx.symm
    exact ⟨j, z, hz⟩
  have hinj : ∀ (j : K) (x x' : F'.obj j), c'.ι.app j x = c'.ι.app j x' →
      α.app j x = α.app j x' → x = x' := fun j x x' h₁ h₂ =>
    Types.ext_of_isPullback (H j) h₁ h₂
  have hcomm : ∀ (j : K) (x : F'.obj j), f (c'.ι.app j x) = c.ι.app j (α.app j x) := fun j x =>
    ConcreteCategory.congr_hom (H j).w x
  -- the value over a point of the base, as a function on the fibre
  let val (s : Cocone F') (j : K) (x : F.obj j) (y : c'.pt) : Option s.pt :=
    if h : ∃ z : F'.obj j, c'.ι.app j z = y ∧ α.app j z = x then some (s.ι.app j h.choose)
    else none
  have hval (s : Cocone F') (j : K) (z : F'.obj j) :
      val s j (α.app j z) (c'.ι.app j z) = some (s.ι.app j z) := by
    have h : ∃ z' : F'.obj j, c'.ι.app j z' = c'.ι.app j z ∧ α.app j z' = α.app j z :=
      ⟨z, rfl, rfl⟩
    simp only [val, dite_eq_left h]
    rw [hinj j _ _ h.choose_spec.1 h.choose_spec.2]
  let t (s : Cocone F') : Cocone F :=
    { pt := c'.pt → Option s.pt
      ι := { app := fun j => ↾fun x => val s j x
             naturality := fun i j g => by
              ext x
              funext y
              change val s j (F.map g x) y = val s i x y
              by_cases hy : f y = c.ι.app i x
              · obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback (H i) y x hy
                subst hz₁ hz₂
                have h1 : F.map g (α.app i z) = α.app j (F'.map g z) :=
                  (NatTrans.naturality_apply α g z).symm
                have h2 : c'.ι.app i z = c'.ι.app j (F'.map g z) :=
                  (ConcreteCategory.congr_hom (c'.w g) z).symm
                have h3 : s.ι.app j (F'.map g z) = s.ι.app i z :=
                  ConcreteCategory.congr_hom (s.w g) z
                rw [hval, h1, h2, hval, h3]
              · have n1 : ¬ ∃ z : F'.obj i, c'.ι.app i z = y ∧ α.app i z = x := by
                  rintro ⟨z, rfl, rfl⟩
                  exact hy (hcomm i z)
                have n2 : ¬ ∃ z : F'.obj j, c'.ι.app j z = y ∧ α.app j z = F.map g x := by
                  rintro ⟨z, rfl, hz⟩
                  refine hy ((hcomm j z).trans ?_)
                  rw [hz]
                  exact ConcreteCategory.congr_hom (c.w g) x
                simp only [val, dite_eq_right n1, dite_eq_right n2] } }
  have key (s : Cocone F') (j : K) (z : F'.obj j) :
      hc.desc (t s) (f (c'.ι.app j z)) (c'.ι.app j z) = some (s.ι.app j z) := by
    rw [hcomm, ← hval]
    exact congrFun (ConcreteCategory.congr_hom (hc.fac (t s) j) (α.app j z)) _
  have hsome (s : Cocone F') (y : c'.pt) : (hc.desc (t s) (f y) y).isSome := by
    obtain ⟨j, z, rfl⟩ := hsurj y
    rw [key]; rfl
  refine ⟨{ desc := fun s => ↾fun y => (hc.desc (t s) (f y) y).get (hsome s y)
            fac := fun s j => ?_, uniq := fun s m hm => ?_ }⟩
  · ext z
    exact Option.get_of_eq_some _ (key s j z)
  · ext y
    obtain ⟨j, z, rfl⟩ := hsurj y
    refine (ConcreteCategory.congr_hom (hm j) z).trans (Option.get_of_eq_some _ (key s j z)).symm

/-- In sets, the injections of a coproduct are injective, with disjoint images. -/
lemma types_coproduct {ι : Type*} {F : Discrete ι ⥤ Type v} {c : Cocone F} (hc : IsColimit c)
    (i j : ι) (x : F.obj ⟨i⟩) (y : F.obj ⟨j⟩) (h : c.ι.app ⟨i⟩ x = c.ι.app ⟨j⟩ y) :
    ∃ hij : j = i, F.map (eqToHom (congrArg Discrete.mk hij)) y = x := by
  classical
  let t : Cocone F :=
    { pt := Option (F.obj ⟨i⟩)
      ι := Discrete.natTrans fun k => ↾fun z =>
        if hk : k.as = i then some (F.map (eqToHom (Discrete.ext hk)) z) else none }
  have h1 : t.ι.app ⟨i⟩ x = t.ι.app ⟨j⟩ y := by
    rw [← hc.fac t ⟨i⟩, ← hc.fac t ⟨j⟩]
    exact congrArg (hc.desc t) h
  have h2 : t.ι.app ⟨i⟩ x = some x := by
    change (if hk : i = i then some (F.map (eqToHom (Discrete.ext hk)) x) else none) = _
    simp
  rw [h2] at h1
  change _ = (if hk : j = i then some (F.map (eqToHom (Discrete.ext hk)) y) else none) at h1
  split_ifs at h1 with hk
  exact ⟨hk, (Option.some.inj h1).symm⟩

/-- In sets, an equivalence relation is the kernel pair of its quotient. -/
lemma isPullback_type {R Y : Type v} {r₁ r₂ : R ⟶ Y} (h : IsEquivalenceRelation r₁ r₂)
    {c : Cofork r₁ r₂} (hc : IsColimit c) : IsPullback r₁ r₂ c.π c.π := by
  have hinj : ∀ a b : R, r₁ a = r₁ b → r₂ a = r₂ b → a = b := fun a b h₁ h₂ =>
    ConcreteCategory.congr_hom (h.hom_ext (f := ↾fun _ : PUnit.{v + 1} => a)
      (g := ↾fun _ => b) (by ext; exact h₁) (by ext; exact h₂)) PUnit.unit
  have heq : Equivalence fun x y => ∃ a, r₁ a = x ∧ r₂ a = y :=
    equivalence_of_equivalenceRelation h.nonempty_equivalenceRelation.some
  rw [Types.isPullback_iff]
  refine ⟨c.condition, fun a b h => hinj a b h.1 h.2, fun y y' h => ?_⟩
  let U : Set Y := {z | ∃ a, r₁ a = y ∧ r₂ a = z}
  have hU : r₁ ⁻¹' U = r₂ ⁻¹' U := by
    ext a
    exact ⟨fun h => heq.trans h ⟨a, rfl, rfl⟩, fun h => heq.trans h (heq.symm ⟨a, rfl, rfl⟩)⟩
  have := Types.coequalizer_preimage_image_eq_of_preimage_eq r₁ r₂ c.π c.condition
    (hc.ofIsoColimit (Cofork.isoCoforkOfπ c)) U hU
  change y' ∈ U
  rw [← this]
  exact ⟨y, heq.refl y, h⟩

/-! ## Presheaves -/

/-- Colimits are universal in a functor category if they are argument by argument. -/
theorem isUniversalColimit_of_evaluation {K : Type*} [Category* K] {C D : Type*} [Category* C]
    [Category* D] [HasPullbacks D] (F : K ⥤ C ⥤ D) (c : Cocone F)
    (hc : ∀ x : C, IsUniversalColimit (((evaluation C D).obj x).mapCocone c)) :
    IsUniversalColimit c := by
  intro F' c' α f e hα H
  exact ⟨evaluationJointlyReflectsColimits _ fun x =>
    (hc x (((evaluation C D).obj x).mapCocone c') (Functor.whiskerRight α _)
      (((evaluation C D).obj x).map f)
      (by ext y; exact congrArg (fun k : F'.obj y ⟶ _ => k.app x) (NatTrans.congr_app e y))
      (hα.whiskerRight _) fun j => (H j).map ((evaluation C D).obj x)).some⟩

variable {C : Type v} [SmallCategory C]

/-- Colimits of presheaves of sets are universal. -/
theorem isUniversalColimit_presheaf {K : Type*} [Category* K] [HasColimitsOfShape K (Type v)]
    {F : K ⥤ Cᵒᵖ ⥤ Type v}
    {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c :=
  isUniversalColimit_of_evaluation F c fun _ =>
    isUniversalColimit_type (isColimitOfPreserves ((evaluation _ _).obj _) hc)

/-- The coproducts of presheaves of sets are disjoint. -/
instance coproductDisjoint_presheaf {ι : Type v} (X : ι → Cᵒᵖ ⥤ Type v) : CoproductDisjoint X where
  nonempty_isInitial_of_ne {c} hc {i j} hij s _ := by
    refine ⟨evaluationJointlyReflectsColimits _ fun U =>
      (isColimitMapCoconeEmptyCoconeEquiv ((evaluation _ _).obj U) s.pt).symm
        ((Types.initial_iff_empty _).2 ⟨fun x => hij ?_⟩).some⟩
    exact (types_coproduct (isColimitOfPreserves ((evaluation _ _).obj U) hc) i j
      (s.fst.app U x) (s.snd.app U x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) x)).choose.symm
  mono_inj {c} hc i := by
    rw [NatTrans.mono_iff_mono_app]
    intro U
    rw [mono_iff_injective]
    intro x y h
    obtain ⟨_, h'⟩ := types_coproduct (isColimitOfPreserves ((evaluation _ _).obj U) hc) i i x y h
    simpa using h'.symm

/-- An equivalence relation of presheaves of sets is the kernel pair of its coequalizer. -/
theorem isPullback_presheaf {R Y : Cᵒᵖ ⥤ Type v} {r₁ r₂ : R ⟶ Y} (h : IsEquivalenceRelation r₁ r₂)
    {c : Cofork r₁ r₂} (hc : IsColimit c) : IsPullback r₁ r₂ c.π c.π := by
  refine ⟨⟨c.condition⟩, ⟨evaluationJointlyReflectsLimits _ fun U => ?_⟩⟩
  let ev := (evaluation Cᵒᵖ (Type v)).obj U
  have := isPullback_type (isEquivalenceRelation_map (evaluationAdjunctionRight (Type v) U) h)
    (isColimitCoforkMapOfIsColimit ev c.condition (hc.ofIsoColimit (Cofork.isoCoforkOfπ c)))
  exact (isLimitMapConePullbackConeEquiv ev _).symm this.isLimit

end LeanPool.GiraudTheorem
