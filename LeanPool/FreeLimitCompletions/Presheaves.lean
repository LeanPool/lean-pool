/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Types.PreservesLimit
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type

/-!
# The presheaves which are continuous for given shapes

Let `C` be a small category and let `K a` be a small family of small shapes. The presheaves on `C`
which send the colimits of the shapes `K a` which exist in `C` to limits are the objects orthogonal
to a small set of arrows. Hence they form a reflective subcategory of the category of presheaves;
in particular they have all small limits and colimits. The Yoneda embedding takes its values in this
subcategory, and it preserves the limits and the colimits of the shapes `K a` as a functor with
values in it.

## Main results

* `isRightAdjoint_ι_isLocal_of_isSmall`: in a locally presentable category, the objects orthogonal
  to a small set of arrows form a reflective subcategory. This argument and its presentability lemma
  adapt Michel Hua's `Buffalo/CategoryTheory/ContinuousModels.lean` in GrothendieckArchivesProofs.
  The project `LeanPool.LocallyPresentableCategories` applies the same Mathlib reflection API
  to a specialized family of comparison maps;
* `toModels`: the Yoneda embedding in the category of the continuous presheaves;
* `preservesColimitsOfShape_iff_restrictedYoneda`: a functor `F` preserves the colimits of a shape
  if and only if all the presheaves `Hom(F -, X)` send them to limits.

## References

* P. Gabriel, F. Ulmer, *Lokal präsentierbare Kategorien*, Lecture Notes in Mathematics 221,
  Springer (1971)
* J. Adámek, J. Rosický, *Locally presentable and accessible categories*, London Math. Soc. Lecture
  Note Series 189, Cambridge University Press (1994), Section 1.C
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

/-! ## Objects orthogonal to a small set of arrows -/

section Orthogonal

variable {E : Type u₁} [Category.{v₁} E] [IsLocallyPresentable.{u} E] (W : MorphismProperty E)
  [MorphismProperty.IsSmall.{u} W]

/-- The sources and the targets of a small set of arrows of a locally presentable category are all
`κ`-presentable, for a `κ` such that the category is locally `κ`-presentable. -/
theorem exists_isCardinalPresentable_of_isSmall : ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
    IsCardinalLocallyPresentable E κ ∧ ∀ ⦃X Y : E⦄ (f : X ⟶ Y), W f →
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ := by
  let g : W.toSet ⊕ W.toSet → E := Sum.elim (fun f => f.val.left) (fun f => f.val.right)
  let P : ObjectProperty E := ObjectProperty.ofObj g
  obtain ⟨κ₁, _, h₁⟩ := IsLocallyPresentable.exists_cardinal.{u} E
  obtain ⟨κ₂, _, h₂⟩ := P.le_isCardinalPresentable.{u}
  have key (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : κ₂ ≤ κ) ⦃X Y : E⦄ (f : X ⟶ Y) (hf : W f) :
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ :=
    ⟨isCardinalPresentable_monotone E hκ _ (h₂ _ (ObjectProperty.ofObj_apply g
      (Sum.inl ⟨Arrow.mk f, hf⟩))), isCardinalPresentable_monotone E hκ _ (h₂ _
      (ObjectProperty.ofObj_apply g (Sum.inr ⟨Arrow.mk f, hf⟩)))⟩
  rcases le_total κ₁ κ₂ with h | h
  · exact ⟨κ₂, inferInstance, .of_le E h, key κ₂ le_rfl⟩
  · exact ⟨κ₁, inferInstance, h₁, key κ₁ h⟩

/-- In a locally presentable category, the objects orthogonal to a small set of arrows form a
reflective subcategory. -/
theorem isRightAdjoint_ι_isLocal_of_isSmall : W.isLocal.ι.IsRightAdjoint := by
  obtain ⟨κ, _, _, h⟩ := exists_isCardinalPresentable_of_isSmall W
  exact MorphismProperty.isRightAdjoint_ι_isLocal W κ h

end Orthogonal

/-! ## Models -/

section Models

variable {C : Type u} [SmallCategory C] {α : Type u} (K : α → Type u) [∀ a, SmallCategory (K a)]

/-- The presheaves on `C` which transform the colimits of the shapes `K a` which exist in `C` into
limits. -/
def modelProperty : ObjectProperty (Cᵒᵖ ⥤ Type u) :=
  fun P => ∀ a, PreservesLimitsOfShape (K a)ᵒᵖ P

/-- The arrows `colim Hom(-, F(k)) ⟶ Hom(-, colim F(k))`. -/
def modelArrows : MorphismProperty (Cᵒᵖ ⥤ Type u) :=
  ⨆ (x : Σ a, (K a)ᵒᵖ ⥤ Cᵒᵖ), MorphismProperty.ofHoms (Presheaf.preservesLimitHomFamily.{u} x.snd)

theorem modelProperty_eq_isLocal :
    modelProperty (C := C) K = (modelArrows (C := C) K).isLocal := by
  ext P
  have h (a : α) : PreservesLimitsOfShape (K a)ᵒᵖ P ↔ (⨆ (F : (K a)ᵒᵖ ⥤ Cᵒᵖ),
      MorphismProperty.ofHoms (Presheaf.preservesLimitHomFamily.{u} F)).isLocal P := by
    rw [← Presheaf.preservesLimitsOfShape_eq_isLocal]
  change (∀ a, _) ↔ _
  simp only [h, modelArrows, MorphismProperty.isLocal_iSup, iInf_apply, iInf_Prop_eq,
    Sigma.forall]

instance : MorphismProperty.IsSmall.{u} (modelArrows (C := C) K) := by
  dsimp only [modelArrows]
  infer_instance

variable (C) in
/-- The category `S` of the realizations in sets of the theory of the functors `Cᵒᵖ ⥤ ·` commuting
with limits of the shapes `(K a)ᵒᵖ`. -/
abbrev ContinuousPresheavesOn := (modelProperty (C := C) K).FullSubcategory

instance : (modelProperty (C := C) K).ι.IsRightAdjoint := by
  have := isRightAdjoint_ι_isLocal_of_isSmall (modelArrows (C := C) K)
  rwa [← modelProperty_eq_isLocal] at this

theorem modelProperty_yoneda (X : C) : modelProperty K (yoneda.obj X) :=
  fun _ => inferInstance

instance : (modelProperty (C := C) K).IsClosedUnderIsomorphisms where
  of_iso e h a := by
    have := h a
    exact preservesLimitsOfShape_of_natIso e

/-- The functor `Σ₀ ⥤ S`, `X ↦ Hom(-, X)`. -/
abbrev toModels : C ⥤ ContinuousPresheavesOn C K :=
  (modelProperty K).lift yoneda (modelProperty_yoneda K)

end Models

section Yoneda

variable {C : Type u} [SmallCategory C] (P : ObjectProperty (Cᵒᵖ ⥤ Type u))
  (hP : ∀ X, P (yoneda.obj X)) {F : Type u₃} [Category.{u} F]

/-- `Hom(Hom(-, X), M) = M(X)`, in a full subcategory of presheaves containing the representable
ones. -/
def restrictedLiftIso : Presheaf.restrictedYoneda (P.lift yoneda hP) ≅ P.ι :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun X => Equiv.toIso
    { toFun := fun g => yonedaEquiv g.hom
      invFun := fun x => ObjectProperty.homMk (yonedaEquiv.symm x)
      left_inv := fun g => ObjectProperty.hom_ext _ (yonedaEquiv.symm_apply_apply g.hom)
      right_inv := fun x => yonedaEquiv.apply_symm_apply x })
    (fun f => by ext g; exact (yonedaEquiv_naturality g.hom f.unop).symm))
    (fun f => by ext X g; exact yonedaEquiv_comp g.hom f.hom)

/-- `A` commutes with the colimits of shape `K` if and only if the presheaves `Hom(A(-), Y)`
transform them into limits. -/
theorem preservesColimitsOfShape_iff_restrictedYoneda (K : Type w) [Category.{v} K] (A : C ⥤ F) :
    PreservesColimitsOfShape K A ↔
      ∀ Y, PreservesLimitsOfShape Kᵒᵖ ((Presheaf.restrictedYoneda A).obj Y) := by
  constructor
  · intro _ Y
    have := preservesColimitsOfShape_of_equiv (opOpEquivalence K).symm A
    have : PreservesLimitsOfShape Kᵒᵖ A.op := preservesLimitsOfShape_op Kᵒᵖ A
    exact inferInstanceAs (PreservesLimitsOfShape Kᵒᵖ (A.op ⋙ yoneda.obj Y))
  · intro h
    have : PreservesLimitsOfShape Kᵒᵖ A.op := ⟨⟨fun hc => ⟨yonedaJointlyReflectsLimits _ _
      (fun Y => by
        have := h Y
        exact isLimitOfPreserves ((Presheaf.restrictedYoneda A).obj Y) hc)⟩⟩⟩
    exact preservesColimitsOfShape_of_op K A

instance {α : Type u} (K : α → Type u) [∀ a, SmallCategory (K a)] (a : α) :
    PreservesColimitsOfShape (K a) (toModels (C := C) K) := by
  rw [preservesColimitsOfShape_iff_restrictedYoneda]
  intro M
  have : PreservesLimitsOfShape (K a)ᵒᵖ ((modelProperty (C := C) K).ι.obj M) := M.property a
  exact preservesLimitsOfShape_of_natIso ((restrictedLiftIso _ _).app M).symm

end Yoneda

end

end LeanPool.FreeLimitCompletions
