/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GiraudTheorem.Reflective
public import LeanPool.GiraudTheorem.Site
public import Mathlib.CategoryTheory.RestrictedYoneda
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Giraud's theorem

## Main results

* `giraudAxioms_iff_exists_sheaf`: a category satisfies Giraud's axioms if and only if it is
  equivalent to the category of sheaves of sets on a small site.
* `giraudAxioms_iff_exists_presheaf`: it satisfies them if and only if it is a reflective full
  subcategory, with left exact reflection, of the category of presheaves of sets on a small
  category.
* `restrictedYoneda_reflective`: for every small separating full subcategory `C` of a category
  satisfying Giraud's axioms, the functor to the presheaves on `C` is fully faithful and has a left
  exact left adjoint.
* `giraudAxioms_sheaf`, `GiraudAxioms.of_equivalence`: sheaves of sets on a small site satisfy
  Giraud's axioms, and the axioms pass through an equivalence of categories.
-/

@[expose] public section

universe v u u'

open CategoryTheory Limits Opposite

namespace LeanPool.GiraudTheorem

variable {E : Type u} [Category.{v} E]

/-- For every small separating full subcategory `C` of a category `E` which satisfies Giraud's
axioms, the functor `X ↦ Hom(-, X)` from `E` to the presheaves on `C` is fully faithful and has a
left exact left adjoint. -/
theorem restrictedYoneda_reflective (hE : GiraudAxioms E) {C : Type v} [SmallCategory C]
    (i : C ⥤ E) [i.Full] [i.Faithful] (hi : (ObjectProperty.ofObj i.obj).IsSeparating) :
    Nonempty (Presheaf.restrictedYoneda i).FullyFaithful ∧
      ∃ L : (Cᵒᵖ ⥤ Type v) ⥤ E, Nonempty (L ⊣ Presheaf.restrictedYoneda i) ∧
        PreservesFiniteLimits L := by
  have := hE.hasFiniteLimits
  let e := giraudEquivalence hE hi
  have hff : (e.functor ⋙ sheafToPresheaf (giraudTopology hE hi) (Type v)).FullyFaithful :=
    e.fullyFaithfulFunctor.comp (fullyFaithfulSheafToPresheaf _ _)
  have hadj := (sheafificationAdjunction (giraudTopology hE hi) (Type v)).comp e.symm.toAdjunction
  exact ⟨⟨hff⟩, _, ⟨hadj⟩, comp_preservesFiniteLimits _ _⟩

/-- A category equivalent to the category of sheaves of sets on a small site satisfies Giraud's
axioms. -/
theorem giraudAxioms_of_equivalence_sheaf {C : Type v} [SmallCategory C]
    (J : GrothendieckTopology C) (e : E ≌ Sheaf J (Type v)) : GiraudAxioms E :=
  have : PreservesFiniteLimits (presheafToSheaf J (Type v) ⋙ e.inverse) :=
    comp_preservesFiniteLimits _ _
  giraudAxioms_of_reflective ((sheafificationAdjunction J (Type v)).comp e.symm.toAdjunction)

/-- The category of sheaves of sets on a small site satisfies Giraud's axioms. -/
theorem giraudAxioms_sheaf {C : Type v} [SmallCategory C] (J : GrothendieckTopology C) :
    GiraudAxioms (Sheaf J (Type v)) :=
  giraudAxioms_of_equivalence_sheaf J .refl

/-- In a category which satisfies Giraud's axioms there is a small separating full subcategory. -/
lemma GiraudAxioms.exists_fullyFaithful (hE : GiraudAxioms E) :
    ∃ (C : Type v) (_ : SmallCategory C) (i : C ⥤ E), i.Full ∧ i.Faithful ∧
      (ObjectProperty.ofObj i.obj).IsSeparating := by
  obtain ⟨ι, G, hG⟩ := hE.exists_isSeparating
  exact ⟨InducedCategory E G, inferInstance, inducedFunctor G, inferInstance, inferInstance, hG⟩

/-- **Giraud's theorem.** A category satisfies Giraud's axioms if and only if it is equivalent to
the category of sheaves of sets on a small site. -/
theorem giraudAxioms_iff_exists_sheaf : GiraudAxioms E ↔
    ∃ (C : Type v) (_ : SmallCategory C) (J : GrothendieckTopology C),
      Nonempty (E ≌ Sheaf J (Type v)) := by
  refine ⟨fun hE => ?_, fun ⟨C, _, J, ⟨e⟩⟩ => giraudAxioms_of_equivalence_sheaf J e⟩
  have := hE.hasFiniteLimits
  obtain ⟨C, _, i, _, _, hi⟩ := hE.exists_fullyFaithful
  exact ⟨C, inferInstance, _, ⟨giraudEquivalence hE hi⟩⟩

/-- **Giraud's theorem**, second form. A category satisfies Giraud's axioms if and only if it is a
reflective full subcategory, with left exact reflection, of the category of presheaves of sets on a
small category. -/
theorem giraudAxioms_iff_exists_presheaf : GiraudAxioms E ↔
    ∃ (C : Type v) (_ : SmallCategory C) (N : E ⥤ Cᵒᵖ ⥤ Type v) (L : (Cᵒᵖ ⥤ Type v) ⥤ E),
      N.Full ∧ N.Faithful ∧ Nonempty (L ⊣ N) ∧ PreservesFiniteLimits L := by
  refine ⟨fun hE => ?_, fun ⟨C, _, N, L, _, _, ⟨adj⟩, _⟩ => giraudAxioms_of_reflective adj⟩
  obtain ⟨C, _, i, _, _, hi⟩ := hE.exists_fullyFaithful
  obtain ⟨⟨h⟩, L, hL, hL'⟩ := restrictedYoneda_reflective hE i hi
  exact ⟨C, inferInstance, _, L, h.full, h.faithful, hL, hL'⟩

/-- Giraud's axioms pass through an equivalence of categories. -/
theorem GiraudAxioms.of_equivalence {F : Type u'} [Category.{v} F] (hE : GiraudAxioms E)
    (e : E ≌ F) : GiraudAxioms F := by
  obtain ⟨C, _, J, ⟨e'⟩⟩ := giraudAxioms_iff_exists_sheaf.1 hE
  exact giraudAxioms_of_equivalence_sheaf J (e.symm.trans e')

end LeanPool.GiraudTheorem
