/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GiraudTheorem.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open CategoryTheory Limits Opposite LeanPool.GiraudTheorem

public theorem problem_giraudAxioms_iff_exists_sheaf.{v, u} :
    ∀ {E : Type u} [Category.{v} E], GiraudAxioms E ↔
      ∃ (C : Type v) (_ : SmallCategory C) (J : GrothendieckTopology C),
        Nonempty (E ≌ Sheaf J (Type v)) :=
  giraudAxioms_iff_exists_sheaf

public theorem problem_giraudAxioms_iff_exists_presheaf.{v, u} :
    ∀ {E : Type u} [Category.{v} E], GiraudAxioms E ↔
      ∃ (C : Type v) (_ : SmallCategory C) (N : E ⥤ Cᵒᵖ ⥤ Type v) (L : (Cᵒᵖ ⥤ Type v) ⥤ E),
        N.Full ∧ N.Faithful ∧ Nonempty (L ⊣ N) ∧ PreservesFiniteLimits L :=
  giraudAxioms_iff_exists_presheaf

public theorem problem_restrictedYoneda_reflective.{v, u} :
    ∀ {E : Type u} [Category.{v} E], GiraudAxioms E → ∀ {C : Type v} [SmallCategory C]
      (i : C ⥤ E) [i.Full] [i.Faithful], (ObjectProperty.ofObj i.obj).IsSeparating →
      Nonempty (Presheaf.restrictedYoneda i).FullyFaithful ∧
        ∃ L : (Cᵒᵖ ⥤ Type v) ⥤ E, Nonempty (L ⊣ Presheaf.restrictedYoneda i) ∧
          PreservesFiniteLimits L :=
  restrictedYoneda_reflective

public theorem problem_giraudAxioms_of_reflective.{v, u} :
    ∀ {T : Type u} [Category.{v} T] {C : Type v} [SmallCategory C]
      {L : (Cᵒᵖ ⥤ Type v) ⥤ T} {N : T ⥤ Cᵒᵖ ⥤ Type v}, (L ⊣ N) →
      ∀ [N.Full] [N.Faithful] [PreservesFiniteLimits L], GiraudAxioms T :=
  giraudAxioms_of_reflective

public theorem problem_giraudAxioms_sheaf.{v} :
    ∀ {C : Type v} [SmallCategory C] (J : GrothendieckTopology C),
      GiraudAxioms (Sheaf J (Type v)) :=
  giraudAxioms_sheaf

public theorem problem_GiraudAxioms_of_equivalence.{v, u, u'} :
    ∀ {E : Type u} [Category.{v} E] {F : Type u'} [Category.{v} F],
      GiraudAxioms E → (E ≌ F) → GiraudAxioms F :=
  GiraudAxioms.of_equivalence

public theorem problem_GiraudAxioms_balanced.{v, u} :
    ∀ {E : Type u} [Category.{v} E] [HasFiniteLimits E], GiraudAxioms E →
      ∀ {A X : E} (m : A ⟶ X) [Mono m] [Epi m], IsIso m :=
  GiraudAxioms.balanced

public theorem problem_GiraudAxioms_glue.{v, u} :
    ∀ {E : Type u} [Category.{v} E] [HasFiniteLimits E], GiraudAxioms E →
      ∀ {κ : Type v} {Y : κ → E} {X : E} (g : ∀ j, Y j ⟶ X),
      (∀ {T : E} (u v : X ⟶ T), (∀ j, g j ≫ u = g j ≫ v) → u = v) →
      ∀ {T : E} (x : ∀ j, Y j ⟶ T),
      (∀ j k {P : E} (a : P ⟶ Y j) (b : P ⟶ Y k), a ≫ g j = b ≫ g k → a ≫ x j = b ≫ x k) →
      ∃ t : X ⟶ T, ∀ j, g j ≫ t = x j :=
  GiraudAxioms.glue

public theorem problem_isUniversalColimit_presheaf.{v, w, w'} :
    ∀ {C : Type v} [SmallCategory C] {K : Type w} [Category.{w'} K]
      [HasColimitsOfShape K (Type v)] {F : K ⥤ Cᵒᵖ ⥤ Type v} {c : Cocone F},
      IsColimit c → IsUniversalColimit c :=
  isUniversalColimit_presheaf

public theorem problem_isPullback_presheaf.{v} :
    ∀ {C : Type v} [SmallCategory C] {R Y : Cᵒᵖ ⥤ Type v} {r₁ r₂ : R ⟶ Y},
      IsEquivalenceRelation r₁ r₂ → ∀ {c : Cofork r₁ r₂}, IsColimit c →
      IsPullback r₁ r₂ c.π c.π :=
  isPullback_presheaf
