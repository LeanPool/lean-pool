/-
Copyright (c) 2026 Vasily Ilin, Brian Nugent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, Brian Nugent
-/
module

public import LeanPool.GrothendieckVanishing.CohomologyConnectingMaps
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Naturality and vanishing in sheaf cohomology
-/

@[expose] public section

universe w' w v u

open CategoryTheory TopologicalSpace Abelian Limits Opposite

instance {C : Type*} [Category C] {D : Type*} [Category D] [Preadditive D] :
    (Functor.const Cᵒᵖ : D ⥤ Cᵒᵖ ⥤ D).Additive where

instance {X : TopCat.{u}} :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive :=
  inferInstanceAs ((Functor.const (Opens X)ᵒᵖ ⋙
    presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive)

instance sheafPreadditive (X : TopCat.{u}) :
    Preadditive (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  inferInstanceAs (Preadditive (CategoryTheory.Sheaf _ _))

/-! ## Internal Ext helpers -/

section ExtDimShift
variable {C' : Type*} [Category C'] [Abelian C'] [HasExt C']

-- Keep the original private declaration in this module when re-exporting the connecting maps.
/-- If the middle cohomology groups in degrees `n` and `n + 1` are subsingleton, then the
    connecting morphism `Ext^n(Z, X₃) → Ext^(n+1)(Z, X₁)` is bijective. -/
private theorem extClass_postcomp_bijective_of_subsingleton_middle
    (Z : C') {S : ShortComplex C'} (hS : S.ShortExact) (n : ℕ)
    (h₂n : Subsingleton (Ext Z S.X₂ n))
    (h₂succ : Subsingleton (Ext Z S.X₂ (n + 1))) :
    Function.Bijective (hS.extClass.postcomp Z (rfl : n + 1 = n + 1)) :=
  (extClassPostcompAddEquivOfSubsingletonMiddle Z hS n h₂n h₂succ).bijective

/-- Naturality of the extension class for a morphism of short exact sequences. -/
private lemma extClass_naturality {S₁ S₂ : ShortComplex C'} (hS₁ : S₁.ShortExact)
    (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) :
    (Ext.mk₀ φ.τ₃).comp hS₂.extClass (zero_add 1) =
    hS₁.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1) :=
  (ShortComplex.ShortExact.extClass_naturality hS₁ hS₂ φ).symm

end ExtDimShift

/-! ## Connecting maps -/

/-- Naturality of the connecting map on sheaf cohomology for a morphism of short exact
    sequences, with the associativity rewrites needed for nested `comp` expressions. -/
private theorem sheafH_comp_extClass_naturality {X : TopCat.{u}}
    {S₁ S₂ : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (n : ℕ)
    (y : Sheaf.H S₁.X₃ n) :
    (y.comp hS₁.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (n + 1)) =
      (y.comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp hS₂.extClass rfl := by
  refine (Ext.comp_assoc_of_third_deg_zero y hS₁.extClass (Ext.mk₀ φ.τ₁) rfl).trans
    (Eq.trans ?_ (Ext.comp_assoc_of_second_deg_zero y (Ext.mk₀ φ.τ₃) hS₂.extClass rfl).symm)
  exact congrArg (fun t ↦ y.comp t rfl) (extClass_naturality hS₁ hS₂ φ).symm

/-- Internal helper for `H^1` vanishing via degree-zero surjectivity. -/
private theorem subsingleton_H1_via_surj {C' : Type*} [Category C'] [Abelian C'] [HasExt C']
    (Z : C') {S : ShortComplex C'} (hSE : S.ShortExact)
    (hJ : Subsingleton (Ext Z S.X₂ 1))
    (h_surj : ∀ y : Ext Z S.X₃ 0,
      ∃ z : Ext Z S.X₂ 0, z.comp (Ext.mk₀ S.g) (add_zero 0) = y) :
    Subsingleton (Ext Z S.X₁ 1) := by
  refine subsingleton_of_forall_eq 0 (fun a ↦ ?_)
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ Z hSE a (@Subsingleton.elim _ hJ _ _) rfl
  obtain ⟨c, hc⟩ := h_surj b
  rw [← hb, ← hc, Ext.comp_assoc_of_second_deg_zero c (Ext.mk₀ S.g) hSE.extClass rfl,
    hSE.comp_extClass, Ext.comp_zero]

/-- `H¹` vanishing via degree-zero surjectivity. -/
theorem sheafH_subsingleton_H1_via_surj {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS : S.ShortExact)
    (h₂H : Subsingleton (Sheaf.H S.X₂ 1))
    (h_surj : ∀ y : Sheaf.H S.X₃ 0,
      ∃ z : Sheaf.H S.X₂ 0, z.comp (Ext.mk₀ S.g) (add_zero 0) = y) :
    Subsingleton (Sheaf.H S.X₁ 1) :=
  subsingleton_H1_via_surj _ hS h₂H h_surj

/-- `H¹` vanishing criterion from surjective top sections. -/
theorem sheafH_subsingleton_H1_via_epi_app_top {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS : S.ShortExact)
    (h₂H : Subsingleton (Sheaf.H S.X₂ 1))
    (hg : Epi (S.g.hom.app (op ⊤))) :
    Subsingleton (Sheaf.H S.X₁ 1) :=
  sheafH_subsingleton_H1_via_surj hS h₂H (sheafH0_surj_of_epi_app_top S.g hg)

/-- Positive-degree cohomology of an injective sheaf is subsingleton. -/
theorem sheafH_subsingleton_of_injective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    (I : Sheaf J AddCommGrpCat.{w}) [Injective I] (n : ℕ) :
    Subsingleton (Sheaf.H I (n + 1)) := by
  simpa [Sheaf.H] using
    (Ext.subsingleton_of_injective
      ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))) I n)

/-- `H¹` vanishing criterion with injective middle term. -/
theorem sheafH_subsingleton_H1_of_injective_of_epi_app_top {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS : S.ShortExact)
    [hI : Injective S.X₂]
    (hg : Epi (S.g.hom.app (op ⊤))) :
    Subsingleton (Sheaf.H S.X₁ 1) :=
  sheafH_subsingleton_H1_via_epi_app_top hS
    (@sheafH_subsingleton_of_injective (Opens X) _ (Opens.grothendieckTopology X)
      _ _ S.X₂ hI 0) hg

/-- Naturality of `sheafH1CokernelIsoOfSubsingletonMiddle` for a morphism between
    two short exact sequences of sheaves. -/
theorem sheafH1_cokernel_iso_of_subsingleton_middle_natural {X : TopCat.{u}}
    {S₁ S₂ : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)
    (h₁₂H : Subsingleton (Sheaf.H S₁.X₂ 1))
    (h₂₂H : Subsingleton (Sheaf.H S₂.X₂ 1)) :
    cokernel.map (S₁.g.hom.app (op ⊤)) (S₂.g.hom.app (op ⊤))
        (φ.τ₂.hom.app (op ⊤)) (φ.τ₃.hom.app (op ⊤))
        (by
          change (S₁.g ≫ φ.τ₃).hom.app (op ⊤) =
            (φ.τ₂ ≫ S₂.g).hom.app (op ⊤)
          exact congrArg (fun α : S₁.X₂ ⟶ S₂.X₃ ↦ α.hom.app (op ⊤)) φ.comm₂₃.symm) ≫
      (sheafH1CokernelIsoOfSubsingletonMiddle hS₂ h₂₂H).hom =
    (sheafH1CokernelIsoOfSubsingletonMiddle hS₁ h₁₂H).hom ≫
      (sheafCohomologyFunctor X 1).map φ.τ₁ := by
  apply (cancel_epi (cokernel.π (S₁.g.hom.app (op ⊤)))).mp
  rw [cokernel.π_desc_assoc, Category.assoc]
  apply AddCommGrpCat.ext
  intro s
  have hs :
      (((sheafH0EquivSections S₁.X₃).symm s).comp
          (Ext.mk₀ φ.τ₃) (add_zero 0)) =
        (sheafH0EquivSections S₂.X₃).symm
          (ConcreteCategory.hom (φ.τ₃.hom.app (op ⊤)) s) := by
    exact Sheaf.H.equiv₀_symm_naturality Limits.isTerminalTop φ.τ₃ s
  change ConcreteCategory.hom (sheafH1CokernelIsoOfSubsingletonMiddle hS₂ h₂₂H).hom
      (ConcreteCategory.hom (cokernel.π (S₂.g.hom.app (op ⊤)))
        (ConcreteCategory.hom (φ.τ₃.hom.app (op ⊤)) s)) =
    ConcreteCategory.hom ((sheafCohomologyFunctor X 1).map φ.τ₁)
      (ConcreteCategory.hom (sheafH1CokernelIsoOfSubsingletonMiddle hS₁ h₁₂H).hom
        (ConcreteCategory.hom (cokernel.π (S₁.g.hom.app (op ⊤))) s))
  rw [sheafH1_cokernel_iso_of_subsingleton_middle_hom_π,
    sheafH1_cokernel_iso_of_subsingleton_middle_hom_π]
  change (((sheafH0EquivSections S₂.X₃).symm
        (ConcreteCategory.hom (φ.τ₃.hom.app (op ⊤)) s)).comp hS₂.extClass rfl) =
      ((((sheafH0EquivSections S₁.X₃).symm s).comp hS₁.extClass rfl).comp
        (Ext.mk₀ φ.τ₁) (add_zero 1))
  rw [← hs]
  exact (sheafH_comp_extClass_naturality hS₁ hS₂ φ 0
    ((sheafH0EquivSections S₁.X₃).symm s)).symm

/-- The degree-`0` sheaf cohomology functor is naturally isomorphic to taking sections on `⊤`. -/
noncomputable def sheafH0NatIsoSections {X : TopCat.{u}} :
    sheafCohomologyFunctor X 0 ≅
      sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤) :=
  NatIso.ofComponents (fun F ↦ (sheafH0EquivSections F).toAddCommGrpIso)
    fun {F G} f ↦ by
      apply AddCommGrpCat.ext
      intro x
      exact sheafH0EquivSections_natural f x

@[simp] private theorem sheafH_extClassAddEquiv_of_subsingleton_middle_apply
    {X : TopCat.{u}} {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS : S.ShortExact) (n : ℕ)
    (h₂n : Subsingleton (Sheaf.H S.X₂ n))
    (h₂succ : Subsingleton (Sheaf.H S.X₂ (n + 1)))
    (y : Sheaf.H S.X₃ n) :
    sheafHExtClassAddEquivOfSubsingletonMiddle hS n h₂n h₂succ y =
      y.comp hS.extClass rfl := rfl

private theorem sheafH_succ_iso_of_subsingleton_middle_hom_apply {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS : S.ShortExact) (n : ℕ)
    (h₂n : Subsingleton (Sheaf.H S.X₂ n))
    (h₂succ : Subsingleton (Sheaf.H S.X₂ (n + 1)))
    (y : Sheaf.H S.X₃ n) :
    ConcreteCategory.hom
        ((sheafHSuccIsoOfSubsingletonMiddle hS n h₂n h₂succ).hom) y =
      y.comp hS.extClass rfl :=
  sheafH_extClassAddEquiv_of_subsingleton_middle_apply hS n h₂n h₂succ y

/-- Naturality of `sheafHSuccIsoOfSubsingletonMiddle` for a morphism between two
short exact sequences of sheaves. -/
theorem sheafH_succ_iso_of_subsingleton_middle_natural {X : TopCat.{u}}
    {S₁ S₂ : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (n : ℕ)
    (h₁₂n : Subsingleton (Sheaf.H S₁.X₂ n))
    (h₁₂succ : Subsingleton (Sheaf.H S₁.X₂ (n + 1)))
    (h₂₂n : Subsingleton (Sheaf.H S₂.X₂ n))
    (h₂₂succ : Subsingleton (Sheaf.H S₂.X₂ (n + 1))) :
    (sheafHSuccIsoOfSubsingletonMiddle hS₁ n h₁₂n h₁₂succ).hom ≫
        (sheafCohomologyFunctor X (n + 1)).map φ.τ₁ =
      (sheafCohomologyFunctor X n).map φ.τ₃ ≫
        (sheafHSuccIsoOfSubsingletonMiddle hS₂ n h₂₂n h₂₂succ).hom := by
  apply AddCommGrpCat.ext
  intro y
  change
      (ConcreteCategory.hom ((sheafCohomologyFunctor X (n + 1)).map φ.τ₁)
        (ConcreteCategory.hom ((sheafHSuccIsoOfSubsingletonMiddle
          hS₁ n h₁₂n h₁₂succ).hom) y)) =
      (ConcreteCategory.hom ((sheafHSuccIsoOfSubsingletonMiddle
        hS₂ n h₂₂n h₂₂succ).hom)
        (ConcreteCategory.hom ((sheafCohomologyFunctor X n).map φ.τ₃) y))
  rw [sheafH_succ_iso_of_subsingleton_middle_hom_apply,
    sheafCohomologyFunctor_map_apply, sheafCohomologyFunctor_map_apply,
    sheafH_succ_iso_of_subsingleton_middle_hom_apply]
  exact sheafH_comp_extClass_naturality hS₁ hS₂ φ n y
