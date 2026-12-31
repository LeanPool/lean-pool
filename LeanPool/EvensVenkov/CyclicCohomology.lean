/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.Algebra.FiveLemma
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.FiniteCyclic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Data.Fintype.Sort
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.Ring.Centralizer

/-! # Finite generation for invertible orders and cyclic groups -/

@[expose] public section

/- Invertible group order -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped ModuleCat.Algebra DirectSum

universe u

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Bialgebra k A]

/-- Every endomorphism of the trivial module is scalar multiplication by its value at one. -/
theorem trivialModule_end_eq_smul (f : trivialModuleCat k A ⟶ trivialModuleCat k A) :
    f = ((trivialModuleCatLinearEquiv k A) (f.hom (1 : k))) • 𝟙 (trivialModuleCat k A) := by
  ext x
  change f.hom x = ((trivialModuleCatLinearEquiv k A) (f.hom (1 : k))) • (x : trivialModuleCat k A)
  let e := trivialModuleCatLinearEquiv k A
  let one : trivialModuleCat k A := (1 : k)
  have h₁ : e x • one = x := by
    rw [trivialModuleCat_smul_base]
    exact mul_one (e x)
  have h₂ := (f.hom.restrictScalars k).map_smul (e x) one
  change f.hom (e x • one) = e x • f.hom one at h₂
  rw [h₁] at h₂
  rw [h₂, trivialModuleCat_smul_base, trivialModuleCat_smul_base]
  exact mul_comm (e x) (e (f.hom one))


/-- Scalars fill degree zero of the Yoneda algebra. -/
theorem scalar_extZero_surjective :
    Function.Surjective (fun c : k => Ext.mk₀ (c • 𝟙 (trivialModuleCat k A))) := by
  intro x
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  exact ⟨f.hom (1 : k), congrArg Ext.mk₀ (trivialModule_end_eq_smul k A f).symm⟩

/-- With projective trivial coefficients in the first slot, the scalar map fills every degree. -/
theorem cohomologyRing_scalar_surjective_of_projective [Projective (trivialModuleCat k A)] :
    Function.Surjective (algebraMap k (cohomologyRing k A)) := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n x =>
    cases n with
    | zero =>
      obtain ⟨c, rfl⟩ := scalar_extZero_surjective k A x
      exact ⟨c, cohomologyRing_algebraMap_apply k A c⟩
    | succ n =>
      exact ⟨0, by rw [Ext.eq_zero_of_projective x, map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- Maschke's theorem supplies projectivity for the trivial group-algebra module. -/
theorem projective_trivialModule_of_card_ne_zero (G : Type u) [Group G]
    (hcard : (Nat.card G : k) ≠ 0) : Projective (trivialModuleCat k (MonoidAlgebra k G)) := by
  let : NeZero (Nat.card G : k) := ⟨hcard⟩
  let := Module.projective_of_isSemisimpleRing (MonoidAlgebra k G)
    (trivialModuleCat k (MonoidAlgebra k G))
  infer_instance

/-- The Evens–Venkov conclusion when the group order is nonzero in the coefficient field. -/
theorem finiteType_of_card_ne_zero (G : Type u) [Group G]
    (hcard : (Nat.card G : k) ≠ 0) :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k G)) := by
  let := projective_trivialModule_of_card_ne_zero k G hcard
  exact Algebra.FiniteType.of_surjective (Algebra.ofId k _)
    (cohomologyRing_scalar_surjective_of_projective k _)

end OMA.EV

/- Representations, bar cohomology, and Yoneda extensions -/

namespace OMA.EV

open CategoryTheory
open scoped MonoidAlgebra ModuleCat.Algebra DirectSum

universe u

noncomputable section

variable (k G : Type u) [Field k] [Group G]

/-- The counit action sends every group element to the identity. -/
def trivialRepIso :
    Rep.ofModuleMonoidAlgebra.obj (Bialgebra.trivialModuleCat k k[G]) ≅ Rep.trivial k G k where
  hom := ConcreteCategory.ofHom (C := Rep k G) {
    toFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun c x => Bialgebra.trivialModuleCat_smul_base c x
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro x
      change @HMul.hMul k k k _ (Coalgebra.counit (R := k) (MonoidAlgebra.single g (1 : k))) x = x
      simp only [MonoidAlgebra.counit_single, Bialgebra.counit_one]
      exact @one_mul k _ x }
  inv := ConcreteCategory.ofHom (C := Rep k G) {
    toFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun c x => (Bialgebra.trivialModuleCat_smul_base c
      (show Bialgebra.trivialModuleCat k k[G] from x)).symm
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro x
      change (x : k) = Coalgebra.counit (R := k) (MonoidAlgebra.single g (1 : k)) * (x : k)
      simp }

local instance repHasExt : HasExt.{u} (Rep.{u} k G) :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k G)

local instance moduleRepAdditive : (Rep.ofModuleMonoidAlgebra.{u} (k := k) (G := G)).Additive where
  map_add := by intros; ext; rfl

local instance moduleRepLinear : (Rep.ofModuleMonoidAlgebra.{u} (k := k) (G := G)).Linear k where
  map_smul := by intros; ext; rfl

/-- Transport of extensions by the equivalence with the representation category. -/
def moduleRepExtEquiv (X Y : ModuleCat.{u} k[G]) (n : ℕ) :
    Abelian.Ext X Y n ≃ₗ[k]
      Abelian.Ext (Rep.ofModuleMonoidAlgebra.obj X) (Rep.ofModuleMonoidAlgebra.obj Y) n :=
  LinearEquiv.ofBijective (Rep.ofModuleMonoidAlgebra.mapExtLinearMap k X Y n)
    (Rep.ofModuleMonoidAlgebra.mapExt_bijective_of_preservesProjectiveObjects X Y n)

section
variable {C : Type*} [Category.{u} C] [Abelian C] [Linear k C] [HasExt.{u} C]
variable {X X' Y Y' Z Z' : C}

/-- Change both endpoints of an extension by isomorphisms. -/
def extCongr (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) :
    Abelian.Ext X Y n ≃ₗ[k] Abelian.Ext X' Y' n where
  toFun x := (Abelian.Ext.mk₀ e.inv).comp (x.comp (Abelian.Ext.mk₀ f.hom) (add_zero _)) (zero_add _)
  invFun x := (Abelian.Ext.mk₀ e.hom).comp (x.comp (Abelian.Ext.mk₀ f.inv) (add_zero _))
    (zero_add _)
  left_inv x := by
    simp only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc,
      Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp]
  right_inv x := by
    simp only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc,
      Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp]
  map_add' := by simp
  map_smul' := by simp

theorem extCongr_comp (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z')
    {a b : ℕ} (x : Abelian.Ext X Y a) (y : Abelian.Ext Y Z b) :
    extCongr k e g (a + b) (x.comp y rfl) =
      (extCongr k e f a x).comp (extCongr k f g b y) rfl := by
  change (Abelian.Ext.mk₀ e.inv).comp ((x.comp y rfl).comp _ (add_zero _)) (zero_add _) =
    ((Abelian.Ext.mk₀ e.inv).comp (x.comp _ (add_zero _)) (zero_add _)).comp
      ((Abelian.Ext.mk₀ f.inv).comp (y.comp _ (add_zero _)) (zero_add _)) rfl
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ e.inv) _ _ (zero_add a) rfl (by simp),
    Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc]
  simp

theorem extCongr_id (e : X ≅ X') :
    extCongr k e e 0 (Abelian.Ext.mk₀ (𝟙 X)) = Abelian.Ext.mk₀ (𝟙 X') := by
  change (Abelian.Ext.mk₀ e.inv).comp ((Abelian.Ext.mk₀ (𝟙 X)).comp
    (Abelian.Ext.mk₀ e.hom) rfl) rfl = _
  simp

end

/-- The degreewise identification between the two Yoneda constructions. -/
def groupAlgebraExtEquivRepExt (n : ℕ) :
    Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) (Bialgebra.trivialModuleCat k k[G]) n ≃ₗ[k]
      Abelian.Ext (Rep.trivial k G k) (Rep.trivial k G k) n :=
  (moduleRepExtEquiv k G _ _ n).trans (extCongr k (trivialRepIso k G) (trivialRepIso k G) n)

theorem groupAlgebraExtEquivRepExt_comp {a b : ℕ}
    (x : Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) (Bialgebra.trivialModuleCat k k[G]) a)
    (y : Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) (Bialgebra.trivialModuleCat k k[G]) b) :
    groupAlgebraExtEquivRepExt k G (a + b) (x.comp y rfl) =
      (groupAlgebraExtEquivRepExt k G a x).comp (groupAlgebraExtEquivRepExt k G b y) rfl := by
  change extCongr k _ _ _ ((x.comp y rfl).mapExactFunctor _) = _
  rw [Abelian.Ext.mapExactFunctor_comp, extCongr_comp]
  rfl

theorem groupAlgebraExtEquivRepExt_id :
    groupAlgebraExtEquivRepExt k G 0 (Abelian.Ext.mk₀ (𝟙 _)) = Abelian.Ext.mk₀ (𝟙 _) := by
  change extCongr k _ _ 0 ((Abelian.Ext.mk₀ (𝟙 (Bialgebra.trivialModuleCat k k[G]))).mapExactFunctor
    Rep.ofModuleMonoidAlgebra) = _
  rw [Abelian.Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id, extCongr_id]

/-- The direct-sum comparison preserves addition, scalars and the Yoneda multiplication. -/
def groupAlgebraCohomologyEquivRep :
    Bialgebra.cohomologyRing k k[G] ≃ₐ[k]
      ⨁ n, Abelian.Ext (Rep.trivial k G k) (Rep.trivial k G k) n := by
  let e := DirectSum.congrLinearEquiv (groupAlgebraExtEquivRepExt k G)
  let F := DirectSum.toAlgebra k _
    (fun n => (DirectSum.lof k ℕ _ n).comp (groupAlgebraExtEquivRepExt k G n).toLinearMap)
    (by
      change DirectSum.of _ 0 (groupAlgebraExtEquivRepExt k G 0 (Abelian.Ext.mk₀ (𝟙 _))) = _
      rw [groupAlgebraExtEquivRepExt_id]
      rfl)
    (fun {a b} x y => by
      change DirectSum.of _ (a + b) (groupAlgebraExtEquivRepExt k G (a + b) (x.comp y rfl)) =
        DirectSum.of _ a _ * DirectSum.of _ b _
      rw [DirectSum.of_mul_of, groupAlgebraExtEquivRepExt_comp]
      rfl)
  have h : F.toLinearMap = e.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    simp only [F, e, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
      DirectSum.congrLinearEquiv_toLinearMap,
      DirectSum.toAlgebra_apply, DirectSum.lof_eq_of]
    exact (DirectSum.toSemiring_of _ _ _ n x).trans (DirectSum.lmap_of
      (fun j => (groupAlgebraExtEquivRepExt k G j).toLinearMap) n x).symm
  exact AlgEquiv.ofBijective F (show Function.Bijective F.toLinearMap from h ▸ e.bijective)

section
variable {C : Type*} [Category.{u} C] [Abelian C] [Linear k C] [HasExt.{u} C]
variable {X : C} (P : ProjectiveResolution X) (Y : C)

/-- A positive-degree class of the Hom complex determines a Yoneda extension.
Boundaries are exactly the kernel of the cocycle constructor. -/
def resolutionHomologyEquivExtSucc (n : ℕ) :
    ((P.complex.linearYonedaObj k Y).homology (n + 1)) ≃ₗ[k] Abelian.Ext X Y (n + 1) := by
  let K := P.complex.linearYonedaObj k Y
  let S := K.sc' n (n + 1) (n + 2)
  let L : LinearMap.ker S.g.hom →ₗ[k] Abelian.Ext X Y (n + 1) :=
    { toFun := fun f => P.extMk f.val (n + 2) rfl f.property
      map_add' := fun f g => (P.add_extMk f.val g.val _ rfl f.property g.property).symm
      map_smul' := fun c f => by
        symm
        refine (Abelian.Ext.smul_eq_comp_mk₀ _ c).trans ?_
        refine (P.extMk_comp_mk₀ (f.val : P.complex.X (n + 1) ⟶ Y) _ rfl f.property
            (c • 𝟙 Y)).trans ?_
        let f' : P.complex.X (n + 1) ⟶ Y := f.val
        have h : (f' ≫ (c • 𝟙 Y)) = c • f' := by simp
        congr 1 }
  have hker : LinearMap.range S.moduleCatToCycles = LinearMap.ker L := by
    ext f
    change (∃ g, S.moduleCatToCycles g = f) ↔ P.extMk f.val (n + 2) rfl f.property = 0
    refine Iff.trans ?_ (P.extMk_eq_zero_iff (f.val : P.complex.X (n +
        1) ⟶ Y) _ rfl f.property n rfl).symm
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext hg⟩
  have hsurj : Function.Surjective L := by
    intro x
    obtain ⟨f, hf, h⟩ := P.extMk_surjective x (n + 2) rfl
    exact ⟨⟨f, hf⟩, h⟩
  exact ((K.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp)) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    L.quotKerEquivOfSurjective hsurj

end

/-- In positive degree, inhomogeneous group cohomology calculates the Yoneda Ext of the
trivial representation with arbitrary representation coefficients. -/
def groupCohomologyEquivRepExtSucc (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology A (n + 1) ≃ₗ[k] Abelian.Ext (Rep.trivial k G k) A (n + 1) :=
  (groupCohomologyIso A _ (Rep.barResolution k G)).toLinearEquiv ≪≫ₗ
    resolutionHomologyEquivExtSucc k (Rep.barResolution k G) A n

/-- Degree zero identifies both constructions with the invariant vectors. -/
def groupCohomologyEquivRepExtZero (A : Rep.{u} k G) :
    groupCohomology A 0 ≃ₗ[k] Abelian.Ext (Rep.trivial k G k) A 0 := by
  let e : (Rep.trivial k G k ⟶ A) ≃ₗ[k] (ModuleCat.of k k ⟶ (Rep.invariantsFunctor k G).obj A) :=
    { toEquiv := (Rep.invariantsAdjunction k G).homEquiv (ModuleCat.of k k) A
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  exact (groupCohomology.H0Iso A).toLinearEquiv ≪≫ₗ (LinearMap.ringLmapEquivSelf k k _).symm ≪≫ₗ
    (ModuleCat.homLinearEquiv (S := k) (M := ModuleCat.of k k) (N :=
      (Rep.invariantsFunctor k G).obj A)).symm ≪≫ₗ e.symm ≪≫ₗ Abelian.Ext.linearEquiv₀.symm

/-- The bar-complex comparison with Yoneda Ext, in every degree. -/
def groupCohomologyEquivRepExt (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology A n ≃ₗ[k] Abelian.Ext (Rep.trivial k G k) A n :=
  match n with
  | 0 => groupCohomologyEquivRepExtZero k G A
  | m + 1 => groupCohomologyEquivRepExtSucc k G A m

/-- The bar complex computes extensions of the counit module with arbitrary coefficients. -/
def groupCohomologyEquivModuleExt (M : ModuleCat.{u} k[G]) (n : ℕ) :
    groupCohomology (Rep.ofModuleMonoidAlgebra.obj M) n ≃ₗ[k]
      Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) M n :=
  groupCohomologyEquivRepExt k G _ n ≪≫ₗ
    (extCongr k (trivialRepIso k G) (Iso.refl (Rep.ofModuleMonoidAlgebra.obj M)) n).symm ≪≫ₗ
    (moduleRepExtEquiv k G _ M n).symm

/-- Inhomogeneous cohomology with trivial coefficients computes the homogeneous pieces
of the group algebra cohomology ring. -/
def groupCohomologyEquivGroupAlgebraExt (n : ℕ) :
    groupCohomology (Rep.trivial k G k) n ≃ₗ[k]
      Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) (Bialgebra.trivialModuleCat k k[G]) n :=
  groupCohomologyEquivRepExt k G _ n ≪≫ₗ (groupAlgebraExtEquivRepExt k G n).symm

/-- Finite-dimensional coefficients give finite-dimensional bar cohomology in each degree. -/
theorem finiteDimensional_groupCohomology [Finite G] (A : Rep.{u} k G)
    [FiniteDimensional k A] (n : ℕ) : FiniteDimensional k (groupCohomology A n) := by
  have : FiniteDimensional k ((groupCohomology.inhomogeneousCochains A).X n) :=
    inferInstanceAs (FiniteDimensional k ((Fin n → G) → A))
  have : FiniteDimensional k (groupCohomology.cocycles A n) :=
    FiniteDimensional.of_injective (groupCohomology.iCocycles A n).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective (groupCohomology.π A n).hom
    (fun x => groupCohomology_induction_on x (fun z => ⟨z, rfl⟩))

/-- Each graded piece is finite-dimensional, even when the characteristic divides the order. -/
theorem finiteDimensional_groupAlgebraExt [Finite G] (n : ℕ) :
    FiniteDimensional k (Abelian.Ext (Bialgebra.trivialModuleCat k k[G])
      (Bialgebra.trivialModuleCat k k[G]) n) := by
  have : FiniteDimensional k (Rep.trivial k G k) := inferInstanceAs (FiniteDimensional k k)
  have := finiteDimensional_groupCohomology k G (Rep.trivial k G k) n
  exact Module.Finite.equiv (groupCohomologyEquivGroupAlgebraExt k G n)

end
end OMA.EV

/- The cyclic period -/

noncomputable section

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped DirectSum ModuleCat.Algebra

universe u

theorem cyclic_connecting_surjective {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂]
    (Y : ModuleCat.{u} R) (n : ℕ) (x : Ext S.X₃ Y (n + 1)) :
    ∃ y : Ext S.X₁ Y n, hS.extClass.comp y (by omega) = x :=
  Ext.contravariant_sequence_exact₃ hS Y x (Ext.eq_zero_of_projective _) (by omega)

theorem cyclic_basis_in {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A]
    (S : Subalgebra k (cohomologyRing k A)) (n : ℕ)
    [FiniteDimensional k (Ext (trivialModuleCat k A) (trivialModuleCat k A) n)]
    (h : ∀ i, DirectSum.of _ n (Module.finBasis k _ i) ∈ S)
    (x : Ext (trivialModuleCat k A) (trivialModuleCat k A) n) : DirectSum.of _ n x ∈ S := by
  let f := DirectSum.lof k ℕ (fun j => Ext (trivialModuleCat k A) (trivialModuleCat k A) j) n
  have hspan : (⊤ : Submodule k _) ≤ S.toSubmodule.comap f := by
    rw [← (Module.finBasis k _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hspan (Submodule.mem_top (x := x))

theorem cyclic_of_comp {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A]
    {i j l : ℕ} (x : Ext (trivialModuleCat k A) (trivialModuleCat k A) i)
    (y : Ext (trivialModuleCat k A) (trivialModuleCat k A) j) (h : i + j = l) :
    (DirectSum.of _ l (x.comp y h) : cohomologyRing k A) =
      DirectSum.of _ i x * DirectSum.of _ j y := by
  subst l
  exact (cohomologyRing_of_mul_of _ _).symm

/-- A degree-two class inducing surjections by Yoneda composition gives finite generation
once degrees zero and one are finite-dimensional. -/
theorem finiteType_of_two_period {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A]
    [FiniteDimensional k (Ext (trivialModuleCat k A) (trivialModuleCat k A) 0)]
    [FiniteDimensional k (Ext (trivialModuleCat k A) (trivialModuleCat k A) 1)]
    (v : Ext (trivialModuleCat k A) (trivialModuleCat k A) 2)
    (hv : ∀ n (x : Ext (trivialModuleCat k A) (trivialModuleCat k A) (n + 2)),
      ∃ y : Ext (trivialModuleCat k A) (trivialModuleCat k A) n, v.comp y (by omega) = x) :
    Algebra.FiniteType k (cohomologyRing k A) := by
  classical
  let X := trivialModuleCat k A
  let b₀ := Module.finBasis k (Ext X X 0)
  let b₁ := Module.finBasis k (Ext X X 1)
  let s₀ : Set (cohomologyRing k A) := Set.range (fun i => DirectSum.of _ 0 (b₀ i))
  let s₁ : Set (cohomologyRing k A) := Set.range (fun i => DirectSum.of _ 1 (b₁ i))
  let s := s₀ ∪ s₁ ∪ {DirectSum.of _ 2 v}
  let S := Algebra.adjoin k s
  have hfinite : s.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_singleton _)
  have hof : ∀ n (x : Ext X X n), DirectSum.of _ n x ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact cyclic_basis_in S 0 fun i => Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
      | 1 => exact cyclic_basis_in S 1 fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      | n + 2 =>
        intro x
        obtain ⟨y, rfl⟩ := hv n x
        have hm := S.mul_mem (Algebra.subset_adjoin (Or.inr (Set.mem_singleton _)) :
          DirectSum.of _ 2 v ∈ S) (ih n (by omega) y)
        rw [cyclic_of_comp]
        exact hm
  have htop : S = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using DirectSum.induction_on with
    | zero => exact S.zero_mem
    | of i a => exact hof i a
    | add x y hx hy => exact S.add_mem hx hy
  exact ⟨⟨hfinite.toFinset, by simpa only [Set.Finite.coe_toFinset] using htop⟩⟩


section CyclicMaps

variable (k G : Type u) [Field k] [CommGroup G] [Fintype G]

/-- The counit module of the group algebra, used at both ends of the cyclic extension. -/
abbrev cyclicTriv := trivialModuleCat k (MonoidAlgebra k G)

/-- The regular module of the group algebra. -/
abbrev cyclicRegular := ModuleCat.of (MonoidAlgebra k G) (MonoidAlgebra k G)

/-- The augmentation from the regular module to the counit module. -/
def cyclicAug : cyclicRegular k G ⟶ cyclicTriv k G :=
  ModuleCat.ofHom (X := MonoidAlgebra k G) (Y :=
    cyclicTriv k G) (LinearMap.toSpanSingleton _ (cyclicTriv k G) (1 : k))

omit [Fintype G] in
lemma cyclicAug_eval (x : MonoidAlgebra k G) :
    cyclicAug k G x = counitAlgHom k (MonoidAlgebra k G) x := by
  change HMul.hMul (α := k) _ 1 = _
  exact mul_one _

omit [Fintype G] in
lemma cyclicAug_sum (x : MonoidAlgebra k G) :
    cyclicAug k G x = x.coeff.linearCombination k (fun _ => (1 : k)) := by
  rw [cyclicAug_eval]
  change (counitAlgHom k (MonoidAlgebra k G)).toLinearMap x =
    ((Finsupp.linearCombination k (fun _ : G => (1 : k))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) x
  congr 1
  ext a
  simp

/-- The regular-module endomorphism given by multiplication by the generator minus one. -/
def cyclicDelta (g : G) : cyclicRegular k G ⟶ cyclicRegular k G :=
  ModuleCat.ofHom (LinearMap.mulRight _ (MonoidAlgebra.single g 1 - 1))

omit [Fintype G] in
lemma cyclicDelta_eval (g : G) (x : MonoidAlgebra k G) :
    cyclicDelta k G g x = Representation.leftRegular k G g x - x := by
  change x * (MonoidAlgebra.single g 1 - 1) = _
  rw [mul_sub, mul_one, mul_comm]
  congr 1
  ext t
  simp

/-- The group-algebra element with the given scalar as coefficient at every group element. -/
def cyclicSum (r : k) : MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g r

omit [CommGroup G] in
lemma cyclicSum_coeff (r : k) (g : G) : (cyclicSum k G r).coeff g = r := by
  classical
  simp [cyclicSum, MonoidAlgebra.coeff_sum]

lemma cyclicMul_sum (x : MonoidAlgebra k G) (r : k) :
    x * cyclicSum k G r = cyclicSum k G (counitAlgHom k (MonoidAlgebra k G) x * r) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    ext h
    simp [MonoidAlgebra.of, cyclicSum_coeff]
  | add a b ha hb =>
    rw [add_mul, ha, hb, map_add, add_mul]
    ext h
    simp [cyclicSum_coeff]
  | smul c a ha =>
    rw [smul_mul_assoc, ha, map_smul]
    ext h
    simp [cyclicSum_coeff, smul_eq_mul, mul_assoc]

/-- The cyclic norm map from the counit module into the regular module. -/
def cyclicIota : cyclicTriv k G ⟶ cyclicRegular k G :=
  ModuleCat.ofHom (X := cyclicTriv k G) (Y := MonoidAlgebra k G) {
    toFun := cyclicSum k G
    map_add' r s := by
      change cyclicSum k G ((r : k) + s) = cyclicSum k G r + cyclicSum k G s
      ext h
      rw [MonoidAlgebra.coeff_add]
      exact (cyclicSum_coeff k G _ h).trans (congrArg₂ (· + ·)
        (cyclicSum_coeff k G _ h) (cyclicSum_coeff k G _ h)).symm
    map_smul' a r := (cyclicMul_sum k G a r).symm }

omit [Fintype G] in
lemma cyclic_delta_image [Finite G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range (cyclicDelta k G g).hom = LinearMap.ker (cyclicAug k G).hom := by
  ext x
  change (∃ y : MonoidAlgebra k G, cyclicDelta k G g y = x) ↔ cyclicAug k G x = 0
  rw [cyclicAug_sum]
  have hr := SetLike.ext_iff.mp
    (Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_linearCombination k g hg) x
  change (∃ y, Representation.leftRegular k G g y - y = x) ↔ _ at hr
  convert hr using 1
  · exact exists_congr fun y => by rw [cyclicDelta_eval k G g y]
  · rfl

lemma cyclic_iota_image (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range (cyclicIota k G).hom = LinearMap.ker (cyclicDelta k G g).hom := by
  ext x
  change (∃ r : k, cyclicSum k G r = x) ↔ cyclicDelta k G g x = 0
  rw [cyclicDelta_eval, sub_eq_zero]
  constructor
  · rintro ⟨r, rfl⟩
    ext t
    simp [cyclicSum_coeff]
  · intro hx
    refine ⟨x.coeff g, ?_⟩
    ext t
    exact (cyclicSum_coeff k G _ t).trans
      (Representation.coeff_of_leftRegular_of_generator g hg x hx t).symm

/-- The image of the generator-minus-one map as a group-algebra module. -/
abbrev cyclicImg (g : G) := ModuleCat.of (MonoidAlgebra k G) (cyclicDelta k G g).hom.range

omit [Fintype G] in
/-- The short complex from the image of the difference map to the counit module. -/
abbrev cyclicAugSeq [Finite G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ShortComplex (ModuleCat (MonoidAlgebra k G)) :=
  ShortComplex.mk
    (ModuleCat.ofHom ((cyclicDelta k G g).hom.range.subtype) :
      cyclicImg k G g ⟶ cyclicRegular k G) (cyclicAug k G) (by
        ext x
        exact (cyclic_delta_image k G g hg).le x.property)

omit [Fintype G] in
theorem cyclicAugSeq_exact [Finite G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cyclicAugSeq k G g hg).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (Submodule.range_subtype _).trans (cyclic_delta_image k G g hg)
  · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  · apply (ModuleCat.epi_iff_surjective _).2
    change Function.Surjective (fun x : MonoidAlgebra k G => (cyclicAug k G x : k))
    intro r
    refine ⟨MonoidAlgebra.single 1 (r : k), ?_⟩
    change cyclicAug k G _ = _
    rw [cyclicAug_eval]
    exact MonoidAlgebra.counit_single (R := k) (A := k) (1 : G) r

/-- The short complex from the counit module to the image of the difference map. -/
abbrev cyclicNormSeq (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ShortComplex (ModuleCat (MonoidAlgebra k G)) :=
  ShortComplex.mk (cyclicIota k G)
    (ModuleCat.ofHom ((cyclicDelta k G g).hom.rangeRestrict) :
      cyclicRegular k G ⟶ cyclicImg k G g) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact (cyclic_iota_image k G g hg).le ⟨x, rfl⟩)

theorem cyclicNormSeq_exact (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cyclicNormSeq k G g hg).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (cyclic_iota_image k G g hg).trans (LinearMap.ker_rangeRestrict _).symm
  · apply (ModuleCat.mono_iff_injective _).2
    intro a b hab
    change cyclicSum k G a = cyclicSum k G b at hab
    exact (cyclicSum_coeff k G a 1).symm.trans
      ((congrArg (fun t : MonoidAlgebra k G => t.coeff 1) hab).trans (cyclicSum_coeff k G b 1))
  · exact (ModuleCat.epi_iff_surjective _).2 (LinearMap.surjective_rangeRestrict
    (cyclicDelta k G g).hom)

theorem cyclic_finite_submodule {R : Type u} [Ring R] [Algebra k R]
    [FiniteDimensional k R] (M : ModuleCat.{u} R) (f : M ⟶ ModuleCat.of R R)
    (hf : Function.Injective f) : FiniteDimensional k M := by
  let j : M →ₗ[k] R :=
    { toFun := f
      map_add' := f.hom.map_add
      map_smul' := fun c x => by
        change f.hom ((algebraMap k R c) • x) = c • f.hom x
        rw [map_smul]
        exact (Algebra.smul_def c (f.hom x : R)).symm }
  exact FiniteDimensional.of_injective j hf

theorem cyclic_ext_zero_finite {R : Type u} [Ring R] [Algebra k R]
    (M N : ModuleCat.{u} R) [FiniteDimensional k M] [FiniteDimensional k N] :
    FiniteDimensional k (Ext M N 0) := by
  let e : Ext M N 0 ≃ₗ[k] (M →ₗ[R] N) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  let incl : (M →ₗ[R] N) →ₗ[k] (M →ₗ[k] N) :=
    { toFun := fun f => f.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective incl := fun _ _ h =>
    LinearMap.ext fun x => congrFun (congrArg DFunLike.coe h) x
  have : FiniteDimensional k (M →ₗ[R] N) := FiniteDimensional.of_injective incl hinj
  exact Module.Finite.equiv e.symm

/-- A single degree-two class gives periodicity with arbitrary coefficient modules. It gives a
surjection starting in degree zero and an isomorphism in every positive degree. -/
theorem exists_cyclic_period (k G : Type u) [Field k] [Group G] [Finite G] [IsCyclic G] :
    ∃ v : Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) 2,
      ∀ (Y : ModuleCat.{u} (MonoidAlgebra k G)) (n : ℕ),
        Function.Surjective (v.precompOfLinear k Y (a := n) (b := n + 2) (by omega)) ∧
        Function.Injective (v.precompOfLinear k Y (a := n + 1) (b := n + 3) (by omega)) := by
  classical
  let := IsCyclic.commGroup (α := G)
  let := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let S := cyclicAugSeq_exact k G g hg
  let T := cyclicNormSeq_exact k G g hg
  have : Projective (cyclicRegular k G) := by apply
    ModuleCat.projective_of_categoryTheory_projective
  have : Projective (cyclicAugSeq k G g hg).X₂ := ‹Projective (cyclicRegular k G)›
  have : Projective (cyclicNormSeq k G g hg).X₂ := ‹Projective (cyclicRegular k G)›
  refine ⟨S.extClass.comp T.extClass rfl, fun Y n => ⟨?_, ?_⟩⟩
  · intro x
    obtain ⟨t, ht⟩ := cyclic_connecting_surjective S Y (n + 1) x
    obtain ⟨y, hy⟩ := cyclic_connecting_surjective T Y n t
    refine ⟨y, ?_⟩
    exact (Ext.comp_assoc S.extClass T.extClass y rfl (by omega : 1 + n = n + 1)
      (by omega : 1 + 1 + n = n + 2)).trans ((congrArg (fun z : Ext (cyclicImg k G g) Y (n + 1) =>
        S.extClass.comp z (by omega : 1 + (n + 1) = n + 2)) hy).trans ht)
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have heq : S.extClass.comp (T.extClass.comp x (by omega : 1 + (n + 1) = n + 2))
        (by omega : 1 + (n + 2) = n + 3) = 0 :=
      (Ext.comp_assoc S.extClass T.extClass x rfl (by omega) (by omega)).symm.trans hx
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ S Y _ (by omega) heq
    rw [Ext.eq_zero_of_projective a, Ext.comp_zero] at ha
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ T Y _ (by omega) ha.symm
    rw [Ext.eq_zero_of_projective b, Ext.comp_zero] at hb
    exact hb.symm

/-- The Yoneda algebra of the trivial module of a finite cyclic group is finitely generated. -/
theorem finiteType_of_isCyclic (k G : Type u) [Field k] [Group G] [Finite G] [IsCyclic G] :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k G)) := by
  classical
  let := IsCyclic.commGroup (α := G)
  let := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let hS := cyclicAugSeq_exact k G g hg
  let X := cyclicTriv k G
  let I := cyclicImg k G g
  have : Projective (cyclicRegular k G) := by
    apply ModuleCat.projective_of_categoryTheory_projective
  have : Projective (cyclicAugSeq k G g hg).X₂ := ‹Projective (cyclicRegular k G)›
  have hI : @Module.Finite k I _ _ (ModuleCat.moduleOfAlgebraModule (k := k) I) :=
    cyclic_finite_submodule k I (cyclicAugSeq k G g hg).f Subtype.val_injective
  have : FiniteDimensional k (Ext I X 0) := @cyclic_ext_zero_finite k _ _ _ _ I X hI inferInstance
  have : FiniteDimensional k (Ext X X 0) := cyclic_ext_zero_finite k X X
  have : FiniteDimensional k (Ext X X 1) := Module.Finite.of_surjective
    (hS.extClass.precompOfLinear k X (a := 0) (b := 1) rfl)
    (cyclic_connecting_surjective hS X 0)
  obtain ⟨v, hv⟩ := exists_cyclic_period k G
  exact finiteType_of_two_period v fun n => (hv X n).1

end CyclicMaps

end OMA.EV

end
