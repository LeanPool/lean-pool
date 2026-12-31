/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.Restriction

/-! # Transfer and the projection formula -/

@[expose] public section

/- Finite filtration in each degree -/

noncomputable section

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped DirectSum

universe u v

/-- Project elements of `L` lying in `P` to the layer of `P` modulo `P ⊓ Q`.
For successive terms of a decreasing filtration the target is `P / Q`. -/
def filtrationSymbol {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (P Q L : Submodule k V) :
    (P ⊓ L : Submodule k V) →ₗ[k] P ⧸ Q.comap P.subtype :=
  (Q.comap P.subtype).mkQ.comp (Submodule.inclusion inf_le_left)

/-- Surjectivity onto a layer is precisely the ability to subtract a representative in `L`
and move the residual element into the next filtration term. -/
theorem filtrationSymbol_surjective_iff {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (P Q L : Submodule k V) :
    Function.Surjective (filtrationSymbol P Q L) ↔
      ∀ x ∈ P, ∃ y ∈ P, y ∈ L ∧ x - y ∈ Q := by
  constructor
  · intro h x hx
    let a : P := ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h ((Q.comap P.subtype).mkQ a)
    let z : P := ⟨y, y.property.1⟩
    have hdiff : a - z ∈ Q.comap P.subtype := (Submodule.Quotient.eq _).mp hy.symm
    exact ⟨y, y.property.1, y.property.2, hdiff⟩
  · intro h t
    obtain ⟨x, rfl⟩ := (Q.comap P.subtype).mkQ_surjective t
    obtain ⟨y, hyP, hyL, hxy⟩ := h x x.property
    refine ⟨⟨y, hyP, hyL⟩, Eq.symm ?_⟩
    exact (Submodule.Quotient.eq _).mpr hxy

/-- Surjectivity onto each layer lets one subtract successive lifts until the error is zero. -/
theorem eq_top_of_filtrationSymbol_surjective {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (L : Submodule k V) (F : ℕ → Submodule k V) (b : ℕ) (h₀ : F 0 = ⊤) (hb : F b = ⊥)
    (hs : ∀ p < b, Function.Surjective (filtrationSymbol (F p) (F (p + 1)) L)) :
    L = ⊤ := by
  have hfull : F 0 ≤ L := by
    refine Nat.decreasingInduction (motive := fun p _ => F p ≤ L) ?_ ?_ (Nat.zero_le b)
    · intro p hp ih x hx
      obtain ⟨y, _, hy, hrem⟩ := (filtrationSymbol_surjective_iff _ _ _).1 (hs p hp) x hx
      exact sub_add_cancel x y ▸ L.add_mem (ih hrem) hy
    · simp [hb]
  exact top_unique (h₀ ▸ hfull)

section Yoneda

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A]

/-- A homogeneous component of the Yoneda cohomology algebra. -/
abbrev cohomologyDegree (k : Type u) [Field k] (A : Type u) [Ring A] [Bialgebra k A] (n : ℕ) :=
  Ext (trivialModuleCat k A) (trivialModuleCat k A) n

/-- The part of a subspace of the cohomology ring in degree `n`. -/
def homogeneousSlice (U : Submodule k (cohomologyRing k A)) (n : ℕ) :
    Submodule k (cohomologyDegree k A n) :=
  U.comap (DirectSum.lof k ℕ (cohomologyDegree k A) n)

/-- Degreewise filtered reconstruction of a subspace in the full Yoneda algebra. The termination
bound may depend on the degree. -/
theorem cohomologySubmodule_eq_top_of_filtered_symbols (U : Submodule k (cohomologyRing k A))
    (F : ∀ n, ℕ → Submodule k (cohomologyDegree k A n)) (b : ℕ → ℕ)
    (h₀ : ∀ n, F n 0 = ⊤) (hb : ∀ n, F n (b n) = ⊥)
    (hs : ∀ n p, p < b n → Function.Surjective
      (filtrationSymbol (F n p) (F n (p + 1)) (homogeneousSlice U n))) : U = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact U.zero_mem
  | of n a =>
    have ht := eq_top_of_filtrationSymbol_surjective _ (F n) (b n) (h₀ n) (hb n) (hs n)
    exact (show a ∈ homogeneousSlice U n by rw [ht]; exact Submodule.mem_top)
  | add x y hx hy => exact U.add_mem hx hy

/-- Lifts of associated-graded module generators generate the whole cohomology ring as a module
over the chosen subalgebra, provided their span maps onto every filtration layer. -/
theorem cohomologyModuleFinite_of_filtered_symbols (C : Subalgebra k (cohomologyRing k A))
    (m : Finset (cohomologyRing k A)) (F : ∀ n, ℕ → Submodule k (cohomologyDegree k A n))
      (b : ℕ → ℕ)
    (h₀ : ∀ n, F n 0 = ⊤) (hb : ∀ n, F n (b n) = ⊥)
    (hs : ∀ n p, p < b n → Function.Surjective (filtrationSymbol (F n p) (F n (p + 1))
      (homogeneousSlice ((Submodule.span C (m : Set _)).restrictScalars k) n))) :
    Module.Finite C (cohomologyRing k A) := by
  have h := cohomologySubmodule_eq_top_of_filtered_symbols _ F b h₀ hb hs
  refine ⟨⟨m, top_unique ?_⟩⟩
  intro x _
  exact (show x ∈ (Submodule.span C (m : Set _)).restrictScalars k by rw [h]; exact
    Submodule.mem_top)

/-- If all associated-graded layers are represented by expressions in finitely many lifted
classes, these same classes generate the Yoneda algebra. -/
theorem finiteType_of_filtered_symbols (s : Finset (cohomologyRing k A))
    (F : ∀ n, ℕ → Submodule k (cohomologyDegree k A n)) (b : ℕ → ℕ)
    (h₀ : ∀ n, F n 0 = ⊤) (hb : ∀ n, F n (b n) = ⊥)
    (hs : ∀ n p, p < b n → Function.Surjective (filtrationSymbol (F n p) (F n (p + 1))
      (homogeneousSlice (Algebra.adjoin k (s : Set _)).toSubmodule n))) :
    Algebra.FiniteType k (cohomologyRing k A) := by
  refine ⟨⟨s, top_unique ?_⟩⟩
  have h := cohomologySubmodule_eq_top_of_filtered_symbols _ F b h₀ hb hs
  intro x _
  exact (show x ∈ (Algebra.adjoin k (s : Set _)).toSubmodule by rw [h]; exact Submodule.mem_top)

end Yoneda
end OMA.EV

end

/- Corestriction and the projection formula -/

namespace OMA.EV
open CategoryTheory
universe u
noncomputable section

variable {G : Type u} [Group G] (k : Type u) [Field k] (H : Subgroup G)

/-- The coinduced trivial representation of the subgroup on the coefficient field. -/
abbrev coindScalars := Rep.coind H.subtype (Rep.trivial k H k)

/-- Coinduced scalar functions are constant on right cosets. Inversion identifies their
arguments with the usual quotient by left cosets. -/
def cosetValue (f : coindScalars k H) : G ⧸ H → k :=
  Quotient.lift (fun a : G => f.val a⁻¹) fun a b h => by
    have h' : b⁻¹ * a ∈ H := by
      simpa using H.inv_mem (QuotientGroup.leftRel_apply.mp h)
    have hf := f.property (⟨b⁻¹ * a, h'⟩ : H) a⁻¹
    simpa [mul_assoc] using hf.symm

lemma cosetValue_smul (g : G) (f : coindScalars k H) (q : G ⧸ H) :
    cosetValue k H ((coindScalars k H).ρ g f) q = cosetValue k H f (g⁻¹ • q) := by
  induction q using Quotient.inductionOn with
  | _ a =>
    change f.val (a⁻¹ * g) = f.val ((g⁻¹ * a)⁻¹)
    simp

/-- The coefficient map for restriction sends a scalar to the constant coset function. -/
def coindScalarConst : Rep.trivial k G k ⟶ coindScalars k H :=
  Rep.resCoindToHom H.subtype _ _ (𝟙 _)

/-- The norm on coinduced coefficients adds one value per coset. -/
def coindScalarSum [H.FiniteIndex] : coindScalars k H ⟶ Rep.trivial k G k := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  refine ConcreteCategory.ofHom (C := Rep k G) {
    toFun := fun f => ∑ q : G ⧸ H, cosetValue k H f q
    map_add' := ?_
    map_smul' := ?_
    isIntertwining' := ?_ }
  · intro f z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    exact Quotient.inductionOn q (fun _ => rfl)
  · intro c f
    change (∑ q : G ⧸ H, cosetValue k H (c • f) q) = c • ∑ q : G ⧸ H, cosetValue k H f q
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    exact Quotient.inductionOn q (fun _ => rfl)
  · intro g
    apply LinearMap.ext
    intro f
    change (∑ q : G ⧸ H, cosetValue k H ((coindScalars k H).ρ g f) q) =
      ∑ q : G ⧸ H, cosetValue k H f q
    calc
      _ = ∑ q : G ⧸ H, cosetValue k H f (g⁻¹ • q) :=
        Finset.sum_congr rfl fun q _ => cosetValue_smul k H g f q
      _ = _ := Equiv.sum_comp (MulAction.toPerm g⁻¹) (cosetValue k H f)

theorem coindScalarConst_comp_sum [H.FiniteIndex] :
    (coindScalarConst k H ≫ coindScalarSum k H) = H.index • 𝟙 (Rep.trivial k G k) := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  change (∑ q : G ⧸ H, cosetValue k H (coindScalarConst k H c) q) = H.index • c
  have hq (q : G ⧸ H) : cosetValue k H (coindScalarConst k H c) q = c := by
    induction q using Quotient.inductionOn with
    | _ a => rfl
  simp only [hq, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card]
  rfl

/-- Restriction expressed through the coefficient adjunction and Shapiro's lemma. -/
def shapiroRestriction (n : ℕ) : groupCohomology (Rep.trivial k G k) n ⟶
    groupCohomology (Rep.trivial k H k) n :=
  (groupCohomology.functor k G n).map (coindScalarConst k H) ≫
    (groupCohomology.coindIso (Rep.trivial k H k) n).hom

/-- Additive transfer, calculated by summing coinduced coefficients. -/
def shapiroTransfer [H.FiniteIndex] (n : ℕ) : groupCohomology (Rep.trivial k H k) n ⟶
    groupCohomology (Rep.trivial k G k) n :=
  (groupCohomology.coindIso (Rep.trivial k H k) n).inv ≫
    (groupCohomology.functor k G n).map (coindScalarSum k H)

theorem shapiroRestriction_comp_transfer [H.FiniteIndex] (n : ℕ) :
    (shapiroRestriction k H n ≫ shapiroTransfer k H n) = H.index • 𝟙 _ := by
  unfold shapiroRestriction shapiroTransfer
  erw [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
    coindScalarConst_comp_sum]
  change (HomologicalComplex.homologyFunctor _ _ n).map
    ((groupCohomology.cochainsFunctor k G).map (H.index • 𝟙 _)) = _
  rw [(groupCohomology.cochainsFunctor k G).map_nsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

section
open Abelian Limits
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [Abelian C] [Abelian D]
  [EnoughProjectives C] [HasExt.{u} C] [HasExt.{u} D]
variable (F : C ⥤ D) (U : D ⥤ C) [F.Additive] [U.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Naturality of a transformation out of the identity on both endpoints of an
extension. Dimension shifting reduces the statement to naturality for short exact sequences. -/
theorem mapExt_unit_naturality (η : 𝟭 C ⟶ F ⋙ U) {X Y : C} {n : ℕ} (e : Ext X Y n) :
    e.comp (Ext.mk₀ (η.app Y)) (add_zero _) =
      (Ext.mk₀ (η.app X)).comp ((e.mapExactFunctor F).mapExactFunctor U) (zero_add _) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg Ext.mk₀ (η.naturality f)
  | succ n ih =>
    let P : ProjectivePresentation X := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (kernel.condition P.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    have : Projective S.X₂ := P.projective
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ hS Y e
      (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
    rw [← hv, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.comp_assoc_of_third_deg_zero, ih]
    rw [← Ext.comp_assoc_of_second_deg_zero]
    erw [Ext.mapExactFunctor_extClass F hS, Ext.mapExactFunctor_extClass U (hS.map_of_exact F)]
    have h := hS.extClass_naturality ((hS.map_of_exact F).map_of_exact U) (S.mapNatTrans η)
    rw [show hS.extClass.comp (Ext.mk₀ (η.app S.X₁)) (add_zero 1) =
      (Ext.mk₀ (η.app S.X₃)).comp ((hS.map_of_exact F).map_of_exact U).extClass (zero_add 1) from h]
    apply Ext.comp_assoc
    omega

theorem transfer_projection_aux (η : 𝟭 C ⟶ F ⋙ U) (T : C) (ε : U.obj (F.obj T) ⟶ T)
    {a b : ℕ} (x : Ext T T a) (y : Ext (F.obj T) (F.obj T) b) :
    ((Ext.mk₀ (η.app T)).comp (((x.mapExactFunctor F).comp y rfl).mapExactFunctor U)
      (zero_add _)).comp (Ext.mk₀ ε) (add_zero _) =
      x.comp (((Ext.mk₀ (η.app T)).comp (y.mapExactFunctor U) (zero_add _)).comp
        (Ext.mk₀ ε) (add_zero _)) rfl := by
  rw [Ext.mapExactFunctor_comp, ← Ext.comp_assoc (Ext.mk₀ (η.app T)) _ _ (zero_add a) rfl
    (by simp), ← mapExt_unit_naturality, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero]


end

open Abelian Limits

local instance transferHasExt (J : Type u) [Group J] : HasExt.{u} (Rep.{u} k J) :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k J)

local instance : (Rep.coindFunctor.{u} k H.subtype).Additive where
  map_add := by intros; rfl

local instance : PreservesFiniteColimits (Rep.coindFunctor.{u} k H.subtype) := by
  let F := Rep.coindFunctor.{u} k H.subtype
  have : F.PreservesHomology := F.preservesHomology_of_preservesEpis_and_kernels
  exact F.preservesFiniteColimits_of_preservesHomology

/-- Corestriction on Yoneda extensions: coinduce the extension, pull back along the
constant functions, and push out along the sum over cosets. -/
def yonedaTransfer [H.FiniteIndex] (n : ℕ) :
    Ext (Rep.trivial k H k) (Rep.trivial k H k) n →+
      Ext (Rep.trivial k G k) (Rep.trivial k G k) n :=
  ((Ext.mk₀ (coindScalarSum k H)).postcomp _ (add_zero _)).comp <|
    ((Ext.mk₀ (coindScalarConst k H)).precomp _ (zero_add _)).comp <|
      (Rep.coindFunctor.{u} k H.subtype).mapExtAddHom _ _ n

/-- The projection formula for homogeneous Yoneda classes. -/
theorem yonedaTransfer_projection [H.FiniteIndex] {a b : ℕ}
    (x : Ext (Rep.trivial k G k) (Rep.trivial k G k) a)
    (y : Ext (Rep.trivial k H k) (Rep.trivial k H k) b) :
    yonedaTransfer k H (a + b) ((x.mapExactFunctor (Rep.resFunctor H.subtype)).comp y rfl) =
      x.comp (yonedaTransfer k H b y) rfl :=
  transfer_projection_aux (Rep.resFunctor (k := k) H.subtype) (Rep.coindFunctor.{u} k H.subtype)
    (Rep.resCoindAdjunction.{u} k H.subtype).unit (Rep.trivial k G k) (coindScalarSum k H) x y

/-- On the actual restriction of Yoneda extensions the transfer is multiplication by the index. -/
theorem yonedaTransfer_restriction [H.FiniteIndex] {n : ℕ}
    (x : Ext (Rep.trivial k G k) (Rep.trivial k G k) n) :
    yonedaTransfer k H n (x.mapExactFunctor (Rep.resFunctor H.subtype)) = H.index • x := by
  let F := Rep.resFunctor (k := k) H.subtype
  let U := Rep.coindFunctor.{u} k H.subtype
  let η := (Rep.resCoindAdjunction.{u} k H.subtype).unit
  let T := Rep.trivial k G k
  change ((Ext.mk₀ (η.app T)).comp ((x.mapExactFunctor F).mapExactFunctor U) (zero_add n)).comp
    (Ext.mk₀ (coindScalarSum k H)) (add_zero n) = _
  rw [← mapExt_unit_naturality, Ext.comp_assoc_of_second_deg_zero]
  change x.comp ((Ext.mk₀ (coindScalarConst k H)).comp (Ext.mk₀ (coindScalarSum k H)) rfl)
    (add_zero n) = _
  rw [Ext.mk₀_comp_mk₀]
  rw [coindScalarConst_comp_sum, ← Nat.cast_smul_eq_nsmul k, Ext.mk₀_smul, Ext.comp_smul,
    Ext.comp_mk₀_id, Nat.cast_smul_eq_nsmul]

end
end OMA.EV
