/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.Contraction
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
public import TauCeti.Algebra.Coalgebra.Subcomodule.DirectedUnion

/-!
# Natural maps `M → M ⊗ V` on finite-dimensional comodules

Let `C` be a coalgebra over a field `k` and `V` a vector space. A linear map `s : C → V` gives on
every finite-dimensional comodule `M` the map `m ↦ ∑ m₀ ⊗ s(m₁)`, natural in `M`. We prove that
every natural family of linear maps `M → M ⊗ V` is of this form for a unique `s`
(`naturalFamilyEquiv`, `existsUnique_coactAlong`). For `V = k` this says that the natural
endomorphisms of the forgetful functor to vector spaces are the convolution algebra dual to `C`
(`endForgetMulEquiv`).

The linear map is glued from its restrictions to the finite-dimensional subcomodules of `C`, which
cover `C` by the fundamental theorem on comodules (in Tau Ceti).
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory TauCeti TauCeti.Comodule

namespace LeanPool.ComoduleReconstruction

universe u v w x

/-- The action of a form is the contraction of the coaction with it. -/
theorem convolutionAction_eq_rid {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]
    (r : WithConv (C →ₗ[R] R)) (m : M) :
    convolutionAction r m = TensorProduct.rid R M (coactAlong M r.ofConv m) := by
  rw [convolutionAction_apply, LinearMap.tensorComponent_def]
  rfl

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {V : Type x} [AddCommGroup V] [Module k V]

/-- Two elements of `M ⊗ W` agree if all functionals on `M` give them the same value in `W`. -/
theorem tensor_ext_functional {M : Type*} [AddCommMonoid M] [Module k M]
    {W : Type*} [AddCommMonoid W] [Module k W] {x y : M ⊗[k] W}
    (h : ∀ φ : M →ₗ[k] k, TensorProduct.lid k W (φ.rTensor W x) =
      TensorProduct.lid k W (φ.rTensor W y)) : x = y := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let b := Module.Free.chooseBasis k M
  have key : ∀ (z : M ⊗[k] W) i, TensorProduct.equivFinsuppOfBasisLeft b z i =
      TensorProduct.lid k W ((b.coord i).rTensor W z) := fun z i => by
    induction z with
    | tmul m v => simp
    | add z z' hz hz' => simp only [map_add, add_apply, hz, hz']
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [key, key, h]

variable (k C V) in
/-- The natural families of linear maps `η_M : M → M ⊗ V`, for `M` a finite-dimensional
comodule. -/
def NaturalFamily :
    Submodule k (∀ M : FGComoduleCat.{u, v, v} k C, M →ₗ[k] M ⊗[k] V) where
  carrier := {η | ∀ ⦃M N : FGComoduleCat.{u, v, v} k C⦄ (f : M ⟶ N) (m : M),
    η N (f.hom.toLinearMap m) = f.hom.toLinearMap.rTensor V (η M m)}
  add_mem' {η θ} hη hθ M N f m := by
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, hη f m, hθ f m]
  zero_mem' M N f m := by simp
  smul_mem' c η hη M N f m := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, hη f m]

theorem mem_naturalFamily {η : ∀ M : FGComoduleCat.{u, v, v} k C, M →ₗ[k] M ⊗[k] V} :
    η ∈ NaturalFamily k C V ↔ ∀ ⦃M N : FGComoduleCat.{u, v, v} k C⦄ (f : M ⟶ N) (m : M),
      η N (f.hom.toLinearMap m) = f.hom.toLinearMap.rTensor V (η M m) := Iff.rfl

variable (k C V) in
/-- The natural family `m ↦ ∑ m₀ ⊗ s(m₁)` of a linear map `s : C → V`. -/
def familyOfLinear : (C →ₗ[k] V) →ₗ[k] NaturalFamily k C V where
  toFun s := ⟨fun M => coactAlong M s, fun _ _ f m => coactAlong_naturality s f.hom m⟩
  map_add' s t := Subtype.ext (funext fun M => map_add (coactAlong M) s t)
  map_smul' r s := Subtype.ext (funext fun M => map_smul (coactAlong M) r s)

@[simp]
theorem familyOfLinear_coe (s : C →ₗ[k] V) (M : FGComoduleCat.{u, v, v} k C) :
    (familyOfLinear k C V s : ∀ M : FGComoduleCat.{u, v, v} k C, M →ₗ[k] M ⊗[k] V) M =
      coactAlong M s := rfl

variable (k C) in
/-- The finite-dimensional subcomodules of the regular comodule. -/
abbrev FiniteRegular : Set (Subcomodule k C C) :=
  Subcomodule.finiteSubcomodules (R := k) (C := C) (M := C)

/-- A finite-dimensional subcomodule of `C` as an object of the category of finite-dimensional
comodules. -/
noncomputable abbrev regularObject (N : FiniteRegular k C) : FGComoduleCat.{u, v, v} k C :=
  ⟨ComoduleCat.of k C N.val, Subcomodule.mem_finiteSubcomodules.mp N.property⟩

/-- The counit restricted to a finite-dimensional subcomodule of `C`. -/
noncomputable abbrev regularCounit (N : FiniteRegular k C) : regularObject N →ₗ[k] k :=
  Coalgebra.counit (R := k) (A := C) ∘ₗ SMulMemClass.subtype N.val

/-- The inclusion of a finite-dimensional subcomodule of `C` in a larger one. -/
noncomputable def regularInclusion {N Q : FiniteRegular k C} (h : N.val ≤ Q.val) :
    regularObject N ⟶ regularObject Q :=
  ObjectProperty.homMk (ComoduleCat.ofHom (R := k) (C := C)
    ((Subcomodule.subtype N.val).codRestrict Q.val fun n => by
      rw [Subcomodule.subtype_apply]
      exact h n.property))

theorem regularInclusion_toLinearMap {N Q : FiniteRegular k C} (h : N.val ≤ Q.val) :
    (regularInclusion h).hom.toLinearMap = Submodule.inclusion h :=
  LinearMap.ext fun n => Subtype.ext <|
    (Comodule.Hom.codRestrict_apply (Subcomodule.subtype N.val) Q.val _ n).trans
      (Subcomodule.subtype_apply N.val n)

/-- The value of a natural family on a finite-dimensional subcomodule of `C`, read through the
counit. -/
noncomputable def localValue (η : NaturalFamily k C V) (N : FiniteRegular k C) : N.val →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (regularCounit N).rTensor V ∘ₗ η.val (regularObject N)

theorem localValue_apply (η : NaturalFamily k C V) (N : FiniteRegular k C) (n : N.val) :
    localValue η N n =
      TensorProduct.lid k V ((regularCounit N).rTensor V (η.val (regularObject N) n)) := rfl

theorem localValue_inclusion (η : NaturalFamily k C V) (N Q : FiniteRegular k C)
    (h : N.val ≤ Q.val) : localValue η N = localValue η Q ∘ₗ Submodule.inclusion h := by
  refine LinearMap.ext fun n => ?_
  have hn := η.property (regularInclusion h) n
  rw [regularInclusion_toLinearMap] at hn
  rw [LinearMap.comp_apply, localValue_apply, localValue_apply]
  refine Eq.trans ?_ (congrArg (fun z => TensorProduct.lid k V
    ((regularCounit Q).rTensor V z)) hn).symm
  exact congrArg (TensorProduct.lid k V)
    (LinearMap.rTensor_comp_apply V (regularCounit Q) (Submodule.inclusion h) _)

/-- The linear map `C → V` of a natural family. -/
noncomputable def linearOfFamily (η : NaturalFamily k C V) : C →ₗ[k] V :=
  Subcomodule.finiteSubcomoduleLift (localValue η) (localValue_inclusion η)

/-- A finite-dimensional comodule maps onto a finite-dimensional subcomodule of `C` by its matrix
coefficients for a functional `φ`. -/
theorem exists_regular_hom (M : FGComoduleCat.{u, v, v} k C) (φ : M →ₗ[k] k) :
    ∃ (N : FiniteRegular k C) (f : M ⟶ regularObject N),
      (∀ m : M, SMulMemClass.subtype N.val (f.hom.toLinearMap m) =
        matrixCoefficient (R := k) (C := C) φ m) ∧
      regularCounit N ∘ₗ f.hom.toLinearMap = φ := by
  let c := matrixCoefficientHom (R := k) (C := C) (M := M) φ
  let N : FiniteRegular k C :=
    ⟨c.range, Subcomodule.mem_finiteSubcomodules.mpr c.range_finite⟩
  let f : M ⟶ regularObject N :=
    ObjectProperty.homMk
      (ComoduleCat.ofHom (R := k) (C := C) (c.codRestrict c.range c.mem_range_self))
  have hf : ∀ m : M, SMulMemClass.subtype N.val (f.hom.toLinearMap m) =
      matrixCoefficient (R := k) (C := C) φ m := fun m =>
    (Comodule.Hom.codRestrict_apply c c.range c.mem_range_self m).trans
      (matrixCoefficientHom_apply φ m)
  refine ⟨N, f, hf, LinearMap.ext fun m => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, counit_matrixCoefficient]

/-- The linear map of a natural family is determined by its values on matrix coefficients:
`s(c_{φ, m}) = (φ ⊗ V)(η_M(m))`. -/
theorem linearOfFamily_matrixCoefficient (η : NaturalFamily k C V)
    (M : FGComoduleCat.{u, v, v} k C) (φ : M →ₗ[k] k) (m : M) :
    linearOfFamily η (matrixCoefficient (R := k) (C := C) φ m) =
      TensorProduct.lid k V (φ.rTensor V (η.val M m)) := by
  obtain ⟨N, f, hf, hφ⟩ := exists_regular_hom M φ
  rw [← hf m]
  refine (Subcomodule.finiteSubcomoduleLift_apply (localValue η) (localValue_inclusion η) N
    (f.hom.toLinearMap m)).trans ?_
  rw [localValue_apply]
  refine (congrArg (fun z => TensorProduct.lid k V
    ((regularCounit N).rTensor V z)) (η.property f m)).trans ?_
  rw [← LinearMap.rTensor_comp_apply]
  exact congrArg (fun ψ : M →ₗ[k] k => TensorProduct.lid k V (ψ.rTensor V (η.val M m))) hφ

/-- Every element of `C` is a matrix coefficient of a finite-dimensional comodule. -/
theorem exists_matrixCoefficient_eq (c : C) :
    ∃ (M : FGComoduleCat.{u, v, v} k C) (φ : M →ₗ[k] k) (m : M),
      matrixCoefficient (R := k) (C := C) φ m = c := by
  obtain ⟨N, hN, hc⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := C) c
  let N' : FiniteRegular k C := ⟨N, Subcomodule.mem_finiteSubcomodules.mpr hN⟩
  exact ⟨regularObject N', regularCounit N', (⟨c, hc⟩ : N),
    matrixCoefficient_counit_comp_subtype N ⟨c, hc⟩⟩

/-- **Reconstruction.** The natural families `M → M ⊗ V` on the finite-dimensional comodules of a
coalgebra `C` are the linear maps `s : C → V`, by `m ↦ ∑ m₀ ⊗ s(m₁)`. -/
noncomputable def naturalFamilyEquiv : (C →ₗ[k] V) ≃ₗ[k] NaturalFamily k C V where
  __ := familyOfLinear k C V
  invFun := linearOfFamily
  left_inv s := LinearMap.ext fun c => by
    obtain ⟨M, φ, m, rfl⟩ := exists_matrixCoefficient_eq (k := k) c
    exact (linearOfFamily_matrixCoefficient _ M φ m).trans (lid_rTensor_coactAlong s φ m)
  right_inv η := Subtype.ext <| funext fun M => LinearMap.ext fun m =>
    tensor_ext_functional fun φ => (lid_rTensor_coactAlong _ φ m).trans
      (linearOfFamily_matrixCoefficient η M φ m)

@[simp]
theorem naturalFamilyEquiv_coe (s : C →ₗ[k] V) (M : FGComoduleCat.{u, v, v} k C) :
    (naturalFamilyEquiv s : ∀ M : FGComoduleCat.{u, v, v} k C, M →ₗ[k] M ⊗[k] V) M =
      coactAlong M s := rfl

/-- The components of a natural family are the contractions with its linear map. -/
theorem coactAlong_naturalFamilyEquiv_symm (η : NaturalFamily k C V)
    (M : FGComoduleCat.{u, v, v} k C) : coactAlong M (naturalFamilyEquiv.symm η) = η.val M :=
  congrArg (fun θ : NaturalFamily k C V => θ.val M) (naturalFamilyEquiv.apply_symm_apply η)

/-- A linear map on `C` is determined by its contractions with the finite-dimensional
comodules. -/
theorem coactAlong_eq_iff (s t : C →ₗ[k] V) :
    (∀ M : FGComoduleCat.{u, v, v} k C, coactAlong M s = coactAlong M t) ↔ s = t :=
  ⟨fun h => naturalFamilyEquiv.injective (Subtype.ext (funext h)), fun h _ => h ▸ rfl⟩

/-- **Reconstruction, elementary form.** Every family of linear maps `η_M : M → M ⊗ V`, natural in
the finite-dimensional comodule `M`, is `m ↦ ∑ m₀ ⊗ s(m₁)` for a unique linear map `s : C → V`. -/
theorem existsUnique_coactAlong
    (η : ∀ M : FGComoduleCat.{u, v, v} k C, M →ₗ[k] M ⊗[k] V)
    (hη : ∀ ⦃M N : FGComoduleCat.{u, v, v} k C⦄ (f : M ⟶ N) (m : M),
      η N (f.hom.toLinearMap m) = f.hom.toLinearMap.rTensor V (η M m)) :
    ∃! s : C →ₗ[k] V, ∀ M, η M = coactAlong M s := by
  refine ⟨naturalFamilyEquiv.symm ⟨η, hη⟩,
    fun M => (coactAlong_naturalFamilyEquiv_symm ⟨η, hη⟩ M).symm, fun s hs => ?_⟩
  exact (coactAlong_eq_iff _ _).mp fun M =>
    (hs M).symm.trans (coactAlong_naturalFamilyEquiv_symm ⟨η, hη⟩ M).symm

/-! ### Endomorphisms of the forgetful functor -/

variable (k C) in
/-- The forgetful functor from the finite-dimensional comodules to vector spaces. -/
noncomputable abbrev fibreFunctor : FGComoduleCat.{u, v, v} k C ⥤ SemimoduleCat.{v} k :=
  forget₂ (FGComoduleCat.{u, v, v} k C) (SemimoduleCat.{v} k)

/-- The endomorphism `m ↦ ∑ r(m₁) m₀` of the forgetful functor defined by a linear form `r` on
`C`. -/
noncomputable def fibreEndomorphism (r : WithConv (C →ₗ[k] k)) : End (fibreFunctor k C) :=
  .of
    { app M := SemimoduleCat.ofHom (convolutionAction (M := M) r)
      naturality _ _ f := SemimoduleCat.hom_ext <| LinearMap.ext fun m =>
        (Hom.map_convolutionAction f.hom r m).symm }

/-- An endomorphism of the forgetful functor as a natural family with values in `k`. -/
noncomputable def familyOfEndomorphism (η : End (fibreFunctor k C)) : NaturalFamily k C k :=
  ⟨fun M => (TensorProduct.rid k M).symm.toLinearMap ∘ₗ (η.asHom.app M).hom, fun M N f m => by
    have h := LinearMap.congr_fun (congrArg SemimoduleCat.Hom.hom (η.asHom.naturality f)) m
    change (TensorProduct.rid k N).symm ((η.asHom.app N).hom (f.hom.toLinearMap m)) = _
    refine (congrArg (TensorProduct.rid k N).symm h).trans ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_symm_apply,
      LinearMap.rTensor_tmul]
    rfl⟩

/-- **Endomorphisms of the forgetful functor.** The monoid of natural endomorphisms of the
forgetful functor from the finite-dimensional comodules over `C` to vector spaces is the convolution
algebra of linear forms on `C`, by `m ↦ ∑ r(m₁) m₀`. -/
noncomputable def endForgetMulEquiv : WithConv (C →ₗ[k] k) ≃* End (fibreFunctor k C) where
  toFun := fibreEndomorphism
  invFun η := WithConv.toConv (naturalFamilyEquiv.symm (familyOfEndomorphism η))
  left_inv r := by
    refine WithConv.ext (naturalFamilyEquiv.symm_apply_eq.mpr (Subtype.ext <| funext fun M =>
      LinearMap.ext fun m => ?_))
    exact (congrArg (TensorProduct.rid k M).symm (convolutionAction_eq_rid M r m)).trans
      (LinearEquiv.symm_apply_apply _ _)
  right_inv η := by
    refine congrArg End.of (NatTrans.ext <| funext fun M => SemimoduleCat.hom_ext <|
      LinearMap.ext fun m => ?_)
    refine (convolutionAction_eq_rid M _ m).trans ?_
    rw [WithConv.ofConv_toConv, coactAlong_naturalFamilyEquiv_symm]
    exact LinearEquiv.apply_symm_apply _ _
  map_mul' r s := congrArg End.of (NatTrans.ext <| funext fun M => SemimoduleCat.hom_ext <|
    map_mul (convolutionAction (M := M)) r s)

theorem endForgetMulEquiv_app (r : WithConv (C →ₗ[k] k)) (M : FGComoduleCat.{u, v, v} k C) :
    ((endForgetMulEquiv r).asHom.app M).hom = convolutionAction (M := M) r := rfl

end LeanPool.ComoduleReconstruction
