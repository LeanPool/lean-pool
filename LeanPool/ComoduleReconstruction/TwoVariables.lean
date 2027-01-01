/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.NaturalFamily

/-!
# Natural maps `M ⊗ N → (M ⊗ N) ⊗ V` on pairs of comodules

Let `C` and `D` be coalgebras over a field `k` and `V` a vector space. A linear map
`s : C ⊗ D → V` gives, for a finite-dimensional `C`-comodule `M` and a finite-dimensional
`D`-comodule `N`, the map `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ s(m₁ ⊗ n₁)`. We prove that every family of linear
maps `M ⊗ N → (M ⊗ N) ⊗ V` natural in `M` and `N` is of this form for a unique `s`
(`naturalFamilyEquiv₂`). The proof applies the case of one variable twice: for fixed `N` a family
defines a linear map `N → Hom(C, V)`, and these glue over the finite-dimensional subcomodules of
`D`.

For three coalgebras we only need that `s : C ⊗ (D ⊗ E) → V` is determined by the maps it defines
on the triple tensor products (`externalCoactAlong_eq_iff₃`).
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory TauCeti TauCeti.Comodule

namespace LeanPool.ComoduleReconstruction

universe u v w x y

attribute [local instance] externalTensor

section Along

variable {R C D V : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D] [AddCommMonoid V] [Module R V]
variable (M N : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R D N]

/-- The map `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ s(m₁ ⊗ n₁)` of a linear map `s : C ⊗ D → V`. -/
noncomputable def externalCoactAlong :
    (C ⊗[R] D →ₗ[R] V) →ₗ[R] M ⊗[R] N →ₗ[R] (M ⊗[R] N) ⊗[R] V :=
  coactAlong (C := C ⊗[R] D) (M ⊗[R] N)

theorem externalCoactAlong_tmul (s : C ⊗[R] D →ₗ[R] V) (m : M) (n : N) :
    externalCoactAlong M N s (m ⊗ₜ n) =
      s.lTensor (M ⊗[R] N) (TensorProduct.tensorTensorTensorComm R M C N D
        (coact (R := R) (C := C) m ⊗ₜ coact (R := R) (C := D) n)) := rfl

/-- Evaluating against `φ ⊗ ψ` gives the value of `s` on the tensor of the two matrix
coefficients. -/
theorem lid_rTensor_externalCoactAlong (s : C ⊗[R] D →ₗ[R] V) (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R)
    (m : M) (n : N) :
    TensorProduct.lid R V ((tensorFunctional φ ψ).rTensor V
        (externalCoactAlong M N s (m ⊗ₜ n))) =
      s (matrixCoefficient (R := R) (C := C) φ m ⊗ₜ
        matrixCoefficient (R := R) (C := D) ψ n) := by
  rw [← matrixCoefficient_external]
  exact lid_rTensor_coactAlong s (tensorFunctional φ ψ) (m ⊗ₜ[R] n)

end Along

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {D : Type w} [AddCommGroup D] [Module k D] [Coalgebra k D]
variable {V : Type x} [AddCommGroup V] [Module k V]

/-- Two elements of `(M ⊗ N) ⊗ V` agree if all the product functionals `φ ⊗ ψ` give them the same
value in `V`. -/
theorem tensor_ext_tensorFunctional {M N : Type*} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] {x y : (M ⊗[k] N) ⊗[k] V}
    (h : ∀ (φ : M →ₗ[k] k) (ψ : N →ₗ[k] k),
      TensorProduct.lid k V ((tensorFunctional φ ψ).rTensor V x) =
        TensorProduct.lid k V ((tensorFunctional φ ψ).rTensor V y)) : x = y := by
  have key : ∀ (φ : M →ₗ[k] k) (ψ : N →ₗ[k] k) (z : (M ⊗[k] N) ⊗[k] V),
      TensorProduct.lid k V (ψ.rTensor V (TensorProduct.lid k (N ⊗[k] V)
        (φ.rTensor (N ⊗[k] V) (TensorProduct.assoc k M N V z)))) =
      TensorProduct.lid k V ((tensorFunctional φ ψ).rTensor V z) := fun φ ψ z => by
    induction z with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul t v =>
      induction t with
      | add t t' ht ht' => simp only [TensorProduct.add_tmul, map_add, ht, ht']
      | tmul m n => simp [mul_smul]
  apply (TensorProduct.assoc k M N V).injective
  refine tensor_ext_functional (M := M) (W := N ⊗[k] V) fun φ =>
    tensor_ext_functional (M := N) (W := V) fun ψ => ?_
  rw [key, key, h]

variable (k C D V) in
/-- The families of linear maps `η_{M,N} : M ⊗ N → (M ⊗ N) ⊗ V`, natural in the finite-dimensional
`C`-comodule `M` and the finite-dimensional `D`-comodule `N`. -/
def NaturalFamily₂ : Submodule k (∀ (M : FGComoduleCat.{u, v, v} k C)
    (N : FGComoduleCat.{u, w, w} k D), M ⊗[k] N →ₗ[k] (M ⊗[k] N) ⊗[k] V) where
  carrier := {η | ∀ ⦃M M' : FGComoduleCat.{u, v, v} k C⦄ ⦃N N' : FGComoduleCat.{u, w, w} k D⦄
    (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N),
      η M' N' (f.hom.toLinearMap m ⊗ₜ g.hom.toLinearMap n) =
        (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap).rTensor V (η M N (m ⊗ₜ n))}
  add_mem' {η θ} hη hθ M M' N N' f g m n := by
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, hη f g m n, hθ f g m n]
  zero_mem' M M' N N' f g m n := by simp
  smul_mem' c η hη M M' N N' f g m n := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, hη f g m n]

variable (k C D V) in
/-- The natural family `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ s(m₁ ⊗ n₁)` of a linear map `s : C ⊗ D → V`. -/
noncomputable def familyOfLinear₂ : (C ⊗[k] D →ₗ[k] V) →ₗ[k] NaturalFamily₂ k C D V where
  toFun s := ⟨fun M N => externalCoactAlong M N s, fun _ _ _ _ f g m n =>
    coactAlong_naturality s (externalMap f.hom g.hom) (m ⊗ₜ[k] n)⟩
  map_add' s t := Subtype.ext (funext fun M => funext fun N =>
    map_add (externalCoactAlong M N) s t)
  map_smul' r s := Subtype.ext (funext fun M => funext fun N =>
    map_smul (externalCoactAlong M N) r s)

/-- The map `(M ⊗ N) ⊗ V → M ⊗ V` that evaluates a functional `ψ` on the factor `N`. -/
noncomputable def evalSecond (M : Type*) [AddCommMonoid M] [Module k M] {N : Type*}
    [AddCommMonoid N] [Module k N] (ψ : N →ₗ[k] k) : (M ⊗[k] N) ⊗[k] V →ₗ[k] M ⊗[k] V :=
  ((TensorProduct.rid k M).toLinearMap ∘ₗ ψ.lTensor M).rTensor V

theorem lid_rTensor_evalSecond {M N : Type*} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] (φ : M →ₗ[k] k) (ψ : N →ₗ[k] k) (z : (M ⊗[k] N) ⊗[k] V) :
    TensorProduct.lid k V (φ.rTensor V (evalSecond M ψ z)) =
      TensorProduct.lid k V ((tensorFunctional φ ψ).rTensor V z) := by
  rw [evalSecond, ← LinearMap.rTensor_comp_apply]
  congr 3
  exact TensorProduct.ext' fun m n => by simp [mul_comm]

/-- For a fixed comodule `N`, a functional `ψ` on `N` and a vector `n`, a natural family in two
variables gives the natural family `m ↦ (M ⊗ ψ ⊗ V)(η_{M,N}(m ⊗ n))` in one variable. -/
noncomputable def slice (η : NaturalFamily₂ k C D V) (N : FGComoduleCat.{u, w, w} k D)
    (ψ : N →ₗ[k] k) : N →ₗ[k] NaturalFamily k C V where
  toFun n := ⟨fun M => evalSecond M ψ ∘ₗ η.val M N ∘ₗ (TensorProduct.mk k M N).flip n,
    fun M M' f m => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      have h := η.property f (𝟙 N) m n
      refine (congrArg (evalSecond M' ψ) h).trans ?_
      rw [evalSecond, evalSecond, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
      congr 2
      exact TensorProduct.ext' fun m n => by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
          LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, map_smul]
        rfl⟩
  map_add' n n' := Subtype.ext <| funext fun M => LinearMap.ext fun m => by
    simp
  map_smul' c n := Subtype.ext <| funext fun M => LinearMap.ext fun m => by
    simp

theorem slice_apply (η : NaturalFamily₂ k C D V) (N : FGComoduleCat.{u, w, w} k D)
    (ψ : N →ₗ[k] k) (n : N) (M : FGComoduleCat.{u, v, v} k C) (m : M) :
    (slice η N ψ n).val M m = evalSecond M ψ (η.val M N (m ⊗ₜ n)) := rfl

/-- Slices are natural in the second comodule. -/
theorem slice_naturality (η : NaturalFamily₂ k C D V) {N N' : FGComoduleCat.{u, w, w} k D}
    (g : N ⟶ N') (ψ : N' →ₗ[k] k) (n : N) :
    slice η N' ψ (g.hom.toLinearMap n) = slice η N (ψ ∘ₗ g.hom.toLinearMap) n := by
  refine Subtype.ext <| funext fun M => LinearMap.ext fun m => ?_
  rw [slice_apply, slice_apply]
  refine (congrArg (evalSecond M ψ) (η.property (𝟙 M) g m n)).trans ?_
  rw [evalSecond, evalSecond, ← LinearMap.rTensor_comp_apply]
  congr 2
  exact TensorProduct.ext' fun m n => rfl

/-- The linear map `N → Hom(C, V)` of a natural family on a finite-dimensional subcomodule `N` of
`D`. -/
noncomputable def localValue₂ (η : NaturalFamily₂ k C D V) (N : FiniteRegular k D) :
    N.val →ₗ[k] C →ₗ[k] V :=
  naturalFamilyEquiv.symm.toLinearMap ∘ₗ slice η (regularObject N) (regularCounit N)

theorem localValue₂_inclusion (η : NaturalFamily₂ k C D V) (N Q : FiniteRegular k D)
    (h : N.val ≤ Q.val) : localValue₂ η N = localValue₂ η Q ∘ₗ Submodule.inclusion h := by
  refine LinearMap.ext fun n => congrArg naturalFamilyEquiv.symm ?_
  have hs := slice_naturality η (regularInclusion h) (regularCounit Q) n
  rw [regularInclusion_toLinearMap] at hs
  exact hs.symm

/-- The linear map `C ⊗ D → V` of a natural family in two variables. -/
noncomputable def linearOfFamily₂ (η : NaturalFamily₂ k C D V) : C ⊗[k] D →ₗ[k] V :=
  TensorProduct.lift
    (Subcomodule.finiteSubcomoduleLift (localValue₂ η) (localValue₂_inclusion η)).flip

/-- The linear map of a natural family in two variables is determined by its values on tensors of
matrix coefficients. -/
theorem linearOfFamily₂_matrixCoefficient (η : NaturalFamily₂ k C D V)
    (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D)
    (φ : M →ₗ[k] k) (ψ : N →ₗ[k] k) (m : M) (n : N) :
    linearOfFamily₂ η (matrixCoefficient (R := k) (C := C) φ m ⊗ₜ
        matrixCoefficient (R := k) (C := D) ψ n) =
      TensorProduct.lid k V ((tensorFunctional φ ψ).rTensor V (η.val M N (m ⊗ₜ n))) := by
  obtain ⟨Q, g, hg, hψ⟩ := exists_regular_hom N ψ
  rw [← hg n, linearOfFamily₂, TensorProduct.lift.tmul, LinearMap.flip_apply]
  have h1 := Subcomodule.finiteSubcomoduleLift_apply (localValue₂ η) (localValue₂_inclusion η) Q
    (g.hom.toLinearMap n)
  refine (congrArg (fun s : C →ₗ[k] V => s (matrixCoefficient (R := k) (C := C) φ m)) h1).trans ?_
  refine (linearOfFamily_matrixCoefficient
    (slice η (regularObject Q) (regularCounit Q) (g.hom.toLinearMap n)) M φ m).trans ?_
  rw [slice_naturality, slice_apply, lid_rTensor_evalSecond]
  exact congrArg (fun χ : N →ₗ[k] k => TensorProduct.lid k V
    ((tensorFunctional φ χ).rTensor V (η.val M N (m ⊗ₜ n)))) hψ

/-- **Reconstruction in two variables.** The natural families `M ⊗ N → (M ⊗ N) ⊗ V` on the
finite-dimensional comodules of two coalgebras `C` and `D` are the linear maps `s : C ⊗ D → V`, by
`m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ s(m₁ ⊗ n₁)`. -/
noncomputable def naturalFamilyEquiv₂ : (C ⊗[k] D →ₗ[k] V) ≃ₗ[k] NaturalFamily₂ k C D V where
  __ := familyOfLinear₂ k C D V
  invFun := linearOfFamily₂
  left_inv s := TensorProduct.ext' fun c d => by
    obtain ⟨M, φ, m, rfl⟩ := exists_matrixCoefficient_eq (k := k) c
    obtain ⟨N, ψ, n, rfl⟩ := exists_matrixCoefficient_eq (k := k) d
    exact (linearOfFamily₂_matrixCoefficient _ M N φ ψ m n).trans
      (lid_rTensor_externalCoactAlong M N s φ ψ m n)
  right_inv η := Subtype.ext <| funext fun M => funext fun N => TensorProduct.ext' fun m n =>
    tensor_ext_tensorFunctional fun φ ψ =>
      (lid_rTensor_externalCoactAlong M N _ φ ψ m n).trans
        (linearOfFamily₂_matrixCoefficient η M N φ ψ m n)

@[simp]
theorem naturalFamilyEquiv₂_coe (s : C ⊗[k] D →ₗ[k] V) (M : FGComoduleCat.{u, v, v} k C)
    (N : FGComoduleCat.{u, w, w} k D) :
    (naturalFamilyEquiv₂ s : ∀ (M : FGComoduleCat.{u, v, v} k C)
      (N : FGComoduleCat.{u, w, w} k D), M ⊗[k] N →ₗ[k] (M ⊗[k] N) ⊗[k] V) M N =
      externalCoactAlong M N s := rfl

/-- The components of a natural family are the contractions with its linear map. -/
theorem externalCoactAlong_naturalFamilyEquiv₂_symm (η : NaturalFamily₂ k C D V)
    (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D) :
    externalCoactAlong M N (naturalFamilyEquiv₂.symm η) = η.val M N :=
  congrArg (fun θ : NaturalFamily₂ k C D V => θ.val M N) (naturalFamilyEquiv₂.apply_symm_apply η)

/-- A linear map on `C ⊗ D` is determined by its contractions with the external tensor
products. -/
theorem externalCoactAlong_eq_iff (s t : C ⊗[k] D →ₗ[k] V) :
    (∀ (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D),
      externalCoactAlong M N s = externalCoactAlong M N t) ↔ s = t :=
  ⟨fun h => naturalFamilyEquiv₂.injective (Subtype.ext (funext fun M => funext fun N => h M N)),
    fun h _ _ => h ▸ rfl⟩

/-- A linear map on `C ⊗ (D ⊗ E)` is determined by its contractions with the external tensor
products of three comodules. -/
theorem externalCoactAlong_eq_iff₃ {E : Type y} [AddCommGroup E] [Module k E] [Coalgebra k E]
    (s t : C ⊗[k] (D ⊗[k] E) →ₗ[k] V) :
    (∀ (M : FGComoduleCat.{u, v, v} k C) (N : FGComoduleCat.{u, w, w} k D)
      (P : FGComoduleCat.{u, y, y} k E),
      externalCoactAlong M (N ⊗[k] P) s = externalCoactAlong M (N ⊗[k] P) t) ↔ s = t := by
  refine ⟨fun h => TensorProduct.ext_threefold' fun c d e => ?_, fun h _ _ _ => h ▸ rfl⟩
  obtain ⟨M, φ, m, rfl⟩ := exists_matrixCoefficient_eq (k := k) c
  obtain ⟨N, ψ, n, rfl⟩ := exists_matrixCoefficient_eq (k := k) d
  obtain ⟨P, χ, p, rfl⟩ := exists_matrixCoefficient_eq (k := k) e
  rw [← matrixCoefficient_external, ← lid_rTensor_externalCoactAlong,
    ← lid_rTensor_externalCoactAlong, h]

end LeanPool.ComoduleReconstruction
