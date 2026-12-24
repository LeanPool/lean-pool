/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Contracting coactions with linear maps, and external tensor products

Let `C` be a coalgebra over a commutative semiring `R` and `M` a right `C`-comodule. A linear map
`s : C → V` turns the coaction of `M` into the linear map `m ↦ ∑ m₀ ⊗ s(m₁)` from `M` to `M ⊗ V`
(`coactAlong`). For `V = R` this is the action of an element of the dual algebra, for `s` a
coalgebra map it is the corestricted coaction.

The external tensor product of a `C`-comodule `M` and a `D`-comodule `N` is the `C ⊗ D`-comodule
`M ⊗ N` with coaction `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ (m₁ ⊗ n₁)` (`externalTensor`). Its matrix
coefficients are the tensors of matrix coefficients (`matrixCoefficient_external`).

Comodules, their morphisms and their matrix coefficients are those of Tau Ceti.
-/

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Comodule

namespace LeanPool.ComoduleReconstruction

section CoactAlong

variable {R C V W : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
variable (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The map `m ↦ ∑ m₀ ⊗ s(m₁)` obtained by applying a linear map `s : C → V` to the coalgebra
factor of a coaction. -/
def coactAlong : (C →ₗ[R] V) →ₗ[R] M →ₗ[R] M ⊗[R] V where
  toFun s := s.lTensor M ∘ₗ coact (R := R) (C := C) (M := M)
  map_add' s t := by rw [LinearMap.lTensor_add, LinearMap.add_comp]
  map_smul' r s := by rw [LinearMap.lTensor_smul, LinearMap.smul_comp, RingHom.id_apply]

theorem coactAlong_apply (s : C →ₗ[R] V) (m : M) :
    coactAlong M s m = s.lTensor M (coact (R := R) (C := C) m) := rfl

/-- Contracting with the identity gives back the coaction. -/
@[simp]
theorem coactAlong_id : coactAlong M (LinearMap.id : C →ₗ[R] C) = coact := by
  ext m
  simp [coactAlong_apply]

/-- Contracting with the counit gives `m ↦ m ⊗ 1`. -/
@[simp]
theorem coactAlong_counit (m : M) :
    coactAlong M (Coalgebra.counit (R := R) (A := C)) m = m ⊗ₜ[R] (1 : R) :=
  lTensor_counit_coact m

/-- Applying a linear map to the coefficients composes it with the contraction. -/
theorem lTensor_coactAlong (t : V →ₗ[R] W) (s : C →ₗ[R] V) (m : M) :
    t.lTensor M (coactAlong M s m) = coactAlong M (t ∘ₗ s) m := by
  rw [coactAlong_apply, coactAlong_apply, LinearMap.lTensor_comp_apply]

/-- Two successive contractions, by `t` and then by `s`, are one contraction of the
comultiplication: `∑ m₀₀ ⊗ (s(m₀₁) ⊗ t(m₁)) = ∑ m₀ ⊗ (s ⊗ t)(Δ m₁)`. -/
theorem assoc_rTensor_coactAlong (s : C →ₗ[R] V) (t : C →ₗ[R] W) (m : M) :
    TensorProduct.assoc R M V W ((coactAlong M s).rTensor W (coactAlong M t m)) =
      coactAlong M (TensorProduct.map s t ∘ₗ Coalgebra.comul) m := by
  have h := LinearMap.assoc_rTensor_lTensor_comp s t (coact (R := R) (C := C) (M := M))
    (coact (R := R) (C := C) m)
  rw [coassoc_apply, ← LinearMap.lTensor_def, ← LinearMap.lTensor_comp_apply] at h
  exact h

variable {M}

/-- Contractions are natural in the comodule. -/
theorem coactAlong_naturality {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]
    (s : C →ₗ[R] V) (f : Hom R C M N) (m : M) :
    coactAlong N s (f.toLinearMap m) = f.toLinearMap.rTensor V (coactAlong M s m) := by
  rw [coactAlong_apply, coactAlong_apply, ← LinearMap.lTensor_rTensor_comm,
    LinearMap.rTensor_def, Hom.map_coact_apply]
  rfl

/-- Evaluating a contraction against a functional `φ` gives the value of `s` on a matrix
coefficient. -/
theorem lid_rTensor_coactAlong (s : C →ₗ[R] V) (φ : M →ₗ[R] R) (m : M) :
    TensorProduct.lid R V (φ.rTensor V (coactAlong M s m)) =
      s (matrixCoefficient (R := R) (C := C) φ m) := by
  rw [coactAlong_apply, matrixCoefficient_def]
  induction coact (R := R) (C := C) m with
  | tmul x c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end CoactAlong

section External

variable {R C D : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable (M N : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R D N]

variable (R C D) in
/-- The external coaction `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ (m₁ ⊗ n₁)`. -/
def externalCoact : M ⊗[R] N →ₗ[R] (M ⊗[R] N) ⊗[R] (C ⊗[R] D) :=
  (TensorProduct.tensorTensorTensorComm R M C N D).toLinearMap ∘ₗ
    TensorProduct.map (coact (R := R) (C := C)) (coact (R := R) (C := D))

theorem externalCoact_tmul (m : M) (n : N) :
    externalCoact R C D M N (m ⊗ₜ n) = TensorProduct.tensorTensorTensorComm R M C N D
      (coact (R := R) (C := C) m ⊗ₜ coact (R := R) (C := D) n) := rfl

omit [Coalgebra R C] [Coalgebra R D] [Comodule R C M] [Comodule R D N] in
variable {M N} in
/-- Two maps applied to the coalgebra factors before or after the middle exchange. -/
theorem lTensor_map_tensorTensorTensorComm {V W : Type*} [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (s : C →ₗ[R] V) (t : D →ₗ[R] W)
    (p : M ⊗[R] C) (q : N ⊗[R] D) :
    (TensorProduct.map s t).lTensor (M ⊗[R] N)
        (TensorProduct.tensorTensorTensorComm R M C N D (p ⊗ₜ q)) =
      TensorProduct.tensorTensorTensorComm R M V N W (s.lTensor M p ⊗ₜ t.lTensor N q) := by
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_def,
    TensorProduct.map_id, LinearEquiv.coe_toLinearMap] using
    (LinearMap.congr_fun (TensorProduct.tensorTensorTensorComm_comp_map R
      (LinearMap.id : M →ₗ[R] M) s (LinearMap.id : N →ₗ[R] N) t) (p ⊗ₜ q)).symm

private theorem assoc_rTensor_externalCoact (p : M ⊗[R] C) (q : N ⊗[R] D) :
    TensorProduct.assoc R (M ⊗[R] N) (C ⊗[R] D) (C ⊗[R] D)
        ((externalCoact R C D M N).rTensor (C ⊗[R] D)
          (TensorProduct.tensorTensorTensorComm R M C N D (p ⊗ₜ q))) =
      (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap.lTensor (M ⊗[R] N)
        (TensorProduct.tensorTensorTensorComm R M (C ⊗[R] C) N (D ⊗[R] D)
          (TensorProduct.assoc R M C C ((coact (R := R) (C := C)).rTensor C p) ⊗ₜ
            TensorProduct.assoc R N D D ((coact (R := R) (C := D)).rTensor D q))) := by
  induction p with
  | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, hp, hp']
  | tmul m c =>
    induction q with
    | add q q' hq hq' => simp only [TensorProduct.tmul_add, map_add, hq, hq']
    | tmul n d =>
      simp only [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
        externalCoact_tmul]
      induction coact (R := R) (C := C) m with
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
      | tmul m' c' =>
        induction coact (R := R) (C := D) n with
        | add y y' hy hy' =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hy']
        | tmul n' d' => simp

variable (R C D) in
/-- The external tensor product of a `C`-comodule and a `D`-comodule, a comodule over `C ⊗ D`.
It is not an instance, since a tensor product can carry other coactions. -/
@[implicit_reducible]
def externalTensor : Comodule R (C ⊗[R] D) (M ⊗[R] N) where
  coact := externalCoact R C D M N
  coassoc := by
    refine TensorProduct.ext' fun m n => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [externalCoact_tmul, assoc_rTensor_externalCoact, coassoc_apply, coassoc_apply,
      ← lTensor_map_tensorTensorTensorComm, ← LinearMap.lTensor_comp_apply]
    rfl
  lTensor_counit_comp_coact := by
    refine TensorProduct.ext' fun m n => ?_
    have h : Coalgebra.counit (R := R) (A := C ⊗[R] D) =
        LinearMap.mul' R R ∘ₗ TensorProduct.map Coalgebra.counit Coalgebra.counit :=
      TensorProduct.ext' fun c d => by simp [mul_comm]
    rw [LinearMap.comp_apply, externalCoact_tmul, h, LinearMap.lTensor_comp_apply,
      lTensor_map_tensorTensorTensorComm, lTensor_counit_coact, lTensor_counit_coact]
    simp

attribute [local instance] externalTensor

theorem externalTensor_coact :
    coact (R := R) (C := C ⊗[R] D) (M := M ⊗[R] N) = externalCoact R C D M N := rfl

variable {M N}

/-- The product functional `φ ⊗ ψ` on `M ⊗ N`. -/
def tensorFunctional (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) : M ⊗[R] N →ₗ[R] R :=
  TensorProduct.dualDistrib R M N (φ ⊗ₜ ψ)

omit [Comodule R C M] [Comodule R D N] in
@[simp]
theorem tensorFunctional_tmul (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (m : M) (n : N) :
    tensorFunctional φ ψ (m ⊗ₜ n) = φ m * ψ n :=
  TensorProduct.dualDistrib_apply φ ψ m n

/-- The matrix coefficients of an external tensor product: `c_{φ ⊗ ψ, m ⊗ n} = c_{φ, m} ⊗ c_{ψ, n}`.
-/
theorem matrixCoefficient_external (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (m : M) (n : N) :
    matrixCoefficient (R := R) (C := C ⊗[R] D) (tensorFunctional φ ψ) (m ⊗ₜ[R] n) =
      matrixCoefficient (R := R) (C := C) φ m ⊗ₜ matrixCoefficient (R := R) (C := D) ψ n := by
  rw [matrixCoefficient_def, matrixCoefficient_def, matrixCoefficient_def, externalTensor_coact,
    externalCoact_tmul]
  induction coact (R := R) (C := C) m with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul m' c =>
    induction coact (R := R) (C := D) n with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul n' d => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- The external tensor product of two morphisms of comodules. -/
def externalMap {M' N' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R C M']
    [AddCommMonoid N'] [Module R N'] [Comodule R D N'] (f : Hom R C M M') (g : Hom R D N N') :
    Hom R (C ⊗[R] D) (M ⊗[R] N) (M' ⊗[R] N') where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  map_coact := by
    refine TensorProduct.ext' fun m n => ?_
    simp only [LinearMap.comp_apply, externalTensor_coact, TensorProduct.map_tmul,
      externalCoact_tmul]
    rw [Hom.coe_toLinearMap, Hom.coe_toLinearMap, ← Hom.map_coact_apply, ← Hom.map_coact_apply]
    induction coact (R := R) (C := C) m with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul m' c =>
      induction coact (R := R) (C := D) n with
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul n' d => simp

end External

end LeanPool.ComoduleReconstruction
