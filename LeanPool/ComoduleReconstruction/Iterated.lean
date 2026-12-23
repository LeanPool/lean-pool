/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.TwoVariables

/-!
# Exchanging and nesting external tensor products

Rules to transport the contractions `externalCoactAlong` through the symmetry
`M ⊗ N ≃ N ⊗ M` and the associator `(M ⊗ N) ⊗ P ≃ M ⊗ (N ⊗ P)`, when one of the two factors is
itself a tensor product whose coaction is `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ μ(m₁ ⊗ n₁)` for a linear map `μ`.
-/

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Comodule

namespace LeanPool.ComoduleReconstruction

attribute [local instance] externalTensor

variable {R C D E B V : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid E] [Module R E] [Coalgebra R E]
variable [AddCommMonoid B] [Module R B] [Coalgebra R B]
variable [AddCommMonoid V] [Module R V]
variable (M N P : Type*) [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

/-- Exchanging the two comodules exchanges the two coalgebra arguments. -/
theorem externalCoactAlong_comm [Comodule R C M] [Comodule R D N] (s : D ⊗[R] C →ₗ[R] V)
    (t : M ⊗[R] N) :
    externalCoactAlong N M s (TensorProduct.comm R M N t) =
      (TensorProduct.comm R M N).toLinearMap.rTensor V
        (externalCoactAlong M N (s ∘ₗ (TensorProduct.comm R C D).toLinearMap) t) := by
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m n =>
    rw [TensorProduct.comm_tmul, externalCoactAlong_tmul, externalCoactAlong_tmul]
    induction coact (R := R) (C := C) m with
    | add x x' hx hx' =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hx']
    | tmul m' c =>
      induction coact (R := R) (C := D) n with
      | add y y' hy hy' =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy']
      | tmul n' d => simp

/-- Contraction on `M ⊗ (N ⊗ P)` when the coaction of `N ⊗ P` is given by a linear map `μ`. -/
theorem externalCoactAlong_nested_right [Comodule R C M] [Comodule R D N] [Comodule R E P]
    [Comodule R B (N ⊗[R] P)] (μ : D ⊗[R] E →ₗ[R] B)
    (h : coact (R := R) (C := B) (M := N ⊗[R] P) = externalCoactAlong N P μ)
    (s : C ⊗[R] B →ₗ[R] V) :
    externalCoactAlong M (N ⊗[R] P) s =
      externalCoactAlong (D := D ⊗[R] E) M (N ⊗[R] P) (s ∘ₗ μ.lTensor C) := by
  refine TensorProduct.ext' fun m w => ?_
  rw [externalCoactAlong_tmul, externalCoactAlong_tmul, h, LinearMap.lTensor_comp_apply,
    LinearMap.lTensor_def C, lTensor_map_tensorTensorTensorComm, LinearMap.lTensor_id_apply]
  rfl

/-- Contraction on `(M ⊗ N) ⊗ P` when the coaction of `M ⊗ N` is given by a linear map `μ`,
carried to `M ⊗ (N ⊗ P)`. -/
theorem externalCoactAlong_nested_left [Comodule R C M] [Comodule R D N] [Comodule R E P]
    [Comodule R B (M ⊗[R] N)] (μ : C ⊗[R] D →ₗ[R] B)
    (h : coact (R := R) (C := B) (M := M ⊗[R] N) = externalCoactAlong M N μ)
    (s : B ⊗[R] E →ₗ[R] V) (t : (M ⊗[R] N) ⊗[R] P) :
    (TensorProduct.assoc R M N P).toLinearMap.rTensor V (externalCoactAlong (M ⊗[R] N) P s t) =
      externalCoactAlong (D := D ⊗[R] E) M (N ⊗[R] P)
        (s ∘ₗ μ.rTensor E ∘ₗ (TensorProduct.assoc R C D E).symm.toLinearMap)
        (TensorProduct.assoc R M N P t) := by
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul w p =>
    induction w with
    | add w w' hw hw' => simp only [TensorProduct.add_tmul, map_add, hw, hw']
    | tmul m n =>
      rw [TensorProduct.assoc_tmul, externalCoactAlong_tmul, externalCoactAlong_tmul, h,
        externalCoactAlong_tmul, externalTensor_coact, externalCoact_tmul]
      induction coact (R := R) (C := C) m with
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
      | tmul m' c =>
        induction coact (R := R) (C := D) n with
        | add y y' hy hy' =>
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy']
        | tmul n' d =>
          induction coact (R := R) (C := E) p with
          | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
          | tmul p' e => simp

end LeanPool.ComoduleReconstruction
