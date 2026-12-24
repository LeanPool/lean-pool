/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.TwistedFlip
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The hexagons for flips twisted by a bilinear form

Let `H` be a bialgebra over a field and `r` a form on `H ⊗ H`. On the triple tensor products
`M ⊗ (N ⊗ P)` of comodules we compute the operators of the flips twisted by `r` in terms of the
forms `r₁₂`, `r₁₃` and `r₂₃` on `H ⊗ (H ⊗ H)`. The hexagon for `ψ_{M, N ⊗ P}` is then the identity
`r(a ⊗ bc) = ∑ r(a₁ ⊗ c) r(a₂ ⊗ b)` and the hexagon for `ψ_{M ⊗ N, P}` is
`r(ab ⊗ c) = ∑ r(a ⊗ c₁) r(b ⊗ c₂)`, written `r (id ⊗ μ) = r₁₃ * r₁₂` and
`r (μ ⊗ id) = r₁₃ * r₂₃` in the convolution algebra.
-/

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Comodule WithConv

namespace LeanPool.ComoduleReconstruction

universe u v

attribute [local instance] externalTensor

section Legs

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The form `r₁₂ : a ⊗ (b ⊗ c) ↦ r(a ⊗ b) ε(c)`. -/
noncomputable def leg₁₂ :
    WithConv (C ⊗[R] C →ₗ[R] R) →ₐ[R] WithConv (C ⊗[R] (C ⊗[R] C) →ₗ[R] R) :=
  (Coalgebra.TensorProduct.map (CoalgHom.id R C)
    ((Coalgebra.TensorProduct.rid R R C).toCoalgHom.comp
      (Coalgebra.TensorProduct.map (CoalgHom.id R C) (Coalgebra.counitCoalgHom R C)))).convPrecomp

/-- The form `r₁₃ : a ⊗ (b ⊗ c) ↦ ε(b) r(a ⊗ c)`. -/
noncomputable def leg₁₃ :
    WithConv (C ⊗[R] C →ₗ[R] R) →ₐ[R] WithConv (C ⊗[R] (C ⊗[R] C) →ₗ[R] R) :=
  (Coalgebra.TensorProduct.map (CoalgHom.id R C)
    ((Coalgebra.TensorProduct.lid R C).toCoalgHom.comp
      (Coalgebra.TensorProduct.map (Coalgebra.counitCoalgHom R C) (CoalgHom.id R C)))).convPrecomp

/-- The form `r₂₃ : a ⊗ (b ⊗ c) ↦ ε(a) r(b ⊗ c)`. -/
noncomputable def leg₂₃ :
    WithConv (C ⊗[R] C →ₗ[R] R) →ₐ[R] WithConv (C ⊗[R] (C ⊗[R] C) →ₗ[R] R) :=
  ((Coalgebra.TensorProduct.lid R (C ⊗[R] C)).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (Coalgebra.counitCoalgHom R C)
      (CoalgHom.id R (C ⊗[R] C)))).convPrecomp

@[simp]
theorem leg₁₂_tmul (r : WithConv (C ⊗[R] C →ₗ[R] R)) (a b c : C) :
    leg₁₂ r (a ⊗ₜ (b ⊗ₜ c)) = r (a ⊗ₜ b) * Coalgebra.counit (R := R) c := by
  simp [leg₁₂, TensorProduct.tmul_smul, mul_comm]

@[simp]
theorem leg₁₃_tmul (r : WithConv (C ⊗[R] C →ₗ[R] R)) (a b c : C) :
    leg₁₃ r (a ⊗ₜ (b ⊗ₜ c)) = Coalgebra.counit (R := R) b * r (a ⊗ₜ c) := by
  simp [leg₁₃, TensorProduct.tmul_smul]

@[simp]
theorem leg₂₃_tmul (r : WithConv (C ⊗[R] C →ₗ[R] R)) (a b c : C) :
    leg₂₃ r (a ⊗ₜ (b ⊗ₜ c)) = Coalgebra.counit (R := R) a * r (b ⊗ₜ c) := by
  simp [leg₂₃]

variable (M N P : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R C N]
variable [AddCommMonoid P] [Module R P] [Comodule R C P]

/-- The operator on `M ⊗ (N ⊗ P)` of a form on `C ⊗ (C ⊗ C)`. -/
noncomputable abbrev tripleAction :
    WithConv (C ⊗[R] (C ⊗[R] C) →ₗ[R] R) →ₐ[R] Module.End R (M ⊗[R] (N ⊗[R] P)) :=
  pairAction (C := C) (D := C ⊗[R] C) M (N ⊗[R] P)

theorem tripleAction_tmul (T : WithConv (C ⊗[R] (C ⊗[R] C) →ₗ[R] R)) (m : M) (n : N) (p : P) :
    tripleAction M N P T (m ⊗ₜ (n ⊗ₜ p)) = TensorProduct.rid R (M ⊗[R] (N ⊗[R] P))
      (T.ofConv.lTensor _ (TensorProduct.tensorTensorTensorComm R M C (N ⊗[R] P) (C ⊗[R] C)
        (coact m ⊗ₜ TensorProduct.tensorTensorTensorComm R N C P C (coact n ⊗ₜ coact p)))) :=
  pairAction_eq_rid _ _ _ _

theorem pairAction_tmul (r : WithConv (C ⊗[R] C →ₗ[R] R)) (m : M) (n : N) :
    pairAction M N r (m ⊗ₜ n) = TensorProduct.rid R (M ⊗[R] N)
      (r.ofConv.lTensor _ (TensorProduct.tensorTensorTensorComm R M C N C
        (coact m ⊗ₜ coact n))) :=
  pairAction_eq_rid _ _ _ _

/-- The operator of `r` on `M ⊗ N`, extended to the triple product, is the operator of `r₁₂`. -/
theorem assoc_rTensor_pairAction (r : WithConv (C ⊗[R] C →ₗ[R] R)) (t : (M ⊗[R] N) ⊗[R] P) :
    TensorProduct.assoc R M N P ((pairAction M N r).rTensor P t) =
      tripleAction M N P (leg₁₂ r) (TensorProduct.assoc R M N P t) := by
  have key : ∀ (x : M ⊗[R] C) (y : N ⊗[R] C) (z : P ⊗[R] C),
      TensorProduct.assoc R M N P (TensorProduct.rid R (M ⊗[R] N) (r.ofConv.lTensor _
        (TensorProduct.tensorTensorTensorComm R M C N C (x ⊗ₜ y))) ⊗ₜ
          TensorProduct.rid R P (Coalgebra.counit.lTensor P z)) =
      TensorProduct.rid R (M ⊗[R] (N ⊗[R] P)) ((leg₁₂ r).ofConv.lTensor _
        (TensorProduct.tensorTensorTensorComm R M C (N ⊗[R] P) (C ⊗[R] C)
          (x ⊗ₜ TensorProduct.tensorTensorTensorComm R N C P C (y ⊗ₜ z)))) := by
    intro x y z
    induction x with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul m a =>
      induction y with
      | add y y' hy hy' =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy']
      | tmul n b =>
        induction z with
        | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
        | tmul p c =>
          simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul w p =>
    induction w with
    | add w w' hw hw' => simp only [TensorProduct.add_tmul, map_add, hw, hw']
    | tmul m n =>
      rw [LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, tripleAction_tmul, pairAction_tmul,
        ← key, rid_lTensor_counit_coact]

/-- The operator of `r` on `N ⊗ P`, extended to the triple product, is the operator of `r₂₃`. -/
theorem lTensor_pairAction (r : WithConv (C ⊗[R] C →ₗ[R] R)) (t : M ⊗[R] (N ⊗[R] P)) :
    (pairAction N P r).lTensor M t = tripleAction M N P (leg₂₃ r) t := by
  have key : ∀ (x : M ⊗[R] C) (y : N ⊗[R] C) (z : P ⊗[R] C),
      TensorProduct.rid R M (Coalgebra.counit.lTensor M x) ⊗ₜ[R]
        TensorProduct.rid R (N ⊗[R] P) (r.ofConv.lTensor _
          (TensorProduct.tensorTensorTensorComm R N C P C (y ⊗ₜ z))) =
      TensorProduct.rid R (M ⊗[R] (N ⊗[R] P)) ((leg₂₃ r).ofConv.lTensor _
        (TensorProduct.tensorTensorTensorComm R M C (N ⊗[R] P) (C ⊗[R] C)
          (x ⊗ₜ TensorProduct.tensorTensorTensorComm R N C P C (y ⊗ₜ z)))) := by
    intro x y z
    induction x with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul m a =>
      induction y with
      | add y y' hy hy' =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy']
      | tmul n b =>
        induction z with
        | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
        | tmul p c =>
          simp [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m w =>
    induction w with
    | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | tmul n p =>
      rw [LinearMap.lTensor_tmul, tripleAction_tmul, pairAction_tmul,
        ← key, rid_lTensor_counit_coact]

/-- The operator of `r` on `M ⊗ P`, extended to the triple product, is the operator of `r₁₃`. -/
theorem lTensor_pairAction_leftComm (r : WithConv (C ⊗[R] C →ₗ[R] R)) (t : M ⊗[R] (N ⊗[R] P)) :
    (pairAction M P r).lTensor N (TensorProduct.leftComm R M N P t) =
      TensorProduct.leftComm R M N P (tripleAction M N P (leg₁₃ r) t) := by
  have key : ∀ (x : M ⊗[R] C) (y : N ⊗[R] C) (z : P ⊗[R] C),
      TensorProduct.rid R N (Coalgebra.counit.lTensor N y) ⊗ₜ[R]
        TensorProduct.rid R (M ⊗[R] P) (r.ofConv.lTensor _
          (TensorProduct.tensorTensorTensorComm R M C P C (x ⊗ₜ z))) =
      TensorProduct.leftComm R M N P (TensorProduct.rid R (M ⊗[R] (N ⊗[R] P))
        ((leg₁₃ r).ofConv.lTensor _
          (TensorProduct.tensorTensorTensorComm R M C (N ⊗[R] P) (C ⊗[R] C)
            (x ⊗ₜ TensorProduct.tensorTensorTensorComm R N C P C (y ⊗ₜ z))))) := by
    intro x y z
    induction x with
    | add x x' hx hx' =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hx']
    | tmul m a =>
      induction y with
      | add y y' hy hy' =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy']
      | tmul n b =>
        induction z with
        | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
        | tmul p c =>
          simp [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m w =>
    induction w with
    | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | tmul n p =>
      rw [TensorProduct.leftComm_tmul, LinearMap.lTensor_tmul, tripleAction_tmul,
        pairAction_tmul, ← key, rid_lTensor_counit_coact]

end Legs

section MulForms
variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [Bialgebra k H]

/-- The form `r (id ⊗ μ) : a ⊗ (b ⊗ c) ↦ r(a ⊗ bc)`. -/
noncomputable def mulRight :
    WithConv (H ⊗[k] H →ₗ[k] k) →ₐ[k] WithConv (H ⊗[k] (H ⊗[k] H) →ₗ[k] k) :=
  (Coalgebra.TensorProduct.map (CoalgHom.id k H) (Bialgebra.mulCoalgHom k H)).convPrecomp

/-- The form `r (μ ⊗ id) : a ⊗ (b ⊗ c) ↦ r(ab ⊗ c)`. -/
noncomputable def mulLeft :
    WithConv (H ⊗[k] H →ₗ[k] k) →ₐ[k] WithConv (H ⊗[k] (H ⊗[k] H) →ₗ[k] k) :=
  ((Coalgebra.TensorProduct.map (Bialgebra.mulCoalgHom k H) (CoalgHom.id k H)).comp
    (Coalgebra.TensorProduct.assoc k k H H H).symm.toCoalgHom).convPrecomp

@[simp]
theorem mulRight_tmul (r : WithConv (H ⊗[k] H →ₗ[k] k)) (a b c : H) :
    mulRight r (a ⊗ₜ (b ⊗ₜ c)) = r (a ⊗ₜ (b * c)) := rfl

@[simp]
theorem mulLeft_tmul (r : WithConv (H ⊗[k] H →ₗ[k] k)) (a b c : H) :
    mulLeft r (a ⊗ₜ (b ⊗ₜ c)) = r ((a * b) ⊗ₜ c) := rfl

end MulForms

section Hexagon

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- A form on `H ⊗ (H ⊗ H)` is determined by its operators on the spaces `M ⊗ (N ⊗ P)`. -/
theorem tripleAction_eq_iff (S T : WithConv (H ⊗[k] (H ⊗[k] H) →ₗ[k] k)) :
    (∀ (M N P : FGComoduleCat.{u, v, v} k H) (t : M ⊗[k] (N ⊗[k] P)),
      tripleAction M N P S t = tripleAction M N P T t) ↔ S = T := by
  refine ⟨fun h => WithConv.ext ((externalCoactAlong_eq_iff₃ _ _).mp fun M N P => ?_),
    fun h _ _ _ _ => h ▸ rfl⟩
  refine LinearMap.ext fun t => (TensorProduct.rid k (M ⊗[k] (N ⊗[k] P))).injective ?_
  rw [← pairAction_eq_rid, ← pairAction_eq_rid]
  exact h M N P t

attribute [local instance] Comodule.tensor

variable (M N P : Type*) [AddCommMonoid M] [Module k M] [Comodule k H M]
variable [AddCommMonoid N] [Module k N] [Comodule k H N]
variable [AddCommMonoid P] [Module k P] [Comodule k H P]

theorem pairAction_tensor_right (r : WithConv (H ⊗[k] H →ₗ[k] k)) (t : M ⊗[k] (N ⊗[k] P)) :
    pairAction (D := H) M (N ⊗[k] P) r t = tripleAction M N P (mulRight r) t := by
  rw [pairAction_eq_rid, tripleAction, pairAction_eq_rid,
    externalCoactAlong_nested_right M N P (LinearMap.mul' k H)
      (tensorCoact_eq_externalCoactAlong N P)]
  rfl

theorem pairAction_tensor_left (r : WithConv (H ⊗[k] H →ₗ[k] k)) (t : M ⊗[k] (N ⊗[k] P)) :
    pairAction (C := H) (M ⊗[k] N) P r ((TensorProduct.assoc k M N P).symm t) =
      (TensorProduct.assoc k M N P).symm (tripleAction M N P (mulLeft r) t) := by
  obtain ⟨t, rfl⟩ := (TensorProduct.assoc k M N P).surjective t
  apply (TensorProduct.assoc k M N P).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, pairAction_eq_rid,
    tripleAction, pairAction_eq_rid]
  have h := externalCoactAlong_nested_left M N P (LinearMap.mul' k H)
    (tensorCoact_eq_externalCoactAlong M N) r.ofConv t
  refine Eq.trans ?_ (congrArg (TensorProduct.rid k (M ⊗[k] (N ⊗[k] P))) h)
  induction externalCoactAlong (M ⊗[k] N) P r.ofConv t with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul w c => simp

/-- The left side of the hexagon for `ψ_{M, N ⊗ P}`, in terms of a triple operator. -/
theorem assoc_twistedFlip_tensor_right (r : WithConv (H ⊗[k] H →ₗ[k] k))
    (t : M ⊗[k] (N ⊗[k] P)) :
    TensorProduct.assoc k N P M (twistedFlip (D := H) M (N ⊗[k] P) r t) =
      TensorProduct.assoc k N P M (TensorProduct.comm k M (N ⊗[k] P)
        (tripleAction M N P (mulRight r) t)) := by
  rw [twistedFlip_apply, pairAction_tensor_right]

/-- The right side of the hexagon for `ψ_{M, N ⊗ P}`, in terms of a triple operator. -/
theorem lTensor_twistedFlip_rTensor (r : WithConv (H ⊗[k] H →ₗ[k] k))
    (t : (M ⊗[k] N) ⊗[k] P) :
    (twistedFlip M P r).lTensor N (TensorProduct.assoc k N M P ((twistedFlip M N r).rTensor P t)) =
      TensorProduct.assoc k N P M (TensorProduct.comm k M (N ⊗[k] P)
        (tripleAction M N P (leg₁₃ r * leg₁₂ r) (TensorProduct.assoc k M N P t))) := by
  have h1 : ∀ y : (M ⊗[k] N) ⊗[k] P, TensorProduct.assoc k N M P
      ((TensorProduct.comm k M N).toLinearMap.rTensor P y) =
        TensorProduct.leftComm k M N P (TensorProduct.assoc k M N P y) := fun y =>
    LinearMap.congr_fun (f := (TensorProduct.assoc k N M P).toLinearMap ∘ₗ
      (TensorProduct.comm k M N).toLinearMap.rTensor P)
      (g := (TensorProduct.leftComm k M N P).toLinearMap ∘ₗ
        (TensorProduct.assoc k M N P).toLinearMap)
      (TensorProduct.ext_threefold fun m n p => by simp) y
  have h2 : ∀ y : M ⊗[k] (N ⊗[k] P), (TensorProduct.comm k M P).toLinearMap.lTensor N
      (TensorProduct.leftComm k M N P y) =
        TensorProduct.assoc k N P M (TensorProduct.comm k M (N ⊗[k] P) y) := fun y =>
    LinearMap.congr_fun (f := (TensorProduct.comm k M P).toLinearMap.lTensor N ∘ₗ
      (TensorProduct.leftComm k M N P).toLinearMap)
      (g := (TensorProduct.assoc k N P M).toLinearMap ∘ₗ
        (TensorProduct.comm k M (N ⊗[k] P)).toLinearMap)
      (TensorProduct.ext_threefold' fun m n p => by simp) y
  rw [twistedFlip, twistedFlip, LinearMap.rTensor_comp_apply, h1, assoc_rTensor_pairAction,
    LinearMap.lTensor_comp_apply, lTensor_pairAction_leftComm, h2, map_mul]
  rfl

/-- The left side of the hexagon for `ψ_{M ⊗ N, P}`, in terms of a triple operator. -/
theorem assoc_symm_twistedFlip_tensor_left (r : WithConv (H ⊗[k] H →ₗ[k] k))
    (t : M ⊗[k] (N ⊗[k] P)) :
    (TensorProduct.assoc k P M N).symm (twistedFlip (C := H) (M ⊗[k] N) P r
        ((TensorProduct.assoc k M N P).symm t)) =
      (TensorProduct.assoc k P M N).symm (TensorProduct.comm k (M ⊗[k] N) P
        ((TensorProduct.assoc k M N P).symm (tripleAction M N P (mulLeft r) t))) := by
  rw [twistedFlip_apply, pairAction_tensor_left]

/-- The right side of the hexagon for `ψ_{M ⊗ N, P}`, in terms of a triple operator. -/
theorem rTensor_twistedFlip_lTensor (r : WithConv (H ⊗[k] H →ₗ[k] k))
    (t : M ⊗[k] (N ⊗[k] P)) :
    (twistedFlip M P r).rTensor N
        ((TensorProduct.assoc k M P N).symm ((twistedFlip N P r).lTensor M t)) =
      (TensorProduct.assoc k P M N).symm (TensorProduct.comm k (M ⊗[k] N) P
        ((TensorProduct.assoc k M N P).symm (tripleAction M N P (leg₁₃ r * leg₂₃ r) t))) := by
  have h1 : ∀ y : M ⊗[k] (N ⊗[k] P), (TensorProduct.assoc k M P N).symm
      ((TensorProduct.comm k N P).toLinearMap.lTensor M y) =
        TensorProduct.comm k N (M ⊗[k] P) (TensorProduct.leftComm k M N P y) := fun y =>
    LinearMap.congr_fun (f := (TensorProduct.assoc k M P N).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k N P).toLinearMap.lTensor M)
      (g := (TensorProduct.comm k N (M ⊗[k] P)).toLinearMap ∘ₗ
        (TensorProduct.leftComm k M N P).toLinearMap)
      (TensorProduct.ext_threefold' fun m n p => by simp) y
  have h3 : ∀ y : M ⊗[k] (N ⊗[k] P), (TensorProduct.comm k M P).toLinearMap.rTensor N
      (TensorProduct.comm k N (M ⊗[k] P) (TensorProduct.leftComm k M N P y)) =
        (TensorProduct.assoc k P M N).symm (TensorProduct.comm k (M ⊗[k] N) P
          ((TensorProduct.assoc k M N P).symm y)) := fun y =>
    LinearMap.congr_fun (f := (TensorProduct.comm k M P).toLinearMap.rTensor N ∘ₗ
      (TensorProduct.comm k N (M ⊗[k] P)).toLinearMap ∘ₗ
        (TensorProduct.leftComm k M N P).toLinearMap)
      (g := (TensorProduct.assoc k P M N).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k (M ⊗[k] N) P).toLinearMap ∘ₗ
          (TensorProduct.assoc k M N P).symm.toLinearMap)
      (TensorProduct.ext_threefold' fun m n p => by simp) y
  rw [twistedFlip, twistedFlip, LinearMap.lTensor_comp_apply, h1, lTensor_pairAction,
    LinearMap.rTensor_comp_apply, LinearMap.rTensor_comm, lTensor_pairAction_leftComm, h3, map_mul]
  rfl

/-- The flips twisted by `r` satisfy the hexagon for `ψ_{M, N ⊗ P}` if and only if
`r (id ⊗ μ) = r₁₃ * r₁₂`, that is `r(a ⊗ bc) = ∑ r(a₁ ⊗ c) r(a₂ ⊗ b)`. -/
theorem twistedFlip_hexagon_forward_iff (r : WithConv (H ⊗[k] H →ₗ[k] k)) :
    (∀ (M N P : FGComoduleCat.{u, v, v} k H) (t : (M ⊗[k] N) ⊗[k] P),
      TensorProduct.assoc k N P M (twistedFlip (D := H) M (N ⊗[k] P) r
          (TensorProduct.assoc k M N P t)) =
        (twistedFlip M P r).lTensor N
          (TensorProduct.assoc k N M P ((twistedFlip M N r).rTensor P t))) ↔
      mulRight r = leg₁₃ r * leg₁₂ r := by
  rw [← tripleAction_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => forall_congr' fun P => ?_
  refine Iff.trans ?_ (TensorProduct.assoc k M N P).surjective.forall.symm
  refine forall_congr' fun t => ?_
  rw [lTensor_twistedFlip_rTensor, assoc_twistedFlip_tensor_right]
  exact (TensorProduct.assoc k N P M).injective.eq_iff.trans
    (TensorProduct.comm k M (N ⊗[k] P)).injective.eq_iff

/-- The flips twisted by `r` satisfy the hexagon for `ψ_{M ⊗ N, P}` if and only if
`r (μ ⊗ id) = r₁₃ * r₂₃`, that is `r(ab ⊗ c) = ∑ r(a ⊗ c₁) r(b ⊗ c₂)`. -/
theorem twistedFlip_hexagon_reverse_iff (r : WithConv (H ⊗[k] H →ₗ[k] k)) :
    (∀ (M N P : FGComoduleCat.{u, v, v} k H) (t : M ⊗[k] (N ⊗[k] P)),
      (TensorProduct.assoc k P M N).symm (twistedFlip (C := H) (M ⊗[k] N) P r
          ((TensorProduct.assoc k M N P).symm t)) =
        (twistedFlip M P r).rTensor N
          ((TensorProduct.assoc k M P N).symm ((twistedFlip N P r).lTensor M t))) ↔
      mulLeft r = leg₁₃ r * leg₂₃ r := by
  rw [← tripleAction_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => forall_congr' fun P =>
    forall_congr' fun t => ?_
  rw [rTensor_twistedFlip_lTensor, assoc_symm_twistedFlip_tensor_left]
  exact ((TensorProduct.assoc k P M N).symm.injective.eq_iff.trans
    (TensorProduct.comm k (M ⊗[k] N) P).injective.eq_iff).trans
      (TensorProduct.assoc k M N P).symm.injective.eq_iff

end Hexagon

end LeanPool.ComoduleReconstruction
