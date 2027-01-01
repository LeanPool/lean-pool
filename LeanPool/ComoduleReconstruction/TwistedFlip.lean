/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.Iterated
public import LeanPool.ComoduleReconstruction.TensorLaw

/-!
# Flips twisted by a bilinear form on the coalgebra

Let `C` be a coalgebra over a field `k` and `r : C ⊗ C → k` a linear form. For two comodules `M` and
`N` the flip twisted by `r` is the linear map `M ⊗ N → N ⊗ M`,
`m ⊗ n ↦ ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀` (`twistedFlip`). Every family of linear maps `M ⊗ N → N ⊗ M` natural
in the finite-dimensional comodules `M` and `N` is of this form for a unique `r`
(`existsUnique_twistedFlip`).

The forms on `C ⊗ C` are multiplied by convolution, which is the composition of the operators they
define on the spaces `M ⊗ N`. In these terms we translate, for all finite-dimensional comodules at
once:

* `ψ_{N,M} ∘ ψ_{M,N} = id` into `r₂₁ * r = 1` (`twistedFlip_invol_iff`);
* over a bialgebra, colinearity of `ψ_{M,N}` into `r * μ = μᵒᵖ * r` (`twistedFlip_colinear_iff`);
* the two hexagons into `r (id ⊗ μ) = r₁₃ * r₁₂` and `r (μ ⊗ id) = r₁₃ * r₂₃`
  (`twistedFlip_hexagon_forward_iff`, `twistedFlip_hexagon_reverse_iff`).
-/

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Comodule WithConv

namespace LeanPool.ComoduleReconstruction

universe u v

attribute [local instance] externalTensor

/-! ### The action of the dual algebra -/

section Action

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {A : Type*} [Semiring A] [Algebra R A]

variable (A) in
/-- A form on `C` as a linear map with values in an algebra `A`; it is multiplicative for the
convolution products. -/
noncomputable def scalarForm : WithConv (C →ₗ[R] R) →ₐ[R] WithConv (C →ₗ[R] A) :=
  (Algebra.ofId R A).convPostcomp

@[simp]
theorem scalarForm_apply (r : WithConv (C →ₗ[R] R)) (c : C) :
    scalarForm A r c = algebraMap R A (r c) := rfl

variable (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Acting by a form `r` and then contracting with `s` is contracting with `s * r`. -/
theorem coactAlong_convolutionAction (s : C →ₗ[R] A) (r : WithConv (C →ₗ[R] R)) (m : M) :
    coactAlong M s (convolutionAction r m) =
      coactAlong M (toConv s * scalarForm A r).ofConv m := by
  have key : ∀ y : M ⊗[R] R, coactAlong M s (TensorProduct.rid R M y) =
      (LinearMap.mul' R A ∘ₗ (Algebra.linearMap R A).lTensor A).lTensor M
        (TensorProduct.assoc R M A R ((coactAlong M s).rTensor R y)) := fun y => by
    induction y with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul m c =>
      rw [TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
      induction coactAlong M s m with
      | add z z' hz hz' => simp only [smul_add, TensorProduct.add_tmul, map_add, hz, hz']
      | tmul m' a => simp [Algebra.algebraMap_eq_smul_one]
  rw [convolutionAction_eq_rid, key, assoc_rTensor_coactAlong, lTensor_coactAlong]
  congr 2
  rw [LinearMap.convMul_def]
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply]
  induction Coalgebra.comul (R := R) c with
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul a b => simp

/-- Contracting with `s` and then acting by a form `r` on the comodule is contracting with
`r * s`. -/
theorem rTensor_convolutionAction (s : C →ₗ[R] A) (r : WithConv (C →ₗ[R] R)) (m : M) :
    (convolutionAction (M := M) r).rTensor A (coactAlong M s m) =
      coactAlong M (scalarForm A r * toConv s).ofConv m := by
  have key : ∀ y : M ⊗[R] A, (convolutionAction (M := M) r).rTensor A y =
      (LinearMap.mul' R A ∘ₗ (Algebra.linearMap R A).rTensor A).lTensor M
        (TensorProduct.assoc R M R A ((coactAlong M r.ofConv).rTensor A y)) := fun y => by
    induction y with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul m a =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, convolutionAction_eq_rid]
      induction coactAlong M r.ofConv m with
      | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz']
      | tmul m' c => simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  rw [key, assoc_rTensor_coactAlong, lTensor_coactAlong]
  congr 2
  rw [LinearMap.convMul_def]
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply]
  induction Coalgebra.comul (R := R) c with
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul a b => simp

end Action

/-! ### Twisted flips -/

section Flip

variable {R C D : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable (M N : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R D N]

/-- The operator `m ⊗ n ↦ ∑ r(m₁ ⊗ n₁) m₀ ⊗ n₀` of a form `r` on `C ⊗ D`. The product of forms is
the composition of operators. -/
noncomputable def pairAction :
    WithConv (C ⊗[R] D →ₗ[R] R) →ₐ[R] Module.End R (M ⊗[R] N) :=
  convolutionAction (C := C ⊗[R] D) (M := M ⊗[R] N)

theorem pairAction_eq_rid (r : WithConv (C ⊗[R] D →ₗ[R] R)) (t : M ⊗[R] N) :
    pairAction M N r t =
      TensorProduct.rid R (M ⊗[R] N) (externalCoactAlong M N r.ofConv t) :=
  convolutionAction_eq_rid _ _ _

/-- The flip twisted by a form `r` on `C ⊗ D`: `m ⊗ n ↦ ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀`. -/
noncomputable def twistedFlip (r : WithConv (C ⊗[R] D →ₗ[R] R)) :
    M ⊗[R] N →ₗ[R] N ⊗[R] M :=
  (TensorProduct.comm R M N).toLinearMap ∘ₗ pairAction M N r

theorem twistedFlip_apply (r : WithConv (C ⊗[R] D →ₗ[R] R)) (t : M ⊗[R] N) :
    twistedFlip M N r t = TensorProduct.comm R M N (pairAction M N r t) := rfl

/-- The flip twisted by the unit form `ε ⊗ ε` is the flip of vector spaces. -/
theorem twistedFlip_one : twistedFlip M N (1 : WithConv (C ⊗[R] D →ₗ[R] R)) =
    (TensorProduct.comm R M N).toLinearMap := by
  rw [twistedFlip, map_one]
  rfl

/-- On vectors with coactions `m ↦ m ⊗ c` and `n ↦ n ⊗ d` the twisted flip is the flip multiplied by
`r(c ⊗ d)`. -/
theorem twistedFlip_tmul_of_coact (r : WithConv (C ⊗[R] D →ₗ[R] R)) {m : M} {n : N} {c : C} {d : D}
    (hm : coact m = m ⊗ₜ[R] c) (hn : coact n = n ⊗ₜ[R] d) :
    twistedFlip M N r (m ⊗ₜ n) = r (c ⊗ₜ d) • (n ⊗ₜ m) := by
  rw [twistedFlip_apply, pairAction_eq_rid, externalCoactAlong_tmul, hm, hn]
  simp

/-- The form `r₂₁ : d ⊗ c ↦ r(c ⊗ d)`. -/
def swapForm (r : WithConv (C ⊗[R] D →ₗ[R] R)) : WithConv (D ⊗[R] C →ₗ[R] R) :=
  toConv (r.ofConv ∘ₗ (TensorProduct.comm R D C).toLinearMap)

omit [Coalgebra R C] [Coalgebra R D] in
@[simp]
theorem swapForm_tmul (r : WithConv (C ⊗[R] D →ₗ[R] R)) (c : C) (d : D) :
    swapForm r (d ⊗ₜ c) = r (c ⊗ₜ d) := rfl

omit [Coalgebra R C] [Coalgebra R D] in
@[simp]
theorem swapForm_swapForm (r : WithConv (C ⊗[R] D →ₗ[R] R)) : swapForm (swapForm r) = r :=
  WithConv.ext (TensorProduct.ext' fun _ _ => rfl)

theorem swapForm_one : swapForm (1 : WithConv (C ⊗[R] D →ₗ[R] R)) = 1 :=
  WithConv.ext (TensorProduct.ext' fun d c => by simp [swapForm, mul_comm])

theorem pairAction_comm (r : WithConv (D ⊗[R] C →ₗ[R] R)) (t : M ⊗[R] N) :
    pairAction N M r (TensorProduct.comm R M N t) =
      TensorProduct.comm R M N (pairAction M N (swapForm r) t) := by
  rw [pairAction_eq_rid, pairAction_eq_rid, externalCoactAlong_comm]
  change _ = TensorProduct.comm R M N (TensorProduct.rid R (M ⊗[R] N)
    (externalCoactAlong M N (r.ofConv ∘ₗ (TensorProduct.comm R C D).toLinearMap) t))
  induction externalCoactAlong M N (r.ofConv ∘ₗ (TensorProduct.comm R C D).toLinearMap) t with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul w c => simp

/-- The composite of two twisted flips is the operator of a product of forms. -/
theorem twistedFlip_twistedFlip (r : WithConv (C ⊗[R] D →ₗ[R] R))
    (r' : WithConv (D ⊗[R] C →ₗ[R] R)) (t : M ⊗[R] N) :
    twistedFlip N M r' (twistedFlip M N r t) = pairAction M N (swapForm r' * r) t := by
  rw [twistedFlip_apply, twistedFlip_apply, pairAction_comm, map_mul, TensorProduct.comm_comm]
  rfl

end Flip

section Field

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- A form on `C ⊗ C` is determined by its operators on the spaces `M ⊗ N`. -/
theorem pairAction_eq_iff (r s : WithConv (C ⊗[k] C →ₗ[k] k)) :
    (∀ M N : FGComoduleCat.{u, v, v} k C, pairAction M N r = pairAction M N s) ↔ r = s := by
  refine ⟨fun h => WithConv.ext ((externalCoactAlong_eq_iff _ _).mp fun M N => ?_),
    fun h _ _ => h ▸ rfl⟩
  refine LinearMap.ext fun t => (TensorProduct.rid k (M ⊗[k] N)).injective ?_
  rw [← pairAction_eq_rid, ← pairAction_eq_rid, h]

/-- Exchanging the arguments is multiplicative for the convolution product. -/
theorem swapForm_mul (r s : WithConv (C ⊗[k] C →ₗ[k] k)) :
    swapForm (r * s) = swapForm r * swapForm s := by
  rw [← pairAction_eq_iff]
  refine fun M N => LinearMap.ext fun t => (TensorProduct.comm k M N).injective ?_
  rw [← pairAction_comm, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    pairAction_comm, pairAction_comm]

/-- A form on `C ⊗ C` is determined by its twisted flips. -/
theorem twistedFlip_eq_iff (r s : WithConv (C ⊗[k] C →ₗ[k] k)) :
    (∀ M N : FGComoduleCat.{u, v, v} k C, twistedFlip M N r = twistedFlip M N s) ↔ r = s := by
  refine ⟨fun h => (pairAction_eq_iff r s).mp fun M N => LinearMap.ext fun t => ?_,
    fun h _ _ => h ▸ rfl⟩
  exact (TensorProduct.comm k M N).injective (LinearMap.congr_fun (h M N) t)

/-- Twisted flips are natural in both comodules. -/
theorem twistedFlip_naturality (r : WithConv (C ⊗[k] C →ₗ[k] k))
    {M M' N N' : FGComoduleCat.{u, v, v} k C} (f : M ⟶ M') (g : N ⟶ N') (t : M ⊗[k] N) :
    twistedFlip M' N' r (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap t) =
      TensorProduct.map g.hom.toLinearMap f.hom.toLinearMap (twistedFlip M N r t) := by
  have h : externalCoactAlong M' N' r.ofConv
      (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap t) =
      (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap).rTensor k
        (externalCoactAlong M N r.ofConv t) :=
    coactAlong_naturality r.ofConv (externalMap f.hom g.hom) t
  rw [twistedFlip_apply, twistedFlip_apply, pairAction_eq_rid, pairAction_eq_rid, h]
  induction externalCoactAlong M N r.ofConv t with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul w c =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.rid_tmul, map_smul]
    rw [TensorProduct.map_comm]

/-- **Reconstruction of flips.** A family of linear maps `ψ_{M,N} : M ⊗ N → N ⊗ M`, natural in the
finite-dimensional comodules `M` and `N`, is the family of flips twisted by a unique form
`r : C ⊗ C → k`. -/
theorem existsUnique_twistedFlip
    (ψ : ∀ M N : FGComoduleCat.{u, v, v} k C, M ⊗[k] N →ₗ[k] N ⊗[k] M)
    (hψ : ∀ ⦃M M' N N' : FGComoduleCat.{u, v, v} k C⦄ (f : M ⟶ M') (g : N ⟶ N') (t : M ⊗[k] N),
      ψ M' N' (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap t) =
        TensorProduct.map g.hom.toLinearMap f.hom.toLinearMap (ψ M N t)) :
    ∃! r : WithConv (C ⊗[k] C →ₗ[k] k), ∀ M N, ψ M N = twistedFlip M N r := by
  let η : NaturalFamily₂ k C C k :=
    ⟨fun M N => (TensorProduct.rid k (M ⊗[k] N)).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k N M).toLinearMap ∘ₗ ψ M N, fun M M' N N' f g m n => by
        have h := hψ f g (m ⊗ₜ n)
        rw [TensorProduct.map_tmul] at h
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
          TensorProduct.rid_symm_apply,
          LinearMap.rTensor_tmul]
        rw [TensorProduct.map_comm]⟩
  have hη : ∀ M N, ψ M N = twistedFlip M N (toConv (naturalFamilyEquiv₂.symm η)) := fun M N =>
    LinearMap.ext fun t => by
      rw [twistedFlip_apply, pairAction_eq_rid, ofConv_toConv,
        externalCoactAlong_naturalFamilyEquiv₂_symm]
      change _ = TensorProduct.comm k M N (TensorProduct.rid k (M ⊗[k] N)
        ((TensorProduct.rid k (M ⊗[k] N)).symm (TensorProduct.comm k N M (ψ M N t))))
      rw [LinearEquiv.apply_symm_apply, TensorProduct.comm_comm]
  refine ⟨toConv (naturalFamilyEquiv₂.symm η), hη, fun s hs => ?_⟩
  exact (twistedFlip_eq_iff _ _).mp fun M N => (hs M N).symm.trans (hη M N)

/-- The flips twisted by `r` satisfy `ψ_{N,M} ∘ ψ_{M,N} = id` for all `M` and `N` if and only if
`r₂₁ * r = 1`. -/
theorem twistedFlip_invol_iff (r : WithConv (C ⊗[k] C →ₗ[k] k)) :
    (∀ (M N : FGComoduleCat.{u, v, v} k C) (t : M ⊗[k] N),
      twistedFlip N M r (twistedFlip M N r t) = t) ↔ swapForm r * r = 1 := by
  rw [← pairAction_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun t => ?_
  rw [twistedFlip_twistedFlip, map_one]
  rfl

end Field

/-! ### Colinearity over a bialgebra -/

section Multiplication

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [Algebra k H]

variable (k H) in
/-- The multiplication `μ : a ⊗ b ↦ ab` as an element of the convolution algebra of linear maps
`H ⊗ H → H`. -/
noncomputable def mulForm : WithConv (H ⊗[k] H →ₗ[k] H) := toConv (LinearMap.mul' k H)

variable (k H) in
/-- The opposite multiplication `μᵒᵖ : a ⊗ b ↦ ba`. -/
noncomputable def mulOpForm : WithConv (H ⊗[k] H →ₗ[k] H) :=
  toConv (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap)

end Multiplication

section Colinear

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- The flips twisted by `r` are colinear for the diagonal coactions, for all `M` and `N`, if and
only if `r * μ = μᵒᵖ * r`. -/
theorem twistedFlip_colinear_iff (r : WithConv (H ⊗[k] H →ₗ[k] k)) :
    (∀ (M N : FGComoduleCat.{u, v, v} k H) (t : M ⊗[k] N),
      tensorCoact (R := k) (C := H) (twistedFlip M N r t) =
        (twistedFlip M N r).rTensor H (tensorCoact (R := k) (C := H) t)) ↔
      scalarForm H r * mulForm k H = mulOpForm k H * scalarForm H r := by
  have hinj : scalarForm H r * mulForm k H = mulOpForm k H * scalarForm H r ↔
      (mulOpForm k H * scalarForm H r).ofConv = (scalarForm H r * mulForm k H).ofConv :=
    ⟨fun h => (congrArg WithConv.ofConv h).symm, fun h => (WithConv.ext h).symm⟩
  rw [hinj, ← externalCoactAlong_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun t => ?_
  have hl : tensorCoact (R := k) (C := H) (twistedFlip M N r t) =
      (TensorProduct.comm k M N).toLinearMap.rTensor H
        (externalCoactAlong M N (mulOpForm k H * scalarForm H r).ofConv t) := by
    rw [tensorCoact_eq_externalCoactAlong, twistedFlip_apply, externalCoactAlong_comm]
    exact congrArg _ (coactAlong_convolutionAction (M ⊗[k] N) _ r t)
  have hr : (twistedFlip M N r).rTensor H (tensorCoact (R := k) (C := H) t) =
      (TensorProduct.comm k M N).toLinearMap.rTensor H
        (externalCoactAlong M N (scalarForm H r * mulForm k H).ofConv t) := by
    rw [tensorCoact_eq_externalCoactAlong, twistedFlip, LinearMap.rTensor_comp_apply]
    exact congrArg _ (rTensor_convolutionAction (M ⊗[k] N) (LinearMap.mul' k H) r t)
  rw [hl, hr]
  exact ((TensorProduct.comm k M N).rTensor H).injective.eq_iff

end Colinear

end LeanPool.ComoduleReconstruction
