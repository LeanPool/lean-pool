/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.Hexagon
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings on comodules are coquasitriangular structures

Let `H` be a bialgebra over a field `k`. Its finite-dimensional comodules form a monoidal category,
constructed in Tau Ceti. We prove that the braidings of this monoidal category are the
coquasitriangular structures of `H` (`braidedCategoryEquiv`, `existsUnique_form_of_braidedCategory`,
`existsUnique_braidedCategory_of_form`): the convolution-invertible forms
`r : H ⊗ H → k` with

* `∑ r(a₁ ⊗ b₁) a₂ b₂ = ∑ b₁ a₁ r(a₂ ⊗ b₂)`,
* `r(a ⊗ bc) = ∑ r(a₁ ⊗ c) r(a₂ ⊗ b)`,
* `r(ab ⊗ c) = ∑ r(a ⊗ c₁) r(b ⊗ c₂)`,

the braiding of `r` being `m ⊗ n ↦ ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀`. The braiding is a symmetry if and only if
`r₂₁ * r = 1` (`braiding_symmetric_iff`), and the flip of vector spaces is a braiding if and only if
`H` is commutative (`isCoquasitriangular_one_iff`).

No condition is put on the braiding beyond the axioms: it is not assumed to be the flip on the
underlying vector spaces, nor to be compatible with it.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory MonoidalCategory TauCeti TauCeti.Comodule WithConv

namespace LeanPool.ComoduleReconstruction

universe u v

section Definition

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Bialgebra k H]

/-- A form `r` on `H ⊗ H` is *coquasitriangular*, or a universal `R`-form, if it is invertible for
the convolution product, `r * μ = μᵒᵖ * r`, `r (id ⊗ μ) = r₁₃ * r₁₂` and
`r (μ ⊗ id) = r₁₃ * r₂₃`. -/
structure IsCoquasitriangular (r : WithConv (H ⊗[k] H →ₗ[k] k)) : Prop where
  /-- The form is invertible for the convolution product. -/
  isUnit : IsUnit r
  /-- The form intertwines the multiplication and its opposite:
  `∑ r(a₁ ⊗ b₁) a₂ b₂ = ∑ b₁ a₁ r(a₂ ⊗ b₂)`. -/
  mul_comm : scalarForm H r * mulForm k H = mulOpForm k H * scalarForm H r
  /-- `r(a ⊗ bc) = ∑ r(a₁ ⊗ c) r(a₂ ⊗ b)`. -/
  mul_right : mulRight r = leg₁₃ r * leg₁₂ r
  /-- `r(ab ⊗ c) = ∑ r(a ⊗ c₁) r(b ⊗ c₂)`. -/
  mul_left : mulLeft r = leg₁₃ r * leg₂₃ r

/-! ### The identities on elements -/

section Elements

variable {ι κ : Type*}

/-- The first identity on elements: `∑ r(a₁ ⊗ b₁) a₂ b₂ = ∑ b₁ a₁ r(a₂ ⊗ b₂)`. -/
theorem IsCoquasitriangular.sum_mul_comm {r : WithConv (H ⊗[k] H →ₗ[k] k)}
    (hr : IsCoquasitriangular r) {a b : H} (𝓐 : Coalgebra.Repr k a ι) (𝓑 : Coalgebra.Repr k b κ) :
    ∑ i ∈ 𝓐.index, ∑ j ∈ 𝓑.index,
        r (𝓐.left i ⊗ₜ 𝓑.left j) • (𝓐.right i * 𝓑.right j) =
      ∑ i ∈ 𝓐.index, ∑ j ∈ 𝓑.index,
        r (𝓐.right i ⊗ₜ 𝓑.right j) • (𝓑.left j * 𝓐.left i) := by
  have h := congrArg (fun f : WithConv (H ⊗[k] H →ₗ[k] H) => f (a ⊗ₜ b)) hr.mul_comm
  simp only [LinearMap.convMul_apply, TensorProduct.comul_tmul, ← 𝓐.eq, ← 𝓑.eq,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum] at h
  simpa [mulForm, mulOpForm, Algebra.smul_def, Algebra.commutes,
    Finset.sum_comm (s := 𝓑.index)] using h

/-- The second identity on elements: `r(a ⊗ bc) = ∑ r(a₁ ⊗ c) r(a₂ ⊗ b)`. -/
theorem IsCoquasitriangular.apply_mul_right {r : WithConv (H ⊗[k] H →ₗ[k] k)}
    (hr : IsCoquasitriangular r) {a : H} (𝓐 : Coalgebra.Repr k a ι) (b c : H) :
    r (a ⊗ₜ (b * c)) = ∑ i ∈ 𝓐.index, r (𝓐.left i ⊗ₜ c) * r (𝓐.right i ⊗ₜ b) := by
  have key : ∀ (a₁ a₂ : H) (y z : H ⊗[k] H),
      LinearMap.mul' k k (TensorProduct.map (leg₁₃ r).ofConv (leg₁₂ r).ofConv
        (TensorProduct.tensorTensorTensorComm k H H (H ⊗[k] H) (H ⊗[k] H)
          ((a₁ ⊗ₜ a₂) ⊗ₜ TensorProduct.tensorTensorTensorComm k H H H H (y ⊗ₜ z)))) =
      r.ofConv (a₁ ⊗ₜ TensorProduct.rid k H (Coalgebra.counit.lTensor H z)) *
        r.ofConv (a₂ ⊗ₜ TensorProduct.lid k H (Coalgebra.counit.rTensor H y)) := by
    intro a₁ a₂ y z
    induction y with
    | add y y' hy hy' =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy', mul_add]
    | tmul b₁ b₂ =>
      induction z with
      | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz', add_mul]
      | tmul c₁ c₂ =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, leg₁₃_tmul, leg₁₂_tmul, LinearMap.lTensor_tmul,
          LinearMap.rTensor_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul,
          TensorProduct.tmul_smul, map_smul, smul_eq_mul]
        ring
  have h := congrArg (fun f : WithConv (H ⊗[k] (H ⊗[k] H) →ₗ[k] k) => f (a ⊗ₜ (b ⊗ₜ c)))
    hr.mul_right
  refine h.trans ?_
  rw [LinearMap.convMul_apply, TensorProduct.comul_tmul, TensorProduct.comul_tmul, ← 𝓐.eq,
    TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => (key _ _ _ _).trans ?_
  rw [Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul, TensorProduct.rid_tmul,
    TensorProduct.lid_tmul, one_smul, one_smul]

/-- The third identity on elements: `r(ab ⊗ c) = ∑ r(a ⊗ c₁) r(b ⊗ c₂)`. -/
theorem IsCoquasitriangular.apply_mul_left {r : WithConv (H ⊗[k] H →ₗ[k] k)}
    (hr : IsCoquasitriangular r) (a b : H) {c : H} (𝓒 : Coalgebra.Repr k c ι) :
    r ((a * b) ⊗ₜ c) = ∑ i ∈ 𝓒.index, r (a ⊗ₜ 𝓒.left i) * r (b ⊗ₜ 𝓒.right i) := by
  have key : ∀ (x y : H ⊗[k] H) (c₁ c₂ : H),
      LinearMap.mul' k k (TensorProduct.map (leg₁₃ r).ofConv (leg₂₃ r).ofConv
        (TensorProduct.tensorTensorTensorComm k H H (H ⊗[k] H) (H ⊗[k] H)
          (x ⊗ₜ TensorProduct.tensorTensorTensorComm k H H H H (y ⊗ₜ (c₁ ⊗ₜ c₂))))) =
      r.ofConv (TensorProduct.rid k H (Coalgebra.counit.lTensor H x) ⊗ₜ c₁) *
        r.ofConv (TensorProduct.lid k H (Coalgebra.counit.rTensor H y) ⊗ₜ c₂) := by
    intro x y c₁ c₂
    induction x with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', add_mul]
    | tmul a₁ a₂ =>
      induction y with
      | add y y' hy hy' =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy', mul_add]
      | tmul b₁ b₂ =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, leg₁₃_tmul, leg₂₃_tmul, LinearMap.lTensor_tmul,
          LinearMap.rTensor_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul,
          ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
        ring
  have h := congrArg (fun f : WithConv (H ⊗[k] (H ⊗[k] H) →ₗ[k] k) => f (a ⊗ₜ (b ⊗ₜ c)))
    hr.mul_left
  refine h.trans ?_
  rw [LinearMap.convMul_apply, TensorProduct.comul_tmul, TensorProduct.comul_tmul, ← 𝓒.eq,
    TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => (key _ _ _ _).trans ?_
  rw [Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul, TensorProduct.rid_tmul,
    TensorProduct.lid_tmul, one_smul, one_smul]

end Elements

end Definition

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-! ### From a form to a braiding -/

section ToBraiding

/-- The flip twisted by an invertible form, as a linear equivalence. -/
noncomputable def twistedFlipEquiv (r : (WithConv (H ⊗[k] H →ₗ[k] k))ˣ)
    (M N : FGComoduleCat.{u, u, u} k H) : M ⊗[k] N ≃ₗ[k] N ⊗[k] M :=
  LinearEquiv.ofLinearMap (twistedFlip M N (r : WithConv (H ⊗[k] H →ₗ[k] k)))
    (pairAction M N (↑r⁻¹ : WithConv (H ⊗[k] H →ₗ[k] k)) ∘ₗ
      (TensorProduct.comm k N M).toLinearMap)
    (LinearMap.ext fun t => by
      have h := LinearMap.congr_fun (map_mul (pairAction M N) (r : WithConv (H ⊗[k] H →ₗ[k] k))
        (↑r⁻¹ : WithConv (H ⊗[k] H →ₗ[k] k))) (TensorProduct.comm k N M t)
      rw [Units.mul_inv, map_one] at h
      exact (congrArg (TensorProduct.comm k M N) h.symm).trans (TensorProduct.comm_comm k M N t))
    (LinearMap.ext fun t => by
      have h := LinearMap.congr_fun (map_mul (pairAction M N)
        (↑r⁻¹ : WithConv (H ⊗[k] H →ₗ[k] k)) (r : WithConv (H ⊗[k] H →ₗ[k] k))) t
      rw [Units.inv_mul, map_one] at h
      refine Eq.trans ?_ h.symm
      exact congrArg (pairAction M N _) (TensorProduct.comm_comm k N M _))

/-- The braiding isomorphism `m ⊗ n ↦ ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀` of a coquasitriangular form. -/
noncomputable def braidingIso {r : WithConv (H ⊗[k] H →ₗ[k] k)} (hr : IsCoquasitriangular r)
    (M N : FGComoduleCat.{u, u, u} k H) : M ⊗ N ≅ N ⊗ M :=
  FGComoduleCat.isoOfLinearEquiv (M := M ⊗ N) (N := N ⊗ M) (twistedFlipEquiv hr.isUnit.unit M N)
    (LinearMap.ext fun t => ((twistedFlip_colinear_iff r).mpr hr.mul_comm M N t).symm)

theorem braidingIso_hom_toLinearMap {r : WithConv (H ⊗[k] H →ₗ[k] k)}
    (hr : IsCoquasitriangular r) (M N : FGComoduleCat.{u, u, u} k H) :
    (braidingIso hr M N).hom.hom.toLinearMap = twistedFlip M N r := rfl

/-- Two morphisms of finite-dimensional comodules are equal if their linear maps are. -/
theorem hom_ext_toLinearMap {M N : FGComoduleCat.{u, u, u} k H} {f g : M ⟶ N}
    (h : f.hom.toLinearMap = g.hom.toLinearMap) : f = g :=
  ObjectProperty.hom_ext _ (Comodule.Hom.toLinearMap_injective h)

section Associators

variable {M N P M' N' P' X : FGComoduleCat.{u, u, u} k H}

/-- The associators around a morphism of comodules, on vectors. -/
theorem assoc_comp_assoc (f : M ⊗ N ⊗ P ⟶ (M' ⊗ N') ⊗ P') (t : (M ⊗[k] N) ⊗[k] P) :
    ((α_ M N P).hom ≫ f ≫ (α_ M' N' P').hom).hom.toLinearMap t =
      TensorProduct.assoc k M' N' P'
        (f.hom.toLinearMap (TensorProduct.assoc k M N P t)) := by
  change (α_ M' N' P').hom.hom.toLinearMap
    (f.hom.toLinearMap ((α_ M N P).hom.hom.toLinearMap t)) = _
  rw [FGComoduleCat.associator_hom_toLinearMap, FGComoduleCat.associator_hom_toLinearMap]
  rfl

/-- An associator between two morphisms of comodules, on vectors. -/
theorem comp_assoc_comp (f : X ⟶ (M ⊗ N) ⊗ P) (g : M ⊗ N ⊗ P ⟶ M') (t : X) :
    (f ≫ (α_ M N P).hom ≫ g).hom.toLinearMap t =
      g.hom.toLinearMap (TensorProduct.assoc k M N P (f.hom.toLinearMap t)) := by
  change g.hom.toLinearMap ((α_ M N P).hom.hom.toLinearMap (f.hom.toLinearMap t)) = _
  rw [FGComoduleCat.associator_hom_toLinearMap]
  rfl

/-- The inverse associators around a morphism of comodules, on vectors. -/
theorem assoc_symm_comp_assoc_symm (f : (M ⊗ N) ⊗ P ⟶ M' ⊗ N' ⊗ P')
    (t : M ⊗[k] (N ⊗[k] P)) :
    ((α_ M N P).inv ≫ f ≫ (α_ M' N' P').inv).hom.toLinearMap t =
      (TensorProduct.assoc k M' N' P').symm
        (f.hom.toLinearMap ((TensorProduct.assoc k M N P).symm t)) := by
  change (α_ M' N' P').inv.hom.toLinearMap
    (f.hom.toLinearMap ((α_ M N P).inv.hom.toLinearMap t)) = _
  rw [FGComoduleCat.associator_inv_toLinearMap, FGComoduleCat.associator_inv_toLinearMap]
  rfl

/-- An inverse associator between two morphisms of comodules, on vectors. -/
theorem comp_assoc_symm_comp (f : X ⟶ M ⊗ N ⊗ P) (g : (M ⊗ N) ⊗ P ⟶ M') (t : X) :
    (f ≫ (α_ M N P).inv ≫ g).hom.toLinearMap t =
      g.hom.toLinearMap ((TensorProduct.assoc k M N P).symm (f.hom.toLinearMap t)) := by
  change g.hom.toLinearMap ((α_ M N P).inv.hom.toLinearMap (f.hom.toLinearMap t)) = _
  rw [FGComoduleCat.associator_inv_toLinearMap]
  rfl

end Associators

/-- The braiding of the category of finite-dimensional comodules defined by a coquasitriangular
form. -/
@[implicit_reducible]
noncomputable def toBraidedCategory {r : WithConv (H ⊗[k] H →ₗ[k] k)}
    (hr : IsCoquasitriangular r) : BraidedCategory (FGComoduleCat.{u, u, u} k H) where
  braiding := braidingIso hr
  braiding_naturality_right M _ _ f := hom_ext_toLinearMap <| LinearMap.ext fun t =>
    twistedFlip_naturality r (𝟙 M) f t
  braiding_naturality_left f P := hom_ext_toLinearMap <| LinearMap.ext fun t =>
    twistedFlip_naturality r f (𝟙 P) t
  hexagon_forward M N P := hom_ext_toLinearMap <| LinearMap.ext fun t =>
    (assoc_comp_assoc _ t).trans
      (((twistedFlip_hexagon_forward_iff r).mpr hr.mul_right M N P t).trans
        (comp_assoc_comp ((braidingIso hr M N).hom ▷ P)
          (N ◁ (braidingIso hr M P).hom) t).symm)
  hexagon_reverse M N P := hom_ext_toLinearMap <| LinearMap.ext fun t =>
    (assoc_symm_comp_assoc_symm _ t).trans
      (((twistedFlip_hexagon_reverse_iff r).mpr hr.mul_left M N P t).trans
        (comp_assoc_symm_comp (M ◁ (braidingIso hr N P).hom)
          ((braidingIso hr M P).hom ▷ N) t).symm)

end ToBraiding

/-! ### From a braiding to a form -/

section OfBraiding

variable (B : BraidedCategory (FGComoduleCat.{u, u, u} k H))

/-- The linear map underlying the braiding of two comodules. -/
noncomputable def braidingMap (M N : FGComoduleCat.{u, u, u} k H) : M ⊗[k] N →ₗ[k] N ⊗[k] M :=
  (B.braiding M N).hom.hom.toLinearMap

/-- The linear map underlying the inverse of the braiding of two comodules. -/
noncomputable def braidingInvMap (M N : FGComoduleCat.{u, u, u} k H) :
    M ⊗[k] N →ₗ[k] N ⊗[k] M :=
  (B.braiding N M).inv.hom.toLinearMap

theorem braidingMap_naturality ⦃M M' N N' : FGComoduleCat.{u, u, u} k H⦄ (f : M ⟶ M')
    (g : N ⟶ N') (t : M ⊗[k] N) :
    braidingMap B M' N' (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap t) =
      TensorProduct.map g.hom.toLinearMap f.hom.toLinearMap (braidingMap B M N t) :=
  LinearMap.congr_fun (congrArg (fun h : M ⊗ N ⟶ N' ⊗ M' => h.hom.toLinearMap)
    (BraidedCategory.braiding_naturality f g)) t

theorem braidingInvMap_naturality ⦃M M' N N' : FGComoduleCat.{u, u, u} k H⦄ (f : M ⟶ M')
    (g : N ⟶ N') (t : M ⊗[k] N) :
    braidingInvMap B M' N' (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap t) =
      TensorProduct.map g.hom.toLinearMap f.hom.toLinearMap (braidingInvMap B M N t) :=
  LinearMap.congr_fun (congrArg (fun h : M ⊗ N ⟶ N' ⊗ M' => h.hom.toLinearMap)
    (BraidedCategory.braiding_inv_naturality f g)) t

/-- The form of a braiding, the unique `r` with `β_{M,N}(m ⊗ n) = ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀`. -/
noncomputable def braidingForm : WithConv (H ⊗[k] H →ₗ[k] k) :=
  (existsUnique_twistedFlip (braidingMap B) (braidingMap_naturality B)).choose

theorem braidingMap_eq (M N : FGComoduleCat.{u, u, u} k H) :
    braidingMap B M N = twistedFlip M N (braidingForm B) :=
  (existsUnique_twistedFlip (braidingMap B) (braidingMap_naturality B)).choose_spec.1 M N

/-- The form of a braiding is invertible for the convolution product. -/
theorem isUnit_braidingForm : IsUnit (braidingForm B) := by
  obtain ⟨s, hs, -⟩ := existsUnique_twistedFlip (braidingInvMap B) (braidingInvMap_naturality B)
  have h1 : swapForm s * braidingForm B = 1 := by
    rw [← pairAction_eq_iff]
    refine fun M N => LinearMap.ext fun t => ?_
    rw [← twistedFlip_twistedFlip, ← hs, ← braidingMap_eq, map_one]
    exact LinearMap.congr_fun (congrArg (fun h : M ⊗ N ⟶ M ⊗ N => h.hom.toLinearMap)
      (B.braiding M N).hom_inv_id) t
  have h2 : swapForm (braidingForm B) * s = 1 := by
    rw [← pairAction_eq_iff]
    refine fun M N => LinearMap.ext fun t => ?_
    rw [← twistedFlip_twistedFlip, ← hs, ← braidingMap_eq, map_one]
    exact LinearMap.congr_fun (congrArg (fun h : M ⊗ N ⟶ M ⊗ N => h.hom.toLinearMap)
      (B.braiding N M).inv_hom_id) t
  have h3 : braidingForm B * swapForm s = 1 := by
    rw [← swapForm_swapForm (braidingForm B), ← swapForm_mul, h2, swapForm_one]
  exact ⟨⟨braidingForm B, swapForm s, h3, h1⟩, rfl⟩

/-- The form of a braiding is coquasitriangular. -/
theorem isCoquasitriangular_braidingForm : IsCoquasitriangular (braidingForm B) where
  isUnit := isUnit_braidingForm B
  mul_comm := (twistedFlip_colinear_iff _).mp fun M N t => by
    rw [← braidingMap_eq]
    exact ((B.braiding M N).hom.hom.map_coact_apply t).symm
  mul_right := (twistedFlip_hexagon_forward_iff _).mp fun M N P t => by
    have h := LinearMap.congr_fun (congrArg (fun h : (M ⊗ N) ⊗ P ⟶ N ⊗ P ⊗ M =>
      h.hom.toLinearMap) (B.hexagon_forward M N P)) t
    rw [← braidingMap_eq B M P, ← braidingMap_eq B M N]
    refine Eq.trans ?_ ((assoc_comp_assoc _ t).symm.trans (h.trans
      (comp_assoc_comp ((B.braiding M N).hom ▷ P) (N ◁ (B.braiding M P).hom) t)))
    exact congrArg (TensorProduct.assoc k N P M)
      (LinearMap.congr_fun (braidingMap_eq B M (N ⊗ P)).symm _)
  mul_left := (twistedFlip_hexagon_reverse_iff _).mp fun M N P t => by
    have h := LinearMap.congr_fun (congrArg (fun h : M ⊗ N ⊗ P ⟶ (P ⊗ M) ⊗ N =>
      h.hom.toLinearMap) (B.hexagon_reverse M N P)) t
    rw [← braidingMap_eq B M P, ← braidingMap_eq B N P]
    refine Eq.trans ?_
      ((assoc_symm_comp_assoc_symm _ t).symm.trans (h.trans
        (comp_assoc_symm_comp (M ◁ (B.braiding N P).hom) ((B.braiding M P).hom ▷ N) t)))
    exact congrArg (TensorProduct.assoc k P M N).symm
      (LinearMap.congr_fun (braidingMap_eq B (M ⊗ N) P).symm _)

end OfBraiding

/-- Two braidings are equal if their braiding isomorphisms are. -/
theorem braidedCategory_ext {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]
    {B B' : BraidedCategory 𝒞} (h : ∀ X Y, (B.braiding X Y).hom = (B'.braiding X Y).hom) :
    B = B' := by
  cases B
  cases B'
  congr
  funext X Y
  exact Iso.ext (h X Y)

/-- **Braidings are coquasitriangular structures.** For a bialgebra `H` over a field, the
coquasitriangular forms `r` on `H ⊗ H` are the braidings of the monoidal category of
finite-dimensional `H`-comodules, by `β_{M,N}(m ⊗ n) = ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀`. -/
noncomputable def braidedCategoryEquiv :
    {r : WithConv (H ⊗[k] H →ₗ[k] k) // IsCoquasitriangular r} ≃
      BraidedCategory (FGComoduleCat.{u, u, u} k H) where
  toFun r := toBraidedCategory r.2
  invFun B := ⟨braidingForm B, isCoquasitriangular_braidingForm B⟩
  left_inv r := Subtype.ext <| (twistedFlip_eq_iff _ _).mp fun M N =>
    (braidingMap_eq (toBraidedCategory r.2) M N).symm
  right_inv B := braidedCategory_ext fun M N => hom_ext_toLinearMap (braidingMap_eq B M N).symm

/-- The braiding of a coquasitriangular form `r` is `m ⊗ n ↦ ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀`. -/
theorem braidedCategoryEquiv_braiding
    (r : {r : WithConv (H ⊗[k] H →ₗ[k] k) // IsCoquasitriangular r})
    (M N : FGComoduleCat.{u, u, u} k H) :
    ((braidedCategoryEquiv r).braiding M N).hom.hom.toLinearMap = twistedFlip M N r.1 := rfl

/-- **Braidings come from coquasitriangular forms.** Every braiding of the monoidal category of
finite-dimensional `H`-comodules is `m ⊗ n ↦ ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀` for a unique form `r` on `H ⊗ H`,
and `r` is coquasitriangular. -/
theorem existsUnique_form_of_braidedCategory
    (B : BraidedCategory (FGComoduleCat.{u, u, u} k H)) :
    ∃! r : WithConv (H ⊗[k] H →ₗ[k] k), IsCoquasitriangular r ∧
      ∀ M N : FGComoduleCat.{u, u, u} k H,
        (B.braiding M N).hom.hom.toLinearMap = twistedFlip M N r :=
  ⟨braidingForm B, ⟨isCoquasitriangular_braidingForm B, braidingMap_eq B⟩, fun _ hr =>
    (twistedFlip_eq_iff _ _).mp fun M N => (hr.2 M N).symm.trans (braidingMap_eq B M N)⟩

/-- **Coquasitriangular forms define braidings.** For a coquasitriangular form `r` on `H ⊗ H` there
is a unique braiding of the monoidal category of finite-dimensional `H`-comodules given by
`m ⊗ n ↦ ∑ r(m₁ ⊗ n₁) n₀ ⊗ m₀`. -/
theorem existsUnique_braidedCategory_of_form {r : WithConv (H ⊗[k] H →ₗ[k] k)}
    (hr : IsCoquasitriangular r) :
    ∃! B : BraidedCategory (FGComoduleCat.{u, u, u} k H),
      ∀ M N : FGComoduleCat.{u, u, u} k H,
        (B.braiding M N).hom.hom.toLinearMap = twistedFlip M N r :=
  ⟨toBraidedCategory hr, fun _ _ => rfl, fun _ hB =>
    braidedCategory_ext fun M N => hom_ext_toLinearMap (hB M N)⟩

/-- The braiding of a coquasitriangular form `r` is a symmetry if and only if `r₂₁ * r = 1`. -/
theorem braiding_symmetric_iff
    (r : {r : WithConv (H ⊗[k] H →ₗ[k] k) // IsCoquasitriangular r}) :
    (∀ M N : FGComoduleCat.{u, u, u} k H,
      ((braidedCategoryEquiv r).braiding M N).hom ≫ ((braidedCategoryEquiv r).braiding N M).hom =
        𝟙 (M ⊗ N)) ↔ swapForm r.1 * r.1 = 1 := by
  rw [← twistedFlip_invol_iff]
  refine forall_congr' fun M => forall_congr' fun N => ⟨fun h t => ?_, fun h => ?_⟩
  · exact LinearMap.congr_fun (congrArg (fun h : M ⊗ N ⟶ M ⊗ N => h.hom.toLinearMap) h) t
  · exact hom_ext_toLinearMap (LinearMap.ext h)

/-- The unit `ε ⊗ ε` of the convolution algebra, whose twisted flip is the flip of vector spaces, is
coquasitriangular if and only if `H` is commutative. -/
theorem isCoquasitriangular_one_iff {k : Type u} {H : Type v} [Field k] [Ring H] [Bialgebra k H] :
    IsCoquasitriangular (1 : WithConv (H ⊗[k] H →ₗ[k] k)) ↔ ∀ a b : H, a * b = b * a := by
  have hcomm : scalarForm H (1 : WithConv (H ⊗[k] H →ₗ[k] k)) * mulForm k H =
      mulOpForm k H * scalarForm H 1 ↔ ∀ a b : H, a * b = b * a := by
    rw [map_one, one_mul, mul_one]
    refine ⟨fun h a b => congrArg (fun f : WithConv (H ⊗[k] H →ₗ[k] H) => f (a ⊗ₜ b)) h,
      fun h => WithConv.ext (TensorProduct.ext' h)⟩
  refine ⟨fun h => hcomm.mp h.mul_comm, fun h => ⟨isUnit_one, hcomm.mpr h, ?_, ?_⟩⟩
  · have h1 : mulRight (1 : WithConv (H ⊗[k] H →ₗ[k] k)) = 1 :=
      WithConv.ext (TensorProduct.ext_threefold' fun a b c => by simp [mulRight, mul_comm])
    have h2 : leg₁₃ (1 : WithConv (H ⊗[k] H →ₗ[k] k)) = 1 :=
      WithConv.ext (TensorProduct.ext_threefold' fun a b c => by
        simp [leg₁₃, mul_left_comm, mul_comm])
    have h3 : leg₁₂ (1 : WithConv (H ⊗[k] H →ₗ[k] k)) = 1 :=
      WithConv.ext (TensorProduct.ext_threefold' fun a b c => by
        simp [leg₁₂, mul_left_comm, mul_comm])
    rw [h1, h2, h3, one_mul]
  · have h1 : mulLeft (1 : WithConv (H ⊗[k] H →ₗ[k] k)) = 1 :=
      WithConv.ext (TensorProduct.ext_threefold' fun a b c => by
        simp [mulLeft, mul_left_comm, mul_comm])
    have h2 : leg₁₃ (1 : WithConv (H ⊗[k] H →ₗ[k] k)) = 1 :=
      WithConv.ext (TensorProduct.ext_threefold' fun a b c => by
        simp [leg₁₃, mul_left_comm, mul_comm])
    have h3 : leg₂₃ (1 : WithConv (H ⊗[k] H →ₗ[k] k)) = 1 :=
      WithConv.ext (TensorProduct.ext_threefold' fun a b c => by
        simp [leg₂₃, mul_comm])
    rw [h1, h2, h3, one_mul]

end LeanPool.ComoduleReconstruction
