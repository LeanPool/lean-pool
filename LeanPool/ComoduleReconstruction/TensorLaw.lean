/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComoduleReconstruction.CoalgebraMaps
public import LeanPool.ComoduleReconstruction.Iterated
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Tensor products of comodules and multiplications of the coalgebra

Let `C` be a coalgebra over a field `k`. A tensor product on the finite-dimensional comodules with
underlying space the tensor product of vector spaces is a natural coaction of `C` on the spaces
`M ⊗ N`. These tensor products are the coalgebra maps `μ : C ⊗ C → C` (`tensorLawEquiv`,
`existsUnique_tensorLaw`), with no associativity, unit or commutativity asked for. Each constraint
is then a law of `μ`:

* the associators of vector spaces are morphisms of comodules if and only if `μ` is associative
  (`assoc_colinear_iff`);
* for a group-like `e`, the left and right unitors of vector spaces are morphisms of comodules, for
  the unit object `k` with coaction `r ↦ r ⊗ e`, if and only if `e` is a left and a right unit of
  `μ` (`lid_colinear_iff`, `rid_colinear_iff`);
* the symmetries of vector spaces are morphisms of comodules if and only if `μ` is commutative
  (`comm_colinear_iff`).

Corestriction along a coalgebra map `f` is compatible with two such tensor products if and only if
`f` is compatible with the multiplications (`corestrict_tensor_iff`). For a bialgebra `H` and an
algebra `A`, the natural families `M → M ⊗ A` compatible with tensor products and with the unit
object are the algebra maps `H → A` (`tensorFamilyEquiv`). For `H` a commutative Hopf algebra and
`A` commutative this is Tannakian reconstruction, which Tau Ceti has for tensor automorphisms;
neither commutativity nor an antipode is used here.
-/

@[expose] public section

open scoped TensorProduct
open TauCeti TauCeti.Comodule

namespace LeanPool.ComoduleReconstruction

universe u v w x

attribute [local instance] externalTensor

section Law

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {D : Type w} [AddCommGroup D] [Module k D] [Coalgebra k D]

variable (k C) in
/-- A tensor product on the finite-dimensional `C`-comodules, with underlying space the tensor
product of vector spaces: a natural coaction of `C` on the spaces `M ⊗ N`. -/
abbrev TensorLaw := NaturalCoaction₂ k C C C

/-- **Tensor products of comodules are multiplications.** The tensor products on the
finite-dimensional comodules over `C` with underlying space the tensor product of vector spaces are
the coalgebra maps `μ : C ⊗ C → C`, by `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ μ(m₁ ⊗ n₁)`. -/
noncomputable def tensorLawEquiv : (C ⊗[k] C →ₗc[k] C) ≃ TensorLaw k C :=
  naturalCoactionEquiv₂

theorem tensorLawEquiv_family (μ : C ⊗[k] C →ₗc[k] C) (M N : FGComoduleCat.{u, v, v} k C) :
    (tensorLawEquiv μ).family.val M N = externalCoactAlong M N μ.toLinearMap := rfl

/-- **Tensor products of comodules, elementary form.** Let `ρ_{M,N}` be a comodule structure on the
space `M ⊗ N` for all finite-dimensional comodules `M` and `N`, such that the tensor product of two
morphisms of comodules is a morphism of comodules. There is a unique coalgebra map `μ : C ⊗ C → C`
such that the coaction of `ρ_{M,N}` is `m ⊗ n ↦ ∑ (m₀ ⊗ n₀) ⊗ μ(m₁ ⊗ n₁)` for all `M` and `N`. -/
theorem existsUnique_tensorLaw
    (ρ : ∀ M N : FGComoduleCat.{u, v, v} k C, Comodule k C (M ⊗[k] N))
    (hρ : ∀ ⦃M M' N N' : FGComoduleCat.{u, v, v} k C⦄ (f : M ⟶ M') (g : N ⟶ N') (t : M ⊗[k] N),
      (ρ M' N').coact (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap t) =
        (TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap).rTensor C ((ρ M N).coact t)) :
    ∃! μ : C ⊗[k] C →ₗc[k] C, ∀ M N, (ρ M N).coact = externalCoactAlong M N μ.toLinearMap := by
  let L : TensorLaw k C :=
    { family := ⟨fun M N => (ρ M N).coact, fun _ _ _ _ f g m n => hρ f g (m ⊗ₜ n)⟩
      coassoc := fun M N => @coassoc_apply k C (M ⊗[k] N) _ _ _ _ _ _ (ρ M N)
      counit := fun M N => @lTensor_counit_coact k C (M ⊗[k] N) _ _ _ _ _ _ (ρ M N) }
  have hL : ∀ M N : FGComoduleCat.{u, v, v} k C,
      (ρ M N).coact = externalCoactAlong M N (tensorLawEquiv.symm L).toLinearMap := fun M N =>
    (congrArg (fun L' : TensorLaw k C => L'.family.val M N)
      (tensorLawEquiv.apply_symm_apply L)).symm
  refine ⟨tensorLawEquiv.symm L, hL, fun μ hμ => CoalgHom.linearMapOfClass_injective ?_⟩
  exact (externalCoactAlong_eq_iff _ _).mp fun M N => (hμ M N).symm.trans (hL M N)

/-- The comodule `M ⊗ N` for the tensor product defined by `μ : C ⊗ C → C`. -/
@[implicit_reducible]
noncomputable def lawTensor (μ : C ⊗[k] C →ₗc[k] C) (M N : Type*) [AddCommMonoid M] [Module k M]
    [Comodule k C M] [AddCommMonoid N] [Module k N] [Comodule k C N] : Comodule k C (M ⊗[k] N) :=
  Corestrict μ

theorem lawTensor_coact (μ : C ⊗[k] C →ₗc[k] C) (M N : Type*) [AddCommMonoid M] [Module k M]
    [Comodule k C M] [AddCommMonoid N] [Module k N] [Comodule k C N] :
    (lawTensor μ M N).coact = externalCoactAlong M N μ.toLinearMap := rfl

/-- The associators of vector spaces are morphisms of comodules, for the tensor product defined by
`μ`, if and only if `μ` is associative. -/
theorem assoc_colinear_iff (μ : C ⊗[k] C →ₗc[k] C) :
    (∀ (M N P : FGComoduleCat.{u, v, v} k C) (t : (M ⊗[k] N) ⊗[k] P),
      letI := lawTensor μ M N
      letI := lawTensor μ N P
      externalCoactAlong M (N ⊗[k] P) μ.toLinearMap (TensorProduct.assoc k M N P t) =
        (TensorProduct.assoc k M N P).toLinearMap.rTensor C
          (externalCoactAlong (M ⊗[k] N) P μ.toLinearMap t)) ↔
      ∀ a b c : C, μ (μ (a ⊗ₜ b) ⊗ₜ c) = μ (a ⊗ₜ μ (b ⊗ₜ c)) := by
  have h : (∀ a b c : C, μ (μ (a ⊗ₜ b) ⊗ₜ c) = μ (a ⊗ₜ μ (b ⊗ₜ c))) ↔
      μ.toLinearMap ∘ₗ μ.toLinearMap.lTensor C =
        μ.toLinearMap ∘ₗ μ.toLinearMap.rTensor C ∘ₗ
          (TensorProduct.assoc k C C C).symm.toLinearMap :=
    ⟨fun h => TensorProduct.ext_threefold' fun a b c => (h a b c).symm,
      fun h a b c => (LinearMap.congr_fun h (a ⊗ₜ (b ⊗ₜ c))).symm⟩
  rw [h, ← externalCoactAlong_eq_iff₃]
  refine forall_congr' fun M => forall_congr' fun N => forall_congr' fun P => ?_
  let := lawTensor μ M N
  let := lawTensor μ N P
  rw [← externalCoactAlong_nested_right M N P μ.toLinearMap rfl]
  refine ⟨fun h => LinearMap.ext fun t => ?_, fun h t => ?_⟩
  · obtain ⟨t, rfl⟩ := (TensorProduct.assoc k M N P).surjective t
    rw [← externalCoactAlong_nested_left M N P μ.toLinearMap rfl]
    exact h t
  · rw [externalCoactAlong_nested_left M N P μ.toLinearMap rfl]
    exact LinearMap.congr_fun h _

/-- The symmetries of vector spaces are morphisms of comodules, for the tensor product defined by
`μ`, if and only if `μ` is commutative. -/
theorem comm_colinear_iff (μ : C ⊗[k] C →ₗc[k] C) :
    (∀ (M N : FGComoduleCat.{u, v, v} k C) (t : M ⊗[k] N),
      externalCoactAlong N M μ.toLinearMap (TensorProduct.comm k M N t) =
        (TensorProduct.comm k M N).toLinearMap.rTensor C
          (externalCoactAlong M N μ.toLinearMap t)) ↔
      ∀ a b : C, μ (a ⊗ₜ b) = μ (b ⊗ₜ a) := by
  have h : (∀ a b : C, μ (a ⊗ₜ b) = μ (b ⊗ₜ a)) ↔
      μ.toLinearMap ∘ₗ (TensorProduct.comm k C C).toLinearMap = μ.toLinearMap :=
    ⟨fun h => TensorProduct.ext' fun a b => h b a,
      fun h a b => (LinearMap.congr_fun h (b ⊗ₜ a))⟩
  rw [h, ← externalCoactAlong_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun t => ?_
  rw [externalCoactAlong_comm]
  exact ((TensorProduct.comm k M N).rTensor C).injective.eq_iff

/-- The left unitors of vector spaces are morphisms of comodules, for the unit object `k` with
coaction `r ↦ r ⊗ e`, if and only if `e` is a left unit of `μ`. -/
theorem lid_colinear_iff (μ : C ⊗[k] C →ₗc[k] C) (e : GroupLike k C) :
    (∀ (M : FGComoduleCat.{u, v, v} k C) (t : k ⊗[k] M),
      letI : Comodule k C k := Comodule.groupLike e
      coact (R := k) (C := C) (TensorProduct.lid k M t) =
        (TensorProduct.lid k M).toLinearMap.rTensor C
          (externalCoactAlong k M μ.toLinearMap t)) ↔
      ∀ a : C, μ ((e : C) ⊗ₜ a) = a := by
  let : Comodule k C k := Comodule.groupLike e
  have h : (∀ a : C, μ ((e : C) ⊗ₜ a) = a) ↔
      (LinearMap.id : C →ₗ[k] C) = μ.toLinearMap ∘ₗ TensorProduct.mk k C C (e : C) :=
    ⟨fun h => LinearMap.ext fun a => (h a).symm, fun h a => (LinearMap.congr_fun h a).symm⟩
  rw [h, ← coactAlong_eq_iff]
  refine forall_congr' fun M => ?_
  have key : ∀ (r : k) (m : M), (TensorProduct.lid k M).toLinearMap.rTensor C
      (externalCoactAlong k M μ.toLinearMap (r ⊗ₜ m)) =
        r • coactAlong M (μ.toLinearMap ∘ₗ TensorProduct.mk k C C (e : C)) m := fun r m => by
    rw [externalCoactAlong_tmul, groupLike_coact_apply, coactAlong_apply]
    induction coact (R := k) (C := C) m with
    | add x x' hx hx' => simp only [TensorProduct.tmul_add, map_add, hx, hx', smul_add]
    | tmul m' c => simp [TensorProduct.smul_tmul']
  refine ⟨fun h => LinearMap.ext fun m => ?_, fun h t => ?_⟩
  · have := h (1 ⊗ₜ m)
    rw [key, one_smul, TensorProduct.lid_tmul, one_smul] at this
    rw [coactAlong_id, this]
  · induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul r m => rw [key, ← h, coactAlong_id, TensorProduct.lid_tmul, map_smul]

/-- The right unitors of vector spaces are morphisms of comodules, for the unit object `k` with
coaction `r ↦ r ⊗ e`, if and only if `e` is a right unit of `μ`. -/
theorem rid_colinear_iff (μ : C ⊗[k] C →ₗc[k] C) (e : GroupLike k C) :
    (∀ (M : FGComoduleCat.{u, v, v} k C) (t : M ⊗[k] k),
      letI : Comodule k C k := Comodule.groupLike e
      coact (R := k) (C := C) (TensorProduct.rid k M t) =
        (TensorProduct.rid k M).toLinearMap.rTensor C
          (externalCoactAlong M k μ.toLinearMap t)) ↔
      ∀ a : C, μ (a ⊗ₜ (e : C)) = a := by
  let : Comodule k C k := Comodule.groupLike e
  have h : (∀ a : C, μ (a ⊗ₜ (e : C)) = a) ↔
      (LinearMap.id : C →ₗ[k] C) = μ.toLinearMap ∘ₗ (TensorProduct.mk k C C).flip (e : C) :=
    ⟨fun h => LinearMap.ext fun a => (h a).symm, fun h a => (LinearMap.congr_fun h a).symm⟩
  rw [h, ← coactAlong_eq_iff]
  refine forall_congr' fun M => ?_
  have key : ∀ (m : M) (r : k), (TensorProduct.rid k M).toLinearMap.rTensor C
      (externalCoactAlong M k μ.toLinearMap (m ⊗ₜ r)) =
        r • coactAlong M (μ.toLinearMap ∘ₗ (TensorProduct.mk k C C).flip (e : C)) m :=
    fun m r => by
      rw [externalCoactAlong_tmul, groupLike_coact_apply, coactAlong_apply]
      induction coact (R := k) (C := C) m with
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', smul_add]
      | tmul m' c => simp [TensorProduct.smul_tmul']
  refine ⟨fun h => LinearMap.ext fun m => ?_, fun h t => ?_⟩
  · have := h (m ⊗ₜ 1)
    rw [key, one_smul, TensorProduct.rid_tmul, one_smul] at this
    rw [coactAlong_id, this]
  · induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul m r => rw [key, ← h, coactAlong_id, TensorProduct.rid_tmul, map_smul]

/-- Let `μ` and `ν` be multiplications on `C` and `D` and `f : C → D` a coalgebra map. The
corestriction along `f` of the tensor product `M ⊗ N` defined by `μ` is the tensor product defined
by `ν` of the corestrictions, for all `M` and `N`, if and only if `f` is multiplicative. -/
theorem corestrict_tensor_iff (μ : C ⊗[k] C →ₗc[k] C) (ν : D ⊗[k] D →ₗc[k] D)
    (f : C →ₗc[k] D) :
    (∀ M N : FGComoduleCat.{u, v, v} k C,
      (f.toLinearMap.lTensor (M ⊗[k] N)) ∘ₗ externalCoactAlong M N μ.toLinearMap =
        externalCoactAlong ((FGComoduleCat.corestrict f).obj M) ((FGComoduleCat.corestrict f).obj N)
          ν.toLinearMap) ↔
      ∀ a b : C, f (μ (a ⊗ₜ b)) = ν (f a ⊗ₜ f b) := by
  have h : (∀ a b : C, f (μ (a ⊗ₜ b)) = ν (f a ⊗ₜ f b)) ↔
      f.toLinearMap ∘ₗ μ.toLinearMap =
        ν.toLinearMap ∘ₗ TensorProduct.map f.toLinearMap f.toLinearMap :=
    ⟨fun h => TensorProduct.ext' h, fun h a b => LinearMap.congr_fun h (a ⊗ₜ b)⟩
  rw [h, ← externalCoactAlong_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => ?_
  have hl : f.toLinearMap.lTensor (M ⊗[k] N) ∘ₗ externalCoactAlong M N μ.toLinearMap =
      externalCoactAlong M N (f.toLinearMap ∘ₗ μ.toLinearMap) :=
    LinearMap.ext fun t => lTensor_coactAlong _ _ _ _
  have hr : externalCoactAlong ((FGComoduleCat.corestrict f).obj M)
      ((FGComoduleCat.corestrict f).obj N) ν.toLinearMap =
      externalCoactAlong M N
        (ν.toLinearMap ∘ₗ TensorProduct.map f.toLinearMap f.toLinearMap) :=
    TensorProduct.ext' fun m n => by
      refine Eq.trans ?_ (LinearMap.lTensor_comp_apply _ _ _ _).symm
      exact congrArg (ν.toLinearMap.lTensor (M ⊗[k] N))
        (lTensor_map_tensorTensorTensorComm f.toLinearMap f.toLinearMap _ _).symm
  rw [hl, hr]

end Law

/-! ### Families compatible with the tensor product of a bialgebra -/

section Bialgebra

/-- The diagonal coaction on the tensor product of two comodules over a bialgebra is the contraction
of the external coaction with the multiplication. -/
theorem tensorCoact_eq_externalCoactAlong {R H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] (M N : Type*) [AddCommMonoid M] [Module R M] [Comodule R H M]
    [AddCommMonoid N] [Module R N] [Comodule R H N] :
    tensorCoact (R := R) (C := H) (M := M) (N := N) =
      externalCoactAlong M N (LinearMap.mul' R H) := by
  refine TensorProduct.ext' fun m n => ?_
  rw [tensorCoact_tmul, externalCoactAlong_tmul]
  induction coact (R := R) (C := H) m with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul m' c =>
    induction coact (R := R) (C := H) n with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul n' d => simp

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
variable {A : Type x} [Ring A] [Algebra k A]

/-- A natural family `η_M : M → M ⊗ A` compatible with tensor products and with the unit: on
`M ⊗ N` it is `m ⊗ n ↦ ∑ (m' ⊗ n') ⊗ ab` for `η_M(m) = ∑ m' ⊗ a` and `η_N(n) = ∑ n' ⊗ b`, and it
sends a coinvariant vector `m`, one with coaction `m ⊗ 1`, to `m ⊗ 1`. -/
structure IsTensorFamily (η : NaturalFamily k H A) : Prop where
  /-- Compatibility with tensor products. -/
  tensor : ∀ (M N : FGComoduleCat.{u, v, v} k H) (m : M) (n : N),
    letI := Comodule.tensor k H M N
    η.val (FGComoduleCat.of (M ⊗[k] N)) (m ⊗ₜ[k] n) =
      tensorCombine (C := A) (η.val M m ⊗ₜ η.val N n)
  /-- Compatibility with coinvariant vectors. -/
  unit : ∀ (M : FGComoduleCat.{u, v, v} k H) (m : M),
    coact (R := k) (C := H) m = m ⊗ₜ (1 : H) → η.val M m = m ⊗ₜ (1 : A)

/-- Combining two contractions multiplies the values in `A`. -/
theorem tensorCombine_coactAlong (s : H →ₗ[k] A) (M N : Type*) [AddCommMonoid M] [Module k M]
    [Comodule k H M] [AddCommMonoid N] [Module k N] [Comodule k H N] (m : M) (n : N) :
    tensorCombine (C := A) (coactAlong M s m ⊗ₜ coactAlong N s n) =
      externalCoactAlong M N (LinearMap.mul' k A ∘ₗ TensorProduct.map s s) (m ⊗ₜ n) := by
  rw [externalCoactAlong_tmul, coactAlong_apply, coactAlong_apply]
  induction coact (R := k) (C := H) m with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul m' c =>
    induction coact (R := k) (C := H) n with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul n' d => simp

/-- The contractions with `s : H → A` are compatible with tensor products if and only if `s` is
multiplicative. -/
theorem coactAlong_tensor_iff (s : H →ₗ[k] A) :
    (∀ (M N : FGComoduleCat.{u, v, v} k H) (m : M) (n : N),
      letI := Comodule.tensor k H M N
      coactAlong (M ⊗[k] N) s (m ⊗ₜ[k] n) =
        tensorCombine (C := A) (coactAlong M s m ⊗ₜ coactAlong N s n)) ↔
      ∀ a b : H, s (a * b) = s a * s b := by
  have h : (∀ a b : H, s (a * b) = s a * s b) ↔
      s ∘ₗ LinearMap.mul' k H = LinearMap.mul' k A ∘ₗ TensorProduct.map s s :=
    ⟨fun h => TensorProduct.ext' h, fun h a b => LinearMap.congr_fun h (a ⊗ₜ b)⟩
  rw [h, ← externalCoactAlong_eq_iff]
  refine forall_congr' fun M => forall_congr' fun N => ?_
  let := Comodule.tensor k H M N
  have hs : ∀ (m : M) (n : N), coactAlong (M ⊗[k] N) s (m ⊗ₜ[k] n) =
      externalCoactAlong M N (s ∘ₗ LinearMap.mul' k H) (m ⊗ₜ n) := fun m n => by
    rw [coactAlong_apply, tensor_coact, tensorCoact_eq_externalCoactAlong]
    exact lTensor_coactAlong _ _ _ _
  refine ⟨fun h => TensorProduct.ext' fun m n => ?_, fun h m n => ?_⟩
  · rw [← hs, h, tensorCombine_coactAlong]
  · rw [hs, h, tensorCombine_coactAlong]

/-- The contractions with `s : H → A` fix the coinvariant vectors if and only if `s(1) = 1`. -/
theorem coactAlong_unit_iff (s : H →ₗ[k] A) :
    (∀ (M : FGComoduleCat.{u, v, v} k H) (m : M),
      coact (R := k) (C := H) m = m ⊗ₜ (1 : H) → coactAlong M s m = m ⊗ₜ (1 : A)) ↔
      s 1 = 1 := by
  refine ⟨fun h => ?_, fun h M m hm => by rw [coactAlong_apply, hm, LinearMap.lTensor_tmul, h]⟩
  obtain ⟨N, hN, h1⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) (1 : H)
  let N' : FiniteRegular k H := ⟨N, Subcomodule.mem_finiteSubcomodules.mpr hN⟩
  let e : N := ⟨1, h1⟩
  have he : coact (R := k) (C := H) e = e ⊗ₜ (1 : H) := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (SMulMemClass.subtype N)
      Subtype.val_injective
    rw [Subcomodule.subtype_rTensor_coact, instSelf_coact, Bialgebra.comul_one]
    rfl
  have h2 := h (regularObject N') e he
  have h3 : coactAlong (regularObject N') s e = e ⊗ₜ s 1 :=
    congrArg (s.lTensor N) he
  have h4 := congrArg (fun z => TensorProduct.lid k A ((regularCounit N').rTensor A z))
    (h3.symm.trans h2)
  have h5 : regularCounit N' e = 1 := Bialgebra.counit_one
  have key : ∀ a : A, TensorProduct.lid k A ((regularCounit N').rTensor A (e ⊗ₜ a)) = a :=
    fun a => (congrArg (fun c : k => c • a) h5).trans (one_smul k a)
  exact (key _).symm.trans (h4.trans (key _))

/-- A natural family is compatible with tensor products and the unit if and only if its linear map
is multiplicative and unital. -/
theorem isTensorFamily_iff (s : H →ₗ[k] A) :
    IsTensorFamily (naturalFamilyEquiv s) ↔ (∀ a b : H, s (a * b) = s a * s b) ∧ s 1 = 1 := by
  rw [← coactAlong_tensor_iff, ← coactAlong_unit_iff]
  exact ⟨fun h => ⟨h.tensor, h.unit⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **Tensor families are algebra maps.** For a bialgebra `H` and an algebra `A` over a field, the
natural families `M → M ⊗ A` on the finite-dimensional `H`-comodules that are compatible with tensor
products and with the unit are the algebra maps `f : H → A`, by `m ↦ ∑ m₀ ⊗ f(m₁)`. -/
noncomputable def tensorFamilyEquiv :
    (H →ₐ[k] A) ≃ {η : NaturalFamily k H A // IsTensorFamily η} where
  toFun f := ⟨naturalFamilyEquiv f.toLinearMap,
    (isTensorFamily_iff _).mpr ⟨map_mul f, map_one f⟩⟩
  invFun η :=
    have h := (isTensorFamily_iff (naturalFamilyEquiv.symm η.val)).mp
      (by rw [LinearEquiv.apply_symm_apply]; exact η.property)
    AlgHom.ofLinearMap (naturalFamilyEquiv.symm η.val) h.2 h.1
  left_inv f := AlgHom.toLinearMap_injective (naturalFamilyEquiv.symm_apply_apply f.toLinearMap)
  right_inv η := Subtype.ext (naturalFamilyEquiv.apply_symm_apply η.val)

theorem tensorFamilyEquiv_coe (f : H →ₐ[k] A) (M : FGComoduleCat.{u, v, v} k H) :
    (tensorFamilyEquiv f).val.val M = coactAlong M f.toLinearMap := rfl

end Bialgebra

end LeanPool.ComoduleReconstruction
