/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.BundleSumTotalSpace
public import LeanPool.AtiyahSinger.Topology.ExteriorBundleSum
public import LeanPool.AtiyahSinger.Topology.HermitianMetricPullback
public import LeanPool.AtiyahSinger.Topology.HermitianMetricSum
public import LeanPool.AtiyahSinger.Topology.HermitianSupportedThom
public import LeanPool.AtiyahSinger.Topology.ModelBundleTopology
public import LeanPool.AtiyahSinger.Topology.ThomCutoffNormalization
public import LeanPool.AtiyahSinger.Topology.ThomNaturality
public import LeanPool.AtiyahSinger.Topology.ThomTensorReassociation

/-!
# Exterior symbol comparisons for the supported Thom direct sum

Ordered exterior multiplication preserves the actual graded wedge-minus-contraction symbol.
The bundle comparisons keep these coordinates under pullback and tensor reassociation.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open scoped TensorProduct

/-- Ordered exterior multiplication preserves the graded sum of wedge-minus-contraction symbols.
The second factor acts with the original parity involution on the first factor. -/
theorem exteriorSumTensorMap_symbol {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (dV : Module.Dual ℂ V) (dW : Module.Dual ℂ W) (v : V) (w : W)
    (a : ExteriorAlgebra ℂ V) (b : ExteriorAlgebra ℂ W) :
    ExteriorAlgebra.ι ℂ (v, w) * exteriorSumTensorMap (a ⊗ₜ[ℂ] b) -
        CliffordAlgebra.contractLeft (dV.coprod dW) (exteriorSumTensorMap (a ⊗ₜ[ℂ] b)) =
      exteriorSumTensorMap
        ((ExteriorAlgebra.ι ℂ v * a - CliffordAlgebra.contractLeft dV a) ⊗ₜ[ℂ] b +
          CliffordAlgebra.involute a ⊗ₜ[ℂ]
            (ExteriorAlgebra.ι ℂ w * b - CliffordAlgebra.contractLeft dW b)) := by
  /- The contraction is an odd derivation and commutes with the two inclusions.
  Moving a generator from the second summand past the first exterior factor
  contributes its parity involution. Subtract the contraction identity from the
  wedge identity with the given order; no metric or finite-rank choice enters. -/
  let iV := ExteriorAlgebra.map (LinearMap.inl ℂ V W)
  let iW := ExteriorAlgebra.map (LinearMap.inr ℂ V W)
  let d := dV.coprod dW
  have hcontract_mul (x y : ExteriorAlgebra ℂ (V × W)) :
      CliffordAlgebra.contractLeft d (x * y) =
        CliffordAlgebra.contractLeft d x * y +
          CliffordAlgebra.involute x * CliffordAlgebra.contractLeft d y := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp only [CliffordAlgebra.contractLeft_algebraMap_mul,
        CliffordAlgebra.contractLeft_algebraMap, AlgHom.commutes, zero_mul, zero_add]
    | add x x' hx hx' =>
      simp only [add_mul, map_add, hx, hx']
      abel
    | ι_mul x u hx =>
      rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι_mul, hx, map_mul, CliffordAlgebra.involute_ι]
      simp only [smul_mul_assoc, mul_add, sub_mul, neg_mul, mul_assoc]
      noncomm_ring
  have hcontract_V (x : ExteriorAlgebra ℂ V) :
      CliffordAlgebra.contractLeft d (iV x) =
        iV (CliffordAlgebra.contractLeft dV x) := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
    | ι_mul x u hx =>
      have hι : iV (CliffordAlgebra.ι (0 : QuadraticForm ℂ V) u) =
          CliffordAlgebra.ι (0 : QuadraticForm ℂ (V × W)) (u, 0) :=
        ExteriorAlgebra.map_apply_ι (LinearMap.inl ℂ V W) u
      rw [map_mul, hι, CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hι, hx]
      simp only [d, LinearMap.coprod_apply, map_zero, add_zero]
  have hcontract_W (x : ExteriorAlgebra ℂ W) :
      CliffordAlgebra.contractLeft d (iW x) =
        iW (CliffordAlgebra.contractLeft dW x) := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
    | ι_mul x u hx =>
      have hι : iW (CliffordAlgebra.ι (0 : QuadraticForm ℂ W) u) =
          CliffordAlgebra.ι (0 : QuadraticForm ℂ (V × W)) (0, u) :=
        ExteriorAlgebra.map_apply_ι (LinearMap.inr ℂ V W) u
      rw [map_mul, hι, CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hι, hx]
      simp only [d, LinearMap.coprod_apply, map_zero, zero_add]
  have hinvolute (x : ExteriorAlgebra ℂ V) :
      CliffordAlgebra.involute (iV x) = iV (CliffordAlgebra.involute x) := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | ι_mul x u hx =>
      have hι : iV (CliffordAlgebra.ι (0 : QuadraticForm ℂ V) u) =
          CliffordAlgebra.ι (0 : QuadraticForm ℂ (V × W)) (u, 0) :=
        ExteriorAlgebra.map_apply_ι (LinearMap.inl ℂ V W) u
      simp only [map_mul, hι, CliffordAlgebra.involute_ι, hx, map_neg]
  have hsecond (x : ExteriorAlgebra ℂ V) :
      ExteriorAlgebra.ι ℂ (0, w) * iV x =
        iV (CliffordAlgebra.involute x) * ExteriorAlgebra.ι ℂ (0, w) := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp only [AlgHom.commutes]
      exact (Algebra.commutes r _).symm
    | add x y hx hy =>
      simp only [map_add, mul_add, add_mul, hx, hy]
    | ι_mul x u hx =>
      have hι : iV (CliffordAlgebra.ι (0 : QuadraticForm ℂ V) u) =
          ExteriorAlgebra.ι ℂ (u, 0) :=
        ExteriorAlgebra.map_apply_ι (LinearMap.inl ℂ V W) u
      have hswap : ExteriorAlgebra.ι ℂ (0, w) * ExteriorAlgebra.ι ℂ (u, 0) =
          -(ExteriorAlgebra.ι ℂ (u, 0) * ExteriorAlgebra.ι ℂ (0, w)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (0, w) (u, 0))
      rw [map_mul, hι, ← mul_assoc, hswap, neg_mul, mul_assoc, hx,
        map_mul, CliffordAlgebra.involute_ι, map_mul, map_neg, hι]
      simp only [neg_mul, mul_assoc]
  have hι : ExteriorAlgebra.ι ℂ (v, w) =
      iV (ExteriorAlgebra.ι ℂ v) + iW (ExteriorAlgebra.ι ℂ w) := by
    rw [show (v, w) = (v, 0) + (0, w) from by simp, map_add]
    simp only [iV, iW, ExteriorAlgebra.map_apply_ι, LinearMap.inl_apply,
      LinearMap.inr_apply]
  have hpure (x : ExteriorAlgebra ℂ V) (y : ExteriorAlgebra ℂ W) :
      exteriorSumTensorMap (x ⊗ₜ[ℂ] y) = iV x * iW y := rfl
  rw [map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    map_sub, map_sub, hpure, hpure, hpure, hpure, hpure]
  rw [hcontract_mul, hcontract_V, hcontract_W, hinvolute, hι,
    add_mul, map_mul, map_mul]
  have hs : iW (ExteriorAlgebra.ι ℂ w) * (iV a * iW b) =
      iV (CliffordAlgebra.involute a) * (iW (ExteriorAlgebra.ι ℂ w) * iW b) := by
    rw [show iW (ExteriorAlgebra.ι ℂ w) = ExteriorAlgebra.ι ℂ (0, w) from
      ExteriorAlgebra.map_apply_ι (LinearMap.inr ℂ V W) w]
    change ExteriorAlgebra.ι ℂ (0, w) * (iV a * iW b) =
      iV (CliffordAlgebra.involute a) * (ExteriorAlgebra.ι ℂ (0, w) * iW b)
    rw [← mul_assoc, hsecond, mul_assoc]
  rw [hs]
  noncomm_ring

section ParitySymbol

open Bundle
open scoped TensorProduct

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity

variable {X : Type*} [TopologicalSpace X]
  {E F : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, InnerProductSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

-- Normalize the ordered exterior parity comparison and both reciprocal symbol blocks.
/-- The ordered exterior comparison preserves both original reciprocal symbol blocks. -/
private theorem exists_exteriorParity_sum_symbol_iso :
    let P (i : ZMod 2) := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    let Q (i : ZMod 2) := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i
    let S (i : ZMod 2) := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((E ×ᵇ F) x)) i
    ∃ u₀ : Iso ((fun x ↦ P 0 x ⊗[ℂ] Q 0 x) ×ᵇ (fun x ↦ P 1 x ⊗[ℂ] Q 1 x)) (fun x ↦ S 0 x),
      ∃ u₁ : Iso ((fun x ↦ P 1 x ⊗[ℂ] Q 0 x) ×ᵇ (fun x ↦ P 0 x ⊗[ℂ] Q 1 x)) (fun x ↦ S 1 x),
        ∀ x (v : E x) (w : F x),
          let C := Algebra.lmul ℂ (ExteriorAlgebra ℂ (E x × F x)) (ExteriorAlgebra.ι ℂ (v, w)) -
            CliffordAlgebra.contractLeft ((innerₛₗ ℂ v).coprod (innerₛₗ ℂ w))
          ((S 1 x).subtype.comp (u₁.linearEquiv x).toLinearMap).comp
              (reciprocalTensorSymbol (cliffordSymbolParity v 0) (cliffordSymbolParity v 1)
                (cliffordSymbolParity w 0) (cliffordSymbolParity w 1)) =
            C.comp ((S 0 x).subtype.comp (u₀.linearEquiv x).toLinearMap) ∧
          ((S 0 x).subtype.comp (u₀.linearEquiv x).toLinearMap).comp
              (reciprocalTensorSymbolReverse (cliffordSymbolParity v 0) (cliffordSymbolParity v 1)
                (cliffordSymbolParity w 0) (cliffordSymbolParity w 1)) =
            C.comp ((S 1 x).subtype.comp (u₁.linearEquiv x).toLinearMap) := by
  obtain ⟨u₀, u₁, hu₀, hu₁⟩ := exists_exteriorParity_sum_iso (E := E) (F := F)
  refine ⟨u₀, u₁, ?_⟩
  intro x v w
  dsimp only
  have hE (i : ZMod 2) (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i) :
      (cliffordSymbolParity v i a).val = ExteriorAlgebra.ι ℂ v * a.val -
        CliffordAlgebra.contractLeft (innerₛₗ ℂ v) a.val := rfl
  have hF (i : ZMod 2) (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i) :
      (cliffordSymbolParity w i a).val = ExteriorAlgebra.ι ℂ w * a.val -
        CliffordAlgebra.contractLeft (innerₛₗ ℂ w) a.val := rfl
  have hS (a : ExteriorAlgebra ℂ (E x × F x)) :
      (Algebra.lmul ℂ (ExteriorAlgebra ℂ (E x × F x)) (ExteriorAlgebra.ι ℂ (v, w)) -
        CliffordAlgebra.contractLeft ((innerₛₗ ℂ v).coprod (innerₛₗ ℂ w)) :
          Module.End ℂ (ExteriorAlgebra ℂ (E x × F x))) a =
      ExteriorAlgebra.ι ℂ (v, w) * a -
        CliffordAlgebra.contractLeft ((innerₛₗ ℂ v).coprod (innerₛₗ ℂ w)) a := rfl
  constructor
  all_goals
    apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;> intro a b
  all_goals
    have h := exteriorSumTensorMap_symbol (innerₛₗ ℂ v) (innerₛₗ ℂ w) v w a.val b.val
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
      reciprocalTensorSymbol, reciprocalTensorSymbolReverse,
      LinearMap.prod_apply, Function.prod_apply, LinearMap.coprod_apply, TensorProduct.map_tmul,
      LinearMap.neg_apply, LinearMap.id_apply, map_zero, add_zero, zero_add,
      hu₀, hu₁, map_add, map_neg]
    simp only [hS]
  · erw [hE 0 a, hF 0 b]
    simpa only [CliffordAlgebra.involute_eq_of_mem_even a.property, map_add] using h.symm
  · erw [hE 1 a, hF 1 b, add_comm]
    simpa only [CliffordAlgebra.involute_eq_of_mem_odd a.property,
      TensorProduct.neg_tmul, map_add, map_neg] using h.symm
  · erw [hE 1 a, hF 0 b]
    simpa only [CliffordAlgebra.involute_eq_of_mem_odd a.property,
      TensorProduct.neg_tmul, map_add, map_neg] using h.symm
  · erw [hE 0 a, hF 1 b, add_comm]
    simpa only [CliffordAlgebra.involute_eq_of_mem_even a.property,
      map_add] using h.symm


end ParitySymbol

end AtiyahSinger.ComplexBundle

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

/-- The existing skew Thom convention is the reciprocal convention with the negative reverse. -/
private theorem thomTensorSymbol_eq_reciprocal {A B V : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (d : A →ₗ[ℂ] B) (d' : B →ₗ[ℂ] A) (v : V) :
    thomTensorSymbol d d' v = reciprocalTensorSymbol d (-d')
      (cliffordSymbolParity v 0) (cliffordSymbolParity v 1) ∧
    thomTensorSymbolReverse d d' v = reciprocalTensorSymbolReverse d (-d')
      (cliffordSymbolParity v 0) (cliffordSymbolParity v 1) := by
  constructor <;> apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
    intro a b <;> apply Prod.ext <;> simp [thomTensorSymbol, thomTensorSymbolReverse,
      reciprocalTensorSymbol, reciprocalTensorSymbolReverse, TensorProduct.neg_tmul]

private theorem linearMap_comp_transport
    {A B C D E F : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (a : A →ₗ[ℂ] C) (b : B →ₗ[ℂ] D) (c : C →ₗ[ℂ] E) (d : D →ₗ[ℂ] F)
    (f : A →ₗ[ℂ] B) (g : C →ₗ[ℂ] D) (h : E →ₗ[ℂ] F)
    (hinner : b.comp f = g.comp a) (houter : d.comp g = h.comp c) :
    (d.comp b).comp f = h.comp (c.comp a) := by
  rw [LinearMap.comp_assoc, hinner, ← LinearMap.comp_assoc, houter, LinearMap.comp_assoc]

private theorem thom_sum_symbol_comp_eq
    {A B V W U : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (d : A →ₗ[ℂ] B) (d' : B →ₗ[ℂ] A) (v : V) (w : W) (z : U) :
    let P (i : ZMod 2) := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i
    let Q (i : ZMod 2) := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i
    let R (i : ZMod 2) := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ U) i
    let e := reciprocalTensorSymbol (cliffordSymbolParity v 0) (cliffordSymbolParity v 1)
      (cliffordSymbolParity w 0) (cliffordSymbolParity w 1)
    let e' := reciprocalTensorSymbolReverse (cliffordSymbolParity v 0) (cliffordSymbolParity v 1)
      (cliffordSymbolParity w 0) (cliffordSymbolParity w 1)
    ∀ (u₀ : ((P 0 ⊗[ℂ] Q 0) × (P 1 ⊗[ℂ] Q 1)) ≃ₗ[ℂ] R 0)
      (u₁ : ((P 1 ⊗[ℂ] Q 0) × (P 0 ⊗[ℂ] Q 1)) ≃ₗ[ℂ] R 1),
      (∀ x, u₁ (e x) = cliffordSymbolParity z 0 (u₀ x)) →
      (∀ x, u₀ (e' x) = cliffordSymbolParity z 1 (u₁ x)) →
      let L₀ := (TensorProduct.congr (LinearEquiv.refl ℂ A) u₀).prodCongr
        (TensorProduct.congr (LinearEquiv.refl ℂ B) u₁)
      let L₁ := (TensorProduct.congr (LinearEquiv.refl ℂ B) u₀).prodCongr
        (TensorProduct.congr (LinearEquiv.refl ℂ A) u₁)
      ((gradedTensorAssocEquiv B A (P 0) (P 1) (Q 0) (Q 1)).trans L₁).toLinearMap.comp
        (thomTensorSymbol (thomTensorSymbol d d' v) (-(thomTensorSymbolReverse d d' v)) w) =
      (thomTensorSymbol d d' z).comp
        ((gradedTensorAssocEquiv A B (P 0) (P 1) (Q 0) (Q 1)).trans L₀).toLinearMap := by
  intro P Q R e e' u₀ u₁ h₀ h₁
  let L₀ := (TensorProduct.congr (LinearEquiv.refl ℂ A) u₀).prodCongr
    (TensorProduct.congr (LinearEquiv.refl ℂ B) u₁)
  let L₁ := (TensorProduct.congr (LinearEquiv.refl ℂ B) u₀).prodCongr
    (TensorProduct.congr (LinearEquiv.refl ℂ A) u₁)
  have houter : L₁.toLinearMap.comp (reciprocalTensorSymbol d (-d') e e') =
      (reciprocalTensorSymbol d (-d') (cliffordSymbolParity z 0)
        (cliffordSymbolParity z 1)).comp L₀.toLinearMap :=
    reciprocalTensorSymbol_natural d (-d') e e' d (-d')
      (cliffordSymbolParity z 0) (cliffordSymbolParity z 1)
      LinearMap.id LinearMap.id u₀.toLinearMap u₁.toLinearMap
      (fun _ ↦ rfl) (fun _ ↦ rfl) h₀ h₁
  have hassoc := reciprocalTensorSymbol_assoc A B (P 0) (P 1) (Q 0) (Q 1) d (-d')
    (cliffordSymbolParity v 0) (cliffordSymbolParity v 1)
    (cliffordSymbolParity w 0) (cliffordSymbolParity w 1)
  let k₀ := (gradedTensorAssocEquiv A B (P 0) (P 1) (Q 0) (Q 1)).toLinearMap
  let k₁ := (gradedTensorAssocEquiv B A (P 0) (P 1) (Q 0) (Q 1)).toLinearMap
  let d₀ := thomTensorSymbol d d' v
  let d₁ := thomTensorSymbolReverse d d' v
  let w₀ := cliffordSymbolParity w 0
  let w₁ := cliffordSymbolParity w 1
  have hd₀ := (thomTensorSymbol_eq_reciprocal d d' v).1
  have hd₁ := (thomTensorSymbol_eq_reciprocal d d' v).2
  have hw := (thomTensorSymbol_eq_reciprocal d₀ (-d₁) w).1
  have hw' : thomTensorSymbol d₀ (-d₁) w = reciprocalTensorSymbol d₀ d₁ w₀ w₁ :=
    hw.trans (congrArg (fun f ↦ reciprocalTensorSymbol d₀ f w₀ w₁) (neg_neg d₁))
  have hz := (thomTensorSymbol_eq_reciprocal d d' z).1
  let u := reciprocalTensorSymbol d (-d') e e'
  have hinner : k₁.comp (thomTensorSymbol d₀ (-d₁) w) = u.comp k₀ :=
    (congrArg (k₁.comp ·) hw').trans
      ((congrArg (k₁.comp ·)
        (congrArg₂ (fun f g ↦ reciprocalTensorSymbol f g w₀ w₁) hd₀ hd₁)).trans hassoc)
  have houtput : L₁.toLinearMap.comp u =
      (thomTensorSymbol d d' z).comp L₀.toLinearMap :=
    houter.trans (congrArg (fun f ↦ f.comp L₀.toLinearMap) hz.symm)
  exact linearMap_comp_transport k₀ k₁ L₀.toLinearMap L₁.toLinearMap
    (thomTensorSymbol d₀ (-d₁) w) u (thomTensorSymbol d d' z) hinner houtput

private theorem exists_graded_tensor_assoc_followed_by_sum_iso
    {X : Type*} [TopologicalSpace X] (J K : FiniteBundle X)
    (P₀ P₁ Q₀ Q₁ S₀ S₁ : X → Type*)
    [∀ x, AddCommGroup (P₀ x)] [∀ x, Module ℂ (P₀ x)]
    [∀ x, AddCommGroup (P₁ x)] [∀ x, Module ℂ (P₁ x)]
    [∀ x, AddCommGroup (Q₀ x)] [∀ x, Module ℂ (Q₀ x)]
    [∀ x, AddCommGroup (Q₁ x)] [∀ x, Module ℂ (Q₁ x)]
    [∀ x, AddCommGroup (S₀ x)] [∀ x, Module ℂ (S₀ x)]
    [∀ x, AddCommGroup (S₁ x)] [∀ x, Module ℂ (S₁ x)]
    [TopologicalSpace (TotalSpace Unit P₀)] [IsFiniteRank P₀]
    [TopologicalSpace (TotalSpace Unit P₁)] [IsFiniteRank P₁]
    [TopologicalSpace (TotalSpace Unit Q₀)] [IsFiniteRank Q₀]
    [TopologicalSpace (TotalSpace Unit Q₁)] [IsFiniteRank Q₁]
    [TopologicalSpace (TotalSpace Unit S₀)]
    [TopologicalSpace (TotalSpace Unit S₁)]
    (u₀ : Iso ((fun x ↦ P₀ x ⊗[ℂ] Q₀ x) ×ᵇ (fun x ↦ P₁ x ⊗[ℂ] Q₁ x)) S₀)
    (u₁ : Iso ((fun x ↦ P₁ x ⊗[ℂ] Q₀ x) ×ᵇ (fun x ↦ P₀ x ⊗[ℂ] Q₁ x)) S₁) :
    let A := fun x ↦ (J.Fiber x ⊗[ℂ] P₀ x) × (K.Fiber x ⊗[ℂ] P₁ x)
    let B := fun x ↦ (K.Fiber x ⊗[ℂ] P₀ x) × (J.Fiber x ⊗[ℂ] P₁ x)
    ∃ R : Iso (fun x ↦ (A x ⊗[ℂ] Q₀ x) × (B x ⊗[ℂ] Q₁ x))
        (fun x ↦ (J.Fiber x ⊗[ℂ] S₀ x) × (K.Fiber x ⊗[ℂ] S₁ x)),
      ∀ x, R.linearEquiv x =
        (gradedTensorAssocEquiv (J.Fiber x) (K.Fiber x) (P₀ x) (P₁ x) (Q₀ x) (Q₁ x)).trans
          ((TensorProduct.congr (LinearEquiv.refl ℂ (J.Fiber x)) (u₀.linearEquiv x)).prodCongr
            (TensorProduct.congr (LinearEquiv.refl ℂ (K.Fiber x)) (u₁.linearEquiv x))) := by
  let data := exists_graded_tensor_assoc_iso J.Fiber K.Fiber P₀ P₁ Q₀ Q₁
  let g := data.choose
  let l := ((Iso.refl J.Fiber).tensor u₀).sum ((Iso.refl K.Fiber).tensor u₁)
  refine ⟨g.trans l, fun x ↦ ?_⟩
  exact congrArg (fun e ↦ e.trans (l.linearEquiv x)) (data.choose_spec x)

private theorem conjugated_symbol_comp
    {A B C D : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    (d : A →ₗ[ℂ] B) (e : C →ₗ[ℂ] D)
    (u u' : A ≃ₗ[ℂ] C) (v v' : B ≃ₗ[ℂ] D)
    (hu : u = u') (hv : v = v')
    (h : v'.toLinearMap.comp d = e.comp u'.toLinearMap) :
    v.toLinearMap.comp d = e.comp u.toLinearMap := by
  subst u'
  subst v'
  exact h

private theorem exists_thom_sum_symbol_iso_of_parity
    {Y : Type*} [TopologicalSpace Y] {V W U : Y → Type*}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℂ (V y)]
    [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℂ (W y)]
    [∀ y, NormedAddCommGroup (U y)] [∀ y, InnerProductSpace ℂ (U y)]
    [TopologicalSpace (TotalSpace Unit V)] [IsFiniteRank V]
    [TopologicalSpace (TotalSpace Unit W)] [IsFiniteRank W]
    [TopologicalSpace (TotalSpace Unit U)]
    (J K : FiniteBundle Y) (lift : ∀ y, V y → W y → U y) :
    let P (i : ZMod 2) : Y → Type _ := fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (V y)) i
    let Q (i : ZMod 2) : Y → Type _ := fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W y)) i
    let S (i : ZMod 2) : Y → Type _ := fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (U y)) i
    ∀ (u₀ : Iso ((fun y ↦ P 0 y ⊗[ℂ] Q 0 y) ×ᵇ (fun y ↦ P 1 y ⊗[ℂ] Q 1 y)) (S 0))
      (u₁ : Iso ((fun y ↦ P 1 y ⊗[ℂ] Q 0 y) ×ᵇ (fun y ↦ P 0 y ⊗[ℂ] Q 1 y)) (S 1)),
      (∀ y (v : V y) (w : W y) a, u₁.linearEquiv y
        (reciprocalTensorSymbol (cliffordSymbolParity v 0) (cliffordSymbolParity v 1)
          (cliffordSymbolParity w 0) (cliffordSymbolParity w 1) a) =
        cliffordSymbolParity (lift y v w) 0 (u₀.linearEquiv y a)) →
      (∀ y (v : V y) (w : W y) a, u₀.linearEquiv y
        (reciprocalTensorSymbolReverse (cliffordSymbolParity v 0) (cliffordSymbolParity v 1)
          (cliffordSymbolParity w 0) (cliffordSymbolParity w 1) a) =
        cliffordSymbolParity (lift y v w) 1 (u₁.linearEquiv y a)) →
    let A := fun x ↦ (J.Fiber x ⊗[ℂ] P 0 x) × (K.Fiber x ⊗[ℂ] P 1 x)
    let B := fun x ↦ (K.Fiber x ⊗[ℂ] P 0 x) × (J.Fiber x ⊗[ℂ] P 1 x)
    Nonempty { maps :
      Iso (fun x ↦ (A x ⊗[ℂ] Q 0 x) × (B x ⊗[ℂ] Q 1 x))
        (fun x ↦ (J.Fiber x ⊗[ℂ] S 0 x) × (K.Fiber x ⊗[ℂ] S 1 x)) ×
      Iso (fun x ↦ (B x ⊗[ℂ] Q 0 x) × (A x ⊗[ℂ] Q 1 x))
        (fun x ↦ (K.Fiber x ⊗[ℂ] S 0 x) × (J.Fiber x ⊗[ℂ] S 1 x)) //
        ∀ x (d : J.Fiber x →ₗ[ℂ] K.Fiber x) (d' : K.Fiber x →ₗ[ℂ] J.Fiber x)
          (v : V x) (w : W x),
          (maps.2.linearEquiv x).toLinearMap.comp
            (thomTensorSymbol (thomTensorSymbol d d' v) (-(thomTensorSymbolReverse d d' v)) w) =
          (thomTensorSymbol d d' (lift x v w)).comp (maps.1.linearEquiv x).toLinearMap } := by
  intro P Q S u₀ u₁ h₀ h₁ A B
  let source :=
    exists_graded_tensor_assoc_followed_by_sum_iso J K (P 0) (P 1) (Q 0) (Q 1) (S 0) (S 1) u₀ u₁
  let target :=
    exists_graded_tensor_assoc_followed_by_sum_iso K J (P 0) (P 1) (Q 0) (Q 1) (S 0) (S 1) u₀ u₁
  let R₀ := source.choose
  let R₁ := target.choose
  have hg₀ := source.choose_spec
  have hg₁ := target.choose_spec
  refine ⟨⟨(R₀, R₁), ?_⟩⟩
  intro x d d' v w
  exact conjugated_symbol_comp
    (thomTensorSymbol (thomTensorSymbol d d' v) (-(thomTensorSymbolReverse d d' v)) w)
    (thomTensorSymbol d d' (lift x v w))
    (R₀.linearEquiv x) _ (R₁.linearEquiv x) _ (hg₀ x) (hg₁ x)
    (thom_sum_symbol_comp_eq d d' v w (lift x v w)
      (u₀.linearEquiv x) (u₁.linearEquiv x) (h₀ x v w) (h₁ x v w))

-- Normalize the ordered tensor reassociation of the same two native Thom symbols.
omit [LocallyCompactSpace X] [T2Space X] in
/-- Ordered tensor reassociation identifies the same two Thom symbols in the native topologies. -/
theorem exists_thom_sum_symbol_iso (hE : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (J K : FiniteBundle X) :
    let := fun x ↦ (hE.toCore x).toNormedAddCommGroup
    let := fun x ↦ InnerProductSpace.ofCore (hE.toCore x).toCore
    let := fun x ↦ (hF.toCore x).toNormedAddCommGroup
    let := fun x ↦ InnerProductSpace.ofCore (hF.toCore x).toCore
    let := fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup
    let := fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup.toSeminormedAddCommGroup
    let := fun x ↦ InnerProductSpace.ofCore ((hE.sum hF).toCore x).toCore
    let P (i : ZMod 2) : X → Type _ := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    let Q (i : ZMod 2) : X → Type _ := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i
    let S (i : ZMod 2) : X → Type _ := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((E ×ᵇ F) x)) i
    let A := fun x ↦ (J.Fiber x ⊗[ℂ] P 0 x) × (K.Fiber x ⊗[ℂ] P 1 x)
    let B := fun x ↦ (K.Fiber x ⊗[ℂ] P 0 x) × (J.Fiber x ⊗[ℂ] P 1 x)
    Nonempty { maps :
      Iso (fun x ↦ (A x ⊗[ℂ] Q 0 x) × (B x ⊗[ℂ] Q 1 x))
        (fun x ↦ (J.Fiber x ⊗[ℂ] S 0 x) × (K.Fiber x ⊗[ℂ] S 1 x)) ×
      Iso (fun x ↦ (B x ⊗[ℂ] Q 0 x) × (A x ⊗[ℂ] Q 1 x))
        (fun x ↦ (K.Fiber x ⊗[ℂ] S 0 x) × (J.Fiber x ⊗[ℂ] S 1 x)) //
        ∀ x (d : J.Fiber x →ₗ[ℂ] K.Fiber x) (d' : K.Fiber x →ₗ[ℂ] J.Fiber x)
          (v : E x) (w : F x),
          (maps.2.linearEquiv x).toLinearMap.comp
            (thomTensorSymbol (thomTensorSymbol d d' v) (-(thomTensorSymbolReverse d d' v)) w) =
          (thomTensorSymbol d d' ((v, w) : (E ×ᵇ F) x)).comp
            (maps.1.linearEquiv x).toLinearMap } := by
  intro normE innerE normF innerF normSum seminormSum innerSum P Q S A B
  let := normE
  let := innerE
  let := normF
  let := innerF
  let := normSum
  let := seminormSum
  let := innerSum
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
    exteriorParityTopology (E := E) i
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Q i)) :=
    exteriorParityTopology (E := F) i
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (S i)) :=
    exteriorParityTopology (E := E ×ᵇ F) i
  let (i : ZMod 2) : IsFiniteRank (P i) := isFiniteRank_exteriorParity (E := E) i
  let (i : ZMod 2) : IsFiniteRank (Q i) := isFiniteRank_exteriorParity (E := F) i
  let (i : ZMod 2) : IsFiniteRank (S i) := isFiniteRank_exteriorParity (E := E ×ᵇ F) i
  let exterior := exists_exteriorParity_sum_symbol_iso (E := E) (F := F)
  let u₀ := exterior.choose
  let u₁ := exterior.choose_spec.choose
  have hu := exterior.choose_spec.choose_spec
  refine exists_thom_sum_symbol_iso_of_parity J K
    (fun x v w ↦ ((v, w) : (E ×ᵇ F) x)) u₀ u₁ ?_ ?_
  · intro x v w a
    apply Subtype.ext
    exact LinearMap.congr_fun (hu x v w).1 a
  · intro x v w a
    apply Subtype.ext
    exact LinearMap.congr_fun (hu x v w).2 a

private theorem exists_iterated_pullback_tensorSum_comparison {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(Y, X)) (q : C(Z, Y)) (A B P Q : X → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    [∀ x, AddCommGroup (P x)] [∀ x, Module ℂ (P x)]
    [TopologicalSpace (TotalSpace Unit P)] [IsFiniteRank P]
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℂ (Q x)]
    [TopologicalSpace (TotalSpace Unit Q)] [IsFiniteRank Q]
    (topologyP : TopologicalSpace (TotalSpace Unit (p *ᵖ P)))
    (topologyQ : TopologicalSpace (TotalSpace Unit (p *ᵖ Q)))
    (hP : topologyP = Pullback.TotalSpace.topologicalSpace Unit P p)
    (hQ : topologyQ = Pullback.TotalSpace.topologicalSpace Unit Q p) :
    let := topologyP
    let := topologyQ
    ∃ N : Iso (q *ᵖ fun y ↦ ((p *ᵖ A) y ⊗[ℂ] (p *ᵖ P) y) ×
          ((p *ᵖ B) y ⊗[ℂ] (p *ᵖ Q) y))
        ((p.comp q) *ᵖ fun x ↦ (A x ⊗[ℂ] P x) × (B x ⊗[ℂ] Q x)),
      ∀ (z : Z) (w : (A (p (q z)) ⊗[ℂ] P (p (q z))) ×
          (B (p (q z)) ⊗[ℂ] Q (p (q z)))), N.linearEquiv z w = w := by
  subst topologyP
  subst topologyQ
  intro _ _
  let comparison := tensorSum_pullback_comparison (E := A) (F := P) (G := B) (H := Q) p
  let Target := fun x ↦ (A x ⊗[ℂ] P x) × (B x ⊗[ℂ] Q x)
  let N := (comparison.choose.pullback q).trans (pullbackCompIso (E := Target) p q)
  refine ⟨N, fun z w ↦ ?_⟩
  exact (pullbackCompIso_apply (E := Target) p q z _).trans (comparison.choose_spec (q z) w)

/-- The native direct-sum topology for the two exterior parity tensor factors. -/
@[instance_reducible] def exteriorTensorSumTopology
    {Y : Type*} [TopologicalSpace Y] (A B F : Y → Type*)
    [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)] [TopologicalSpace (TotalSpace Unit B)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)] [TopologicalSpace (TotalSpace Unit F)]
    :
    let P (i : ZMod 2) (y : Y) : Type _ := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F y)) i
    TopologicalSpace (TotalSpace Unit (fun y ↦ (A y ⊗[ℂ] P 0 y) × (B y ⊗[ℂ] P 1 y))) := by
  intro P
  let t₀ := @tensorTopology Y _ A _ _ _ (P 0) _ _ (exteriorParityTopology (E := F) 0)
  let t₁ := @tensorTopology Y _ B _ _ _ (P 1) _ _ (exteriorParityTopology (E := F) 1)
  exact @sumTopology Y _ t₀ _ t₁

/-- The tensor-sum comparison preserving the original vectors on native exterior parity fibers. -/
def PullbackExteriorTensorSum
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(Y, X)) (q : C(Z, Y)) (A B F : X → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit A)]
    [TopologicalSpace (TotalSpace Unit B)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F] : Prop :=
  let R (i : ZMod 2) : X → Type _ := fun x ↦
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i
  let R' (i : ZMod 2) : Y → Type _ := p *ᵖ (R i)
  let := isFiniteRank_pullback (E := F) p
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (R i)) :=
    exteriorParityTopology (E := F) i
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (R' i)) :=
    exteriorParityTopology (E := p *ᵖ F) i
  ∃ N : Iso (q *ᵖ fun y ↦ ((p *ᵖ A) y ⊗[ℂ] R' 0 y) × ((p *ᵖ B) y ⊗[ℂ] R' 1 y))
      ((p.comp q) *ᵖ fun x ↦ (A x ⊗[ℂ] R 0 x) × (B x ⊗[ℂ] R 1 x)),
    ∀ (z : Z) (w : (A (p (q z)) ⊗[ℂ] R 0 (p (q z))) ×
        (B (p (q z)) ⊗[ℂ] R 1 (p (q z)))), N.linearEquiv z w = w

/-- Reassociate the tensor sum over the native exterior parity of a pulled-back bundle. -/
theorem exists_pullbackExteriorTensorSum
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(Y, X)) (q : C(Z, Y)) (A B F : X → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F] :
    PullbackExteriorTensorSum p q A B F := by
  delta PullbackExteriorTensorSum
  intro R R' _ topology nativeTopology
  let rankEven : IsFiniteRank (R 0) := isFiniteRank_exteriorParity (E := F) 0
  let rankOdd : IsFiniteRank (R 1) := isFiniteRank_exteriorParity (E := F) 1
  have htopology (i : ZMod 2) : nativeTopology i =
      @Pullback.TotalSpace.topologicalSpace X Unit (R i) Y p _ (topology i) := by
    exact exteriorParityTopology_pullback_eq F p i
  let topologyEven : TopologicalSpace (TotalSpace Unit (p *ᵖ (R 0))) := nativeTopology 0
  let topologyOdd : TopologicalSpace (TotalSpace Unit (p *ᵖ (R 1))) := nativeTopology 1
  exact @exists_iterated_pullback_tensorSum_comparison X Y Z _ _ _
    p q A B (R 0) (R 1) _ _ _ _ _ _ _ _ _ _ (topology 0) rankEven _ _ (topology 1) rankOdd
    topologyEven topologyOdd (htopology 0) (htopology 1)

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
