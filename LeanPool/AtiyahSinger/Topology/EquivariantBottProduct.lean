/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.EquivariantBottRepresentation
public import LeanPool.AtiyahSinger.Topology.EquivariantKExternalProduct
public import LeanPool.AtiyahSinger.Topology.EquivariantRepresentationNaturality
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod

/-!
# Ordered direct sums and the actual equivariant Bott external product

Public module ID: M1758.

ASI I, p.494, equation (2.6), uses the ordered graded exterior identification
for V followed by W. The map below is literally multiplication of the two
exterior inclusion maps, on the original tensor carrier. Its target is the
native Hilbert direct sum `WithLp 2 (V × W)`, not the maximum-norm product.

The Bott comparison pulls this exact sum's original SG class back along the
standard continuous complex-linear identification from V times W. The other
side is the existing equivariant support external product with its reciprocal
cutoffs. The proof records their common-control normalization and the sign on
the odd-odd source summand; it does not equate positive reciprocal matrices
with SG's negative-square graded matrix without that comparison.

Compactness of the group comes from the external-product API. Both representation
spaces may have dimension zero. The comparison uses the ordered exterior tensor
identification, its equivariant graded symbol formula and a common-control homotopy.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open ComplexBundle
open scoped TensorProduct


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  [DistribMulAction G W] [SMulCommClass G ℂ W] [ContinuousSMul G W]

/-- The native diagonal action is continuous in the actual Hilbert direct-sum topology. -/
instance equivariantWithLpProdContinuousSMul : ContinuousSMul G (WithLp 2 (V × W)) where
  continuous_smul := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℂ V W
    have h : Continuous (fun z : G × WithLp 2 (V × W) ↦ z.1 • e z.2) :=
      continuous_fst.smul (e.continuous.comp continuous_snd)
    exact (e.symm.continuous.comp h).congr (fun z ↦ by rfl)

/-- The ordered exterior tensor map multiplies the actual two inclusion maps, V before W. -/
def exteriorTensorToSum :
    ExteriorAlgebra ℂ V ⊗[ℂ] ExteriorAlgebra ℂ W →ₗ[ℂ]
      ExteriorAlgebra ℂ (WithLp 2 (V × W)) :=
  let e := (WithLp.linearEquiv 2 ℂ (V × W)).symm
  TensorProduct.lift ((LinearMap.mul ℂ (ExteriorAlgebra ℂ (WithLp 2 (V × W)))).compl₁₂
    (ExteriorAlgebra.map (e.toLinearMap.comp (LinearMap.inl ℂ V W))).toLinearMap
    (ExteriorAlgebra.map (e.toLinearMap.comp (LinearMap.inr ℂ V W))).toLinearMap)

private theorem exteriorMap_mem_evenOdd {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (l : M →ₗ[ℂ] N)
    (s : ZMod 2) (x : ExteriorAlgebra ℂ M)
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ M) s) :
    ExteriorAlgebra.map l x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ N) s := by
  have hrange : (LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm ℂ M))).map
      (ExteriorAlgebra.map l).toLinearMap ≤
        LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm ℂ N)) := by
    rintro _ ⟨y, ⟨v, rfl⟩, rfl⟩
    exact ⟨l v, (ExteriorAlgebra.map_apply_ι l v).symm⟩
  have hparity : (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ M) s).map
      (ExteriorAlgebra.map l).toLinearMap ≤
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ N) s := by
    simp only [CliffordAlgebra.evenOdd, Submodule.map_iSup, Submodule.map_pow]
    exact iSup_mono (fun n ↦ pow_le_pow_left hrange n.val)
  exact (Submodule.map_le_iff_le_comap.mp hparity) hx

-- Keep the original section hypotheses although this algebraic proof needs fewer.
omit [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] [ContinuousSMul G V] [ContinuousSMul G W] in
/-- The actual exterior tensor map is an equivariant graded isomorphism intertwining SG symbols. -/
theorem exteriorTensorToSum_properties :
    Function.Bijective (exteriorTensorToSum (V := V) (W := W)) ∧
    (∀ (g : G) (a : ExteriorAlgebra ℂ V ⊗[ℂ] ExteriorAlgebra ℂ W),
      exteriorTensorToSum
        (TensorProduct.map
          (ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ V g)).toLinearMap
          (ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ W g)).toLinearMap a) =
        ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ (WithLp 2 (V × W)) g)
          (exteriorTensorToSum a)) ∧
    (∀ (i j : ZMod 2) (a : ExteriorAlgebra ℂ V) (b : ExteriorAlgebra ℂ W),
      a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i →
      b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) j →
      exteriorTensorToSum (a ⊗ₜ[ℂ] b) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (WithLp 2 (V × W))) (i + j)) ∧
    (∀ (v : V) (w : W) (a : ExteriorAlgebra ℂ V) (b : ExteriorAlgebra ℂ W),
      cliffordSymbol (WithLp.toLp 2 (v, w)) (exteriorTensorToSum (a ⊗ₜ[ℂ] b)) =
        exteriorTensorToSum
          ((cliffordSymbol v a) ⊗ₜ[ℂ] b +
            (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ V)) a) ⊗ₜ[ℂ]
              (cliffordSymbol w b))) := by
  /- Stage 1: the displayed map sends a tensor b to exterior_inl(a) wedge
  exterior_inr(b), in that order. The standard exterior basis of the sum is
  obtained by first taking the ordered V vectors and then the W vectors.
  Hence this specified map is bijective. Equivalently specialize mathlib's
  graded Clifford prodEquiv to the two zero forms, then use the actual
  WithLp linear identification. No arbitrary equal-dimensional equivalence
  is selected and no ungraded algebra-product assertion is being made.
  Stage 2: both inclusion maps commute with the original diagonal action.
  Functoriality of ExteriorAlgebra.map gives exactly the stated equivariance
  on pure tensors and then on all tensors. Multiplication adds exterior
  degrees, proving the same parity statement in the fixed evenOdd submodules.
  Stage 3: wedge by (v,w) is wedge(v) tensor one plus the first-factor
  grading involution tensor wedge(w). Because the WithLp inner product is
  the orthogonal sum of the original two metrics, contraction satisfies the
  identical graded Leibniz formula. Subtract contraction from wedge in both
  factors. This gives the displayed exact SG intertwining identity, with
  its negative square and its actual involute sign, in both parities. -/
  classical
  let S := WithLp 2 (V × W)
  let e : (V × W) ≃ₗ[ℂ] S := (WithLp.linearEquiv 2 ℂ (V × W)).symm
  let f : V →ₗ[ℂ] S := e.toLinearMap.comp (LinearMap.inl ℂ V W)
  let k : W →ₗ[ℂ] S := e.toLinearMap.comp (LinearMap.inr ℂ V W)
  let F := ExteriorAlgebra.map f
  let K := ExteriorAlgebra.map k
  have happly (a : ExteriorAlgebra ℂ V) (b : ExteriorAlgebra ℂ W) :
      exteriorTensorToSum (a ⊗ₜ[ℂ] b) = F a * K b := rfl
  -- The specified multiplication map is the underlying map of the graded Clifford equivalence.
  let q : ((0 : QuadraticForm ℂ V).prod (0 : QuadraticForm ℂ W)).IsometryEquiv
      (0 : QuadraticForm ℂ S) :=
    { e with map_app' := fun x ↦ by simp [QuadraticMap.prod_apply] }
  let B : ExteriorAlgebra ℂ V ⊗[ℂ] ExteriorAlgebra ℂ W ≃ₗ[ℂ] ExteriorAlgebra ℂ S :=
    (GradedTensorProduct.of ℂ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V))
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W))).trans
      ((CliffordAlgebra.prodEquiv (0 : QuadraticForm ℂ V)
        (0 : QuadraticForm ℂ W)).symm.toLinearEquiv.trans
          (CliffordAlgebra.equivOfIsometry q).toLinearEquiv)
  have hF : (CliffordAlgebra.map q.toIsometry).comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl (0 : QuadraticForm ℂ V)
        (0 : QuadraticForm ℂ W))) = F := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp [F, f, q, e]
    rfl
  have hK : (CliffordAlgebra.map q.toIsometry).comp
      (CliffordAlgebra.map (QuadraticMap.Isometry.inr (0 : QuadraticForm ℂ V)
        (0 : QuadraticForm ℂ W))) = K := by
    apply ExteriorAlgebra.hom_ext
    ext w
    simp [K, k, q, e]
    rfl
  have hB : B.toLinearMap = exteriorTensorToSum (V := V) (W := W) := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change CliffordAlgebra.map q.toIsometry
      (CliffordAlgebra.toProd (0 : QuadraticForm ℂ V) (0 : QuadraticForm ℂ W)
        (a ᵍ⊗ₜ b)) = F a * K b
    simp only [CliffordAlgebra.toProd, GradedTensorProduct.lift_tmul, map_mul]
    exact congrArg₂ (· * ·) (AlgHom.congr_fun hF a) (AlgHom.congr_fun hK b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hB ▸ B.bijective
  · intro g a
    have hFcomm : (ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ S g)).comp F =
        F.comp (ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ V g)) := by
      apply ExteriorAlgebra.hom_ext
      ext v
      simp only [F, AlgHom.comp_toLinearMap, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
        Function.comp_apply, ExteriorAlgebra.map_apply_ι, DistribSMul.toLinearMap_apply]
      congr 1
      apply WithLp.ofLp_injective 2
      change (g • v, g • (0 : W)) = (g • v, 0)
      rw [smul_zero]
    have hKcomm : (ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ S g)).comp K =
        K.comp (ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ W g)) := by
      apply ExteriorAlgebra.hom_ext
      ext w
      simp only [K, AlgHom.comp_toLinearMap, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
        Function.comp_apply, ExteriorAlgebra.map_apply_ι, DistribSMul.toLinearMap_apply]
      congr 1
      apply WithLp.ofLp_injective 2
      change (g • (0 : V), g • w) = (0, g • w)
      rw [smul_zero]
    -- Naturality holds on pure tensors and then on their linear span.
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, happly, map_mul]
      exact congrArg₂ (· * ·) (AlgHom.congr_fun hFcomm a).symm
        (AlgHom.congr_fun hKcomm b).symm
  · intro i j a b ha hb
    -- Each inclusion preserves degree, and multiplication adds the original parities.
    rw [happly]
    exact SetLike.mul_mem_graded
      (exteriorMap_mem_evenOdd f i a ha) (exteriorMap_mem_evenOdd k j b hb)
  · intro v w a b
    -- Contraction is natural for the pulled covector, before identifying the two metrics.
    have hcontractMap {M N : Type} [AddCommGroup M] [Module ℂ M]
        [AddCommGroup N] [Module ℂ N] (l : M →ₗ[ℂ] N)
        (d : Module.Dual ℂ N) (x : ExteriorAlgebra ℂ M) :
        CliffordAlgebra.contractLeft d (ExteriorAlgebra.map l x) =
          ExteriorAlgebra.map l (CliffordAlgebra.contractLeft (d.comp l) x) := by
      induction x using CliffordAlgebra.left_induction with
      | algebraMap r => simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
          map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | ι_mul x m hx =>
        rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
          CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
          ExteriorAlgebra.map_apply_ι, hx]
        rfl
    -- The graded Leibniz rule comes from the original contraction recurrence on vectors.
    have hcontractMul (d : Module.Dual ℂ S) (x y : ExteriorAlgebra ℂ S) :
        CliffordAlgebra.contractLeft d (x * y) =
          CliffordAlgebra.contractLeft d x * y +
            CliffordAlgebra.involute x * CliffordAlgebra.contractLeft d y := by
      induction x using CliffordAlgebra.left_induction with
      | algebraMap r =>
        simp only [CliffordAlgebra.contractLeft_algebraMap, zero_mul, zero_add,
          AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap_mul]
      | add x z hx hz =>
        simp only [add_mul, map_add, hx, hz]
        abel
      | ι_mul x m hx =>
        rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
          CliffordAlgebra.contractLeft_ι_mul, map_mul CliffordAlgebra.involute,
          CliffordAlgebra.involute_ι, hx]
        simp only [sub_mul, smul_mul_assoc, mul_add, neg_mul, mul_assoc]
        abel
    have hinvolute : CliffordAlgebra.involute.comp F =
        F.comp CliffordAlgebra.involute := by
      apply ExteriorAlgebra.hom_ext
      ext x
      simp [F]
    have hinvolute_apply : CliffordAlgebra.involute (F a) =
        F (CliffordAlgebra.involute a) := AlgHom.congr_fun hinvolute a
    -- Moving a vector past a multivector introduces exactly the parity involution.
    have hcomm (x : S) (y : ExteriorAlgebra ℂ S) :
        ExteriorAlgebra.ι ℂ x * y = CliffordAlgebra.involute y * ExteriorAlgebra.ι ℂ x := by
      induction y using CliffordAlgebra.left_induction with
      | algebraMap r =>
        rw [AlgHom.commutes]
        exact (Algebra.commutes r (ExteriorAlgebra.ι ℂ x)).symm
      | add y z hy hz => simp only [mul_add, map_add, add_mul, hy, hz]
      | ι_mul y z hy =>
        have hanti := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) x z)
        rw [← mul_assoc, hanti, neg_mul, mul_assoc, hy, map_mul,
          CliffordAlgebra.involute_ι]
        simp only [neg_mul, mul_assoc]
    let s : S := WithLp.toLp 2 (v, w)
    have hsplit : s = f v + k w := by
      apply WithLp.ofLp_injective 2
      change (v, w) = (v + 0, 0 + w)
      simp
    have hleft : (innerₛₗ ℂ s).comp f = innerₛₗ ℂ v := by
      ext x
      change inner ℂ v x + inner ℂ w 0 = inner ℂ v x
      simp
    have hright : (innerₛₗ ℂ s).comp k = innerₛₗ ℂ w := by
      ext y
      change inner ℂ v 0 + inner ℂ w y = inner ℂ w y
      simp
    have hcontractF : contraction s (F a) = F (contraction v a) := by
      exact (hcontractMap f (innerₛₗ ℂ s) a).trans (congrArg F (by rw [hleft]; rfl))
    have hcontractK : contraction s (K b) = K (contraction w b) := by
      exact (hcontractMap k (innerₛₗ ℂ s) b).trans (congrArg K (by rw [hright]; rfl))
    have hwedge : ExteriorAlgebra.ι ℂ s * (F a * K b) =
        F (exteriorMultiplication v a) * K b +
          F (CliffordAlgebra.involute a) * K (exteriorMultiplication w b) := by
      change ExteriorAlgebra.ι ℂ s * (F a * K b) =
        F (ExteriorAlgebra.ι ℂ v * a) * K b +
          F (CliffordAlgebra.involute a) * K (ExteriorAlgebra.ι ℂ w * b)
      rw [hsplit, map_add, add_mul, ← mul_assoc (ExteriorAlgebra.ι ℂ (k w)), hcomm (k w) (F a),
        hinvolute_apply, map_mul F, map_mul K,
        ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      simp only [mul_assoc]
    -- Subtract the two graded identities, retaining SG's wedge-minus-contraction convention.
    rw [map_add, happly, happly, happly]
    change exteriorMultiplication s (F a * K b) - contraction s (F a * K b) =
      F (exteriorMultiplication v a - contraction v a) * K b +
        F (CliffordAlgebra.involute a) * K (exteriorMultiplication w b - contraction w b)
    change ExteriorAlgebra.ι ℂ s * (F a * K b) -
      CliffordAlgebra.contractLeft (innerₛₗ ℂ s) (F a * K b) = _
    rw [hwedge, hcontractMul]
    change _ - (contraction s (F a) * K b +
      CliffordAlgebra.involute (F a) * contraction s (K b)) = _
    rw [hcontractF, hcontractK, hinvolute_apply, map_sub F, map_sub K]
    noncomm_ring

variable (hV : ∀ (g : G) (u v : V), inner ℂ (g • u) (g • v) = inner ℂ u v)
  (hW : ∀ (g : G) (u v : W), inner ℂ (g • u) (g • v) = inner ℂ u v)
  [CompactSpace G]

attribute [local instance] ComplexBundle.sumTopology ComplexBundle.isFiniteRank_sum
  ComplexBundle.tensorTopology ComplexBundle.isFiniteRank_tensor
  ComplexBundle.isFiniteRank_pullback ComplexBundle.sectionModule
  exteriorAlgebra_finiteDimensional
open Bundle
open scoped unitInterval

private theorem tensorProdRight_symm_summands {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] :
    (∀ (a : A) (b : B), (TensorProduct.prodRight ℂ ℂ A B C).symm (a ⊗ₜ[ℂ] b, 0) =
      a ⊗ₜ[ℂ] (b, 0)) ∧
    (∀ (a : A) (c : C), (TensorProduct.prodRight ℂ ℂ A B C).symm (0, a ⊗ₜ[ℂ] c) =
      a ⊗ₜ[ℂ] (0, c)) := by
  constructor
  · intro a b
    simpa only [TensorProduct.tmul_zero] using
      TensorProduct.prodRight_symm_tmul ℂ ℂ A B C a b (0 : C)
  · intro a c
    simpa only [TensorProduct.tmul_zero] using
      TensorProduct.prodRight_symm_tmul ℂ ℂ A B C a (0 : B) c

private theorem tensorProdRight_symm_zero_pair {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] :
    (TensorProduct.prodRight ℂ ℂ A B C).symm (0, 0) = 0 :=
  (TensorProduct.prodRight ℂ ℂ A B C).symm.map_zero

private theorem tensorProdLeft_symm_summands {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] :
    (∀ (a : A) (c : C), (TensorProduct.prodLeft ℂ ℂ A B C).symm (a ⊗ₜ[ℂ] c, 0) =
      (a, 0) ⊗ₜ[ℂ] c) ∧
    (∀ (b : B) (c : C), (TensorProduct.prodLeft ℂ ℂ A B C).symm (0, b ⊗ₜ[ℂ] c) =
      (0, b) ⊗ₜ[ℂ] c) := by
  constructor
  · intro a c
    simpa only [TensorProduct.zero_tmul] using
      TensorProduct.prodLeft_symm_tmul ℂ ℂ A B C a (0 : B) c
  · intro b c
    simpa only [TensorProduct.zero_tmul] using
      TensorProduct.prodLeft_symm_tmul ℂ ℂ A B C (0 : A) b c

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem exists_exteriorParityTensorEquiv :
    let PV := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
    let PW := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
    let PS := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (WithLp 2 (V × W)))
    ∃ L₀ : ((PV 0 ⊗[ℂ] PW 0) × (PV 1 ⊗[ℂ] PW 1)) ≃ₗ[ℂ] PS 0,
      ∃ L₁ : ((PV 1 ⊗[ℂ] PW 0) × (PV 0 ⊗[ℂ] PW 1)) ≃ₗ[ℂ] PS 1,
        (∀ z, (L₀ z).val = exteriorTensorToSum
          (TensorProduct.map (PV 0).subtype (PW 0).subtype z.1 +
            TensorProduct.map (PV 1).subtype (PW 1).subtype z.2)) ∧
        ∀ z, (L₁ z).val = exteriorTensorToSum
          (TensorProduct.map (PV 1).subtype (PW 0).subtype z.1 +
            TensorProduct.map (PV 0).subtype (PW 1).subtype z.2) := by
  classical
  let PV := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
  let PW := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
  let PS := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (WithLp 2 (V × W)))
  let T (i j : ZMod 2) : (PV i ⊗[ℂ] PW j) →ₗ[ℂ]
      ExteriorAlgebra ℂ V ⊗[ℂ] ExteriorAlgebra ℂ W :=
    TensorProduct.map (PV i).subtype (PW j).subtype
  let F := exteriorTensorToSum (V := V) (W := W)
  let _ : ContinuousSMul PUnit.{1} V :=
    ⟨by simpa using (continuous_snd : Continuous (Prod.snd : PUnit.{1} × V → V))⟩
  let _ : ContinuousSMul PUnit.{1} W :=
    ⟨by simpa using (continuous_snd : Continuous (Prod.snd : PUnit.{1} × W → W))⟩
  have hF := exteriorTensorToSum_properties (G := PUnit.{1}) (V := V) (W := W)
  have hgrade (i j : ZMod 2) (z : PV i ⊗[ℂ] PW j) :
      F (T i j z) ∈ PS (i + j) := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' =>
      simpa only [map_add] using (PS (i + j)).add_mem hz hz'
    | tmul a b => exact hF.2.2.1 i j a.val b.val a.property b.property
  let M₀ := F.comp ((T 0 0).coprod (T 1 1))
  let M₁ := F.comp ((T 1 0).coprod (T 0 1))
  have hM₀ (z : (PV 0 ⊗[ℂ] PW 0) × (PV 1 ⊗[ℂ] PW 1)) : M₀ z ∈ PS 0 := by
    simpa only [M₀, LinearMap.comp_apply, LinearMap.coprod_apply, map_add] using
      (PS 0).add_mem (hgrade 0 0 z.1) (hgrade 1 1 z.2)
  have hM₁ (z : (PV 1 ⊗[ℂ] PW 0) × (PV 0 ⊗[ℂ] PW 1)) : M₁ z ∈ PS 1 := by
    simpa only [M₁, LinearMap.comp_apply, LinearMap.coprod_apply, map_add] using
      (PS 1).add_mem (hgrade 1 0 z.1) (hgrade 0 1 z.2)
  let J₀ := M₀.codRestrict (PS 0) hM₀
  let J₁ := M₁.codRestrict (PS 1) hM₁
  -- Decompose both original factors, distribute their tensor product, and retain its order.
  let dV : (PV 0 × PV 1) ≃ₗ[ℂ] ExteriorAlgebra ℂ V :=
    Submodule.prodEquivOfIsCompl _ _ (CliffordAlgebra.evenOdd_isCompl _)
  let dW : (PW 0 × PW 1) ≃ₗ[ℂ] ExteriorAlgebra ℂ W :=
    Submodule.prodEquivOfIsCompl _ _ (CliffordAlgebra.evenOdd_isCompl _)
  let dS : (PS 0 × PS 1) ≃ₗ[ℂ] ExteriorAlgebra ℂ (WithLp 2 (V × W)) :=
    Submodule.prodEquivOfIsCompl _ _ (CliffordAlgebra.evenOdd_isCompl _)
  let R : (((PV 0 ⊗[ℂ] PW 0) × (PV 1 ⊗[ℂ] PW 1)) ×
      ((PV 1 ⊗[ℂ] PW 0) × (PV 0 ⊗[ℂ] PW 1))) ≃ₗ[ℂ]
        (((PV 0 ⊗[ℂ] PW 0) × (PV 0 ⊗[ℂ] PW 1)) ×
          ((PV 1 ⊗[ℂ] PW 0) × (PV 1 ⊗[ℂ] PW 1))) :=
    { toFun z := ((z.1.1, z.2.2), (z.2.1, z.1.2))
      invFun z := ((z.1.1, z.2.2), (z.2.1, z.1.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let D := R.trans
    (((TensorProduct.prodRight ℂ ℂ (PV 0) (PW 0) (PW 1)).symm.prodCongr
        (TensorProduct.prodRight ℂ ℂ (PV 1) (PW 0) (PW 1)).symm).trans
      ((TensorProduct.prodLeft ℂ ℂ (PV 0) (PV 1) (PW 0 × PW 1)).symm.trans
        (TensorProduct.congr dV dW)))
  let B := LinearEquiv.ofBijective F hF.1
  have hwhole : dS.toLinearMap.comp (J₀.prodMap J₁) = B.toLinearMap.comp D.toLinearMap := by
    apply LinearMap.prod_ext <;> apply LinearMap.prod_ext <;>
      apply TensorProduct.ext' <;> intro x y
    all_goals
      simp [J₀, J₁, M₀, M₁, T, B, D, R, dV, dW, dS, TensorProduct.congr_tmul,
        tensorProdRight_symm_summands.1, tensorProdRight_symm_summands.2,
        tensorProdRight_symm_zero_pair,
        tensorProdLeft_symm_summands.1, tensorProdLeft_symm_summands.2]
  have hjoint : Function.Bijective (J₀.prodMap J₁) := by
    have hcomp := B.bijective.comp D.bijective
    change Function.Bijective (B.toLinearMap.comp D.toLinearMap) at hcomp
    rw [← hwhole] at hcomp
    exact (Function.Bijective.of_comp_iff' dS.bijective (J₀.prodMap J₁)).mp hcomp
  -- The full graded equivalence is block diagonal, so each actual parity map is bijective.
  have h₀ : Function.Bijective J₀ := by
    constructor
    · intro x y h
      have heq : J₀.prodMap J₁ (x, 0) = J₀.prodMap J₁ (y, 0) := Prod.ext h rfl
      exact congrArg Prod.fst (hjoint.injective heq)
    · intro z
      obtain ⟨x, hx⟩ := hjoint.surjective (z, 0)
      exact ⟨x.1, congrArg Prod.fst hx⟩
  have h₁ : Function.Bijective J₁ := by
    constructor
    · intro x y h
      have heq : J₀.prodMap J₁ (0, x) = J₀.prodMap J₁ (0, y) := Prod.ext rfl h
      exact congrArg Prod.snd (hjoint.injective heq)
    · intro z
      obtain ⟨x, hx⟩ := hjoint.surjective (0, z)
      exact ⟨x.2, congrArg Prod.snd hx⟩
  exact ⟨LinearEquiv.ofBijective J₀ h₀, LinearEquiv.ofBijective J₁ h₁,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem weightedReciprocalBlock_bijective (v : V) (w : W) (a b t : I)
    (hoff : (2 < ‖v‖ ∧ a = 1) ∨ (2 < ‖w‖ ∧ b = 1)) :
    let av : ℝ := (1 - (t : ℝ)) * a + t
    let bv : ℝ := (1 - (t : ℝ)) * a / ‖v‖ ^ 2 + t
    let aw : ℝ := (1 - (t : ℝ)) * b + t
    let bw : ℝ := (1 - (t : ℝ)) * b / ‖w‖ ^ 2 + t
    Function.Bijective (reciprocalTensorSymbol
      ((av : ℂ) • cliffordSymbolParity v 0)
      (-(bv : ℂ) • cliffordSymbolParity v 1)
      ((aw : ℂ) • cliffordSymbolParity w 0)
      (-(bw : ℂ) • cliffordSymbolParity w 1)) := by
  dsimp only
  -- The two original SG squares supply the scalar products in either direction.
  have pairSquare {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (z : E) (α β : ℝ) :
      (-(β : ℂ) • cliffordSymbolParity z 1).comp
          ((α : ℂ) • cliffordSymbolParity z 0) =
        ((α * β * ‖z‖ ^ 2 : ℝ) : ℂ) • LinearMap.id ∧
      ((α : ℂ) • cliffordSymbolParity z 0).comp
          (-(β : ℂ) • cliffordSymbolParity z 1) =
        ((α * β * ‖z‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
    have h₀ (x : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ E) 0) :
        cliffordSymbolParity z 1 (cliffordSymbolParity z 0 x) =
          -(‖z‖ ^ 2 : ℂ) • x := by
      apply Subtype.ext
      exact LinearMap.congr_fun (cliffordSymbol_sq z) x.val
    have h₁ (x : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ E) 1) :
        cliffordSymbolParity z 0 (cliffordSymbolParity z 1 x) =
          -(‖z‖ ^ 2 : ℂ) • x := by
      apply Subtype.ext
      exact LinearMap.congr_fun (cliffordSymbol_sq z) x.val
    constructor <;> apply LinearMap.ext <;> intro x
    · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_smul, h₀, smul_smul]
      congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_smul, h₁, smul_smul]
      congr 1
      push_cast
      ring
  let A (c : I) : ℝ := (1 - (t : ℝ)) * c + t
  let B (c : I) (r : ℝ) : ℝ := (1 - (t : ℝ)) * c / r ^ 2 + t
  let R (c : I) (r : ℝ) : ℝ := A c * B c r * r ^ 2
  have hA (c : I) : 0 ≤ A c :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) c.property.1) t.property.1
  have hB (c : I) (r : ℝ) : 0 ≤ B c r :=
    add_nonneg (div_nonneg
      (mul_nonneg (sub_nonneg.mpr t.property.2) c.property.1) (sq_nonneg r)) t.property.1
  have hR (c : I) (r : ℝ) : 0 ≤ R c r :=
    mul_nonneg (mul_nonneg (hA c) (hB c r)) (sq_nonneg r)
  -- Off a radius-two ball its cutoff is one, so its summand is strictly positive at all times.
  have hpositive (r : ℝ) (hr : 2 < r) : 0 < R 1 r := by
    have hrpos : 0 < r ^ 2 := sq_pos_of_pos (lt_trans (by norm_num) hr)
    have ha : A 1 = 1 := by simp [A]
    dsimp only [R]
    rw [ha, one_mul]
    apply mul_pos _ hrpos
    by_cases ht : (t : ℝ) = 0
    · simp [B, ht, hrpos]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      exact add_pos_of_nonneg_of_pos
        (div_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (by simp)) hrpos.le) htpos
  have hsum : 0 < R a ‖v‖ + R b ‖w‖ := by
    rcases hoff with ⟨hv, rfl⟩ | ⟨hw, rfl⟩
    · exact add_pos_of_pos_of_nonneg (hpositive ‖v‖ hv) (hR b ‖w‖)
    · exact add_pos_of_nonneg_of_pos (hR a ‖v‖) (hpositive ‖w‖ hw)
  have hne : (R a ‖v‖ : ℂ) + (R b ‖w‖ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hsum)
  exact (reciprocalTensorSymbolEquiv _ _ _ _ (R a ‖v‖) (R b ‖w‖)
    (pairSquare v (A a) (B a ‖v‖)).1 (pairSquare v (A a) (B a ‖v‖)).2
    (pairSquare w (A b) (B b ‖w‖)).1 (pairSquare w (A b) (B b ‖w‖)).2 hne).bijective

private def constantTensorHom {X Y Z E F H : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : C(X × Y, Z)) (L : E ⊗[ℂ] F →ₗ[ℂ] H) :
    letI := modelTopology E (Bundle.Trivial X E)
    letI := modelTopology F (Bundle.Trivial Y F)
    letI := modelTopology H (Bundle.Trivial Z H)
    Hom (fun z : X × Y ↦ ((ContinuousMap.fst : C(X × Y, X)) *ᵖ (Bundle.Trivial X E)) z
      ⊗[ℂ] ((ContinuousMap.snd : C(X × Y, Y)) *ᵖ (Bundle.Trivial Y F)) z)
      (f *ᵖ (Bundle.Trivial Z H)) := by
  let := modelTopology E (Bundle.Trivial X E)
  let := modelTopology F (Bundle.Trivial Y F)
  let := modelTopology H (Bundle.Trivial Z H)
  let A := ((ContinuousMap.fst : C(X × Y, X)) *ᵖ (Bundle.Trivial X E))
  let B := ((ContinuousMap.snd : C(X × Y, Y)) *ᵖ (Bundle.Trivial Y F))
  let eE := (unitTotalHomeomorph E (Bundle.Trivial X E)).trans
    (Bundle.Trivial.homeomorphProd X E)
  let eF := (unitTotalHomeomorph F (Bundle.Trivial Y F)).trans
    (Bundle.Trivial.homeomorphProd Y F)
  let eH := (unitTotalHomeomorph H (Bundle.Trivial Z H)).trans
    (Bundle.Trivial.homeomorphProd Z H)
  have hE : Continuous (fun z : TotalSpace Unit A ↦ (z.snd : E)) :=
    eE.continuous.snd.comp
      (Pullback.continuous_lift Unit (Bundle.Trivial X E) ContinuousMap.fst)
  have hF : Continuous (fun z : TotalSpace Unit B ↦ (z.snd : F)) :=
    eF.continuous.snd.comp
      (Pullback.continuous_lift Unit (Bundle.Trivial Y F) ContinuousMap.snd)
  let l : E →ₗ[ℂ] F →L[ℂ] H :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (TensorProduct.curry L)
  have hl : Continuous (fun z : E × F ↦ L (z.1 ⊗ₜ[ℂ] z.2)) :=
    (l.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd
  refine { linearMap _ := L, continuous_total := ?_ }
  -- The tensor topology is final for its finite-sum maps, including the empty sum.
  apply continuous_iSup_dom.mpr
  intro m
  apply continuous_coinduced_dom.mpr
  let D := TotalSpace Unit (fun z : X × Y ↦ (Fin m → A z) × (Fin m → B z))
  let : TopologicalSpace D := TopologicalSpace.induced
    (fun z : D ↦ (z.proj,
      (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit A)),
      (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit B)))) inferInstance
  have hc : Continuous (fun z : D ↦ (z.proj,
      (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit A)),
      (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit B)))) := continuous_induced_dom
  have hs : Continuous (fun z : D ↦ ∑ i : Fin m, L (z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i)) := by
    apply continuous_finsetSum
    intro i _
    exact hl.comp ((hE.comp ((continuous_apply i).comp hc.snd.fst)).prodMk
      (hF.comp ((continuous_apply i).comp hc.snd.snd)))
  rw [(inducing_pullbackTotalSpaceEmbedding Unit (Bundle.Trivial Z H) f).continuous_iff]
  have hout := hc.fst.prodMk (eH.symm.continuous.comp
    ((f.continuous.comp hc.fst).prodMk hs))
  apply hout.congr
  intro z
  change (z.proj, eH.symm (f z.proj, ∑ i, L (z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i))) =
    (z.proj, eH.symm (f z.proj, L (∑ i, z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i)))
  rw [map_sum]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem exteriorParityTensorEquiv_symbol :
    let PV := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
    let PW := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
    let PS := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (WithLp 2 (V × W)))
    ∀ (L₀ : ((PV 0 ⊗[ℂ] PW 0) × (PV 1 ⊗[ℂ] PW 1)) ≃ₗ[ℂ] PS 0)
      (L₁ : ((PV 1 ⊗[ℂ] PW 0) × (PV 0 ⊗[ℂ] PW 1)) ≃ₗ[ℂ] PS 1),
      (∀ z, (L₀ z).val = exteriorTensorToSum
        (TensorProduct.map (PV 0).subtype (PW 0).subtype z.1 +
          TensorProduct.map (PV 1).subtype (PW 1).subtype z.2)) →
      (∀ z, (L₁ z).val = exteriorTensorToSum
        (TensorProduct.map (PV 1).subtype (PW 0).subtype z.1 +
          TensorProduct.map (PV 0).subtype (PW 1).subtype z.2)) →
      ∀ (v : V) (w : W) z,
        L₁ (reciprocalTensorSymbol (cliffordSymbolParity v 0) (-cliffordSymbolParity v 1)
          (cliffordSymbolParity w 0) (-cliffordSymbolParity w 1) z) =
        cliffordSymbolParity (WithLp.toLp 2 (v, w)) 0 (L₀ (z.1, -z.2)) := by
  intro PV PW PS L₀ L₁ h₀ h₁ v w
  let _ : ContinuousSMul PUnit.{1} V :=
    ⟨by simpa using (continuous_snd : Continuous (Prod.snd : PUnit.{1} × V → V))⟩
  let _ : ContinuousSMul PUnit.{1} W :=
    ⟨by simpa using (continuous_snd : Continuous (Prod.snd : PUnit.{1} × W → W))⟩
  have hF := (exteriorTensorToSum_properties (G := PUnit.{1}) (V := V) (W := W)).2.2.2
  have hv (i : ZMod 2) (x : PV i) : (cliffordSymbolParity v i x).val =
      cliffordSymbol v x.val := rfl
  have hw (i : ZMod 2) (x : PW i) : (cliffordSymbolParity w i x).val =
      cliffordSymbol w x.val := rfl
  have hmap : L₁.toLinearMap.comp
      (reciprocalTensorSymbol (cliffordSymbolParity v 0) (-cliffordSymbolParity v 1)
        (cliffordSymbolParity w 0) (-cliffordSymbolParity w 1)) =
      (cliffordSymbolParity (WithLp.toLp 2 (v, w)) 0).comp
        (L₀.toLinearMap.comp ((LinearMap.id).prodMap (-LinearMap.id))) := by
    apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;> intro x y
    · apply Subtype.ext
      change (L₁ _).val = cliffordSymbol _ (L₀ _).val
      rw [h₁, h₀]
      simpa only [reciprocalTensorSymbol, LinearMap.prod_apply, Function.prod,
        LinearMap.coprod_apply, LinearMap.inl_apply, LinearMap.id_apply,
        LinearMap.prodMap_apply, LinearMap.neg_apply, map_zero, map_add,
        TensorProduct.map_tmul, Submodule.subtype_apply, hv, hw, neg_zero, add_zero, zero_add,
        CliffordAlgebra.involute_eq_of_mem_even x.property] using (hF v w x.val y.val).symm
    · apply Subtype.ext
      change (L₁ _).val = cliffordSymbol _ (L₀ _).val
      rw [h₁, h₀]
      have h := congrArg Neg.neg (hF v w x.val y.val)
      simp only [reciprocalTensorSymbol, LinearMap.prod_apply, Function.prod,
        LinearMap.coprod_apply, LinearMap.inr_apply, LinearMap.id_apply,
        LinearMap.prodMap_apply, LinearMap.neg_apply, map_zero, map_add, map_neg,
        TensorProduct.map_tmul, Submodule.subtype_apply, hv, hw, zero_add,
        TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_add, neg_neg,
        CliffordAlgebra.involute_eq_of_mem_odd x.property] at h ⊢
      exact (add_comm _ _).trans h.symm
  intro z
  exact LinearMap.congr_fun hmap z

private def combineHom {X : Type} [TopologicalSpace X] (E F : FiniteBundle X)
    (f g : Hom E.Fiber F.Fiber) (r s : C(X, ℂ)) : Hom E.Fiber F.Fiber := by
  let p : C(TotalSpace Unit E.Fiber, X) := ⟨fun z ↦ z.proj, continuous_proj⟩
  let := isFiniteRank_pullback (E := F.Fiber) p
  have hf : Continuous (fun z : TotalSpace Unit E.Fiber ↦
      (⟨z, f.linearMap z.proj z.snd⟩ : TotalSpace Unit (p *ᵖ F.Fiber))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit F.Fiber p).continuous_iff]
    exact continuous_id.prodMk f.continuous_total
  have hg : Continuous (fun z : TotalSpace Unit E.Fiber ↦
      (⟨z, g.linearMap z.proj z.snd⟩ : TotalSpace Unit (p *ᵖ F.Fiber))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit F.Fiber p).continuous_iff]
    exact continuous_id.prodMk g.continuous_total
  refine { linearMap z := r z • f.linearMap z + s z • g.linearMap z
           continuous_total := ?_ }
  exact (Pullback.continuous_lift Unit F.Fiber p).comp
    (continuous_add_section (p *ᵖ F.Fiber) _ _
      (continuous_smul_section _ (r.comp p) _ hf)
      (continuous_smul_section _ (s.comp p) _ hg))

private def blockHom {X : Type} [TopologicalSpace X] (E₀ E₁ F₀ F₁ : FiniteBundle X)
    (d : Hom E₀.Fiber E₁.Fiber) (d' : Hom E₁.Fiber E₀.Fiber)
    (e : Hom F₀.Fiber F₁.Fiber) (e' : Hom F₁.Fiber F₀.Fiber) :
    Hom ((E₀.tensor F₀).sum (E₁.tensor F₁)).Fiber
      ((E₁.tensor F₀).sum (E₀.tensor F₁)).Fiber := by
  let source := (E₀.tensor F₀).sum (E₁.tensor F₁)
  let upper := combineHom source (E₁.tensor F₀)
    ((d.tensor (Hom.id _)).comp sumFst) (((Hom.id _).tensor e').comp sumSnd)
    (ContinuousMap.const _ 1) (ContinuousMap.const _ (-1))
  let lower := combineHom source (E₀.tensor F₁)
    (((Hom.id _).tensor e).comp sumFst) ((d'.tensor (Hom.id _)).comp sumSnd)
    (ContinuousMap.const _ 1) (ContinuousMap.const _ 1)
  refine { linearMap z := reciprocalTensorSymbol
              (d.linearMap z) (d'.linearMap z) (e.linearMap z) (e'.linearMap z)
           continuous_total := ?_ }
  apply continuous_induced_rng.mpr
  apply (upper.continuous_total.prodMk lower.continuous_total).congr
  intro z
  apply Prod.ext <;> apply congrArg (TotalSpace.mk z.proj)
  · simp only [upper, combineHom, ContinuousMap.const_apply, one_smul, neg_one_smul]
    rfl
  · simp only [lower, combineHom, ContinuousMap.const_apply, one_smul]
    rfl

private def cliffordParityHom (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (α : ℂ) (i : ZMod 2) :
    letI := exteriorAlgebraNormedAddCommGroup V
    letI := exteriorAlgebraNormedSpace V
    let P := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
    letI := modelTopology (P i) (Bundle.Trivial V (P i))
    letI := modelTopology (P (i + 1)) (Bundle.Trivial V (P (i + 1)))
    Hom (Bundle.Trivial V (P i)) (Bundle.Trivial V (P (i + 1))) := by
  let := exteriorAlgebraNormedAddCommGroup V
  let := exteriorAlgebraNormedSpace V
  let P := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
  let := modelTopology (P i) (Bundle.Trivial V (P i))
  let := modelTopology (P (i + 1)) (Bundle.Trivial V (P (i + 1)))
  let u := (unitTotalHomeomorph (P i) (Bundle.Trivial V (P i))).trans
    (Bundle.Trivial.homeomorphProd V (P i))
  let v := (unitTotalHomeomorph (P (i + 1)) (Bundle.Trivial V (P (i + 1)))).trans
    (Bundle.Trivial.homeomorphProd V (P (i + 1)))
  have h := (continuous_const (y := α)).smul
    ((continuous_cliffordSymbolParity i).comp u.continuous)
  exact { linearMap z := α • cliffordSymbolParity z i
          continuous_total := v.symm.continuous.comp (u.continuous.fst.prodMk h) }

private theorem exteriorCutoff_parity (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : C(V, I)) (hzero : ρ 0 = 0) :
    letI := exteriorAlgebraNormedAddCommGroup V
    letI := exteriorAlgebraNormedSpace V
    let P := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
    letI := modelTopology (P 0) (Bundle.Trivial V (P 0))
    letI := modelTopology (P 1) (Bundle.Trivial V (P 1))
    ∀ v : V,
      (exteriorBottTriple V).cutoffLinearMap ρ v = (ρ v : ℂ) • cliffordSymbolParity v 0 ∧
      (exteriorBottTriple V).inverse.cutoffLinearMap ρ v =
        -((ρ v : ℝ) / ‖v‖ ^ 2 : ℂ) • cliffordSymbolParity v 1 := by
  let := exteriorAlgebraNormedAddCommGroup V
  let := exteriorAlgebraNormedSpace V
  let P := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
  let := modelTopology (P 0) (Bundle.Trivial V (P 0))
  let := modelTopology (P 1) (Bundle.Trivial V (P 1))
  dsimp only
  intro v
  by_cases hv : v = 0
  · subst v
    simp [CompactSupportTriple.cutoffLinearMap, CompactSupportTriple.inverse,
      exteriorBottTriple, hzero]
  · have houtside : v ∉ (exteriorBottTriple V).control := by
      simpa only [exteriorBottTriple, Set.mem_singleton_iff] using hv
    have houtsideInverse : v ∉ (exteriorBottTriple V).inverse.control := houtside
    constructor
    · apply LinearMap.ext
      intro x
      exact (exteriorBottTriple V).cutoffLinearMap_apply_of_not_mem ρ v houtside x
    · apply LinearMap.ext
      intro x
      refine ((exteriorBottTriple V).inverse.cutoffLinearMap_apply_of_not_mem
        ρ v houtsideInverse x).trans ?_
      apply Subtype.ext
      change (ρ v : ℂ) •
        ((cliffordSymbolParityEquiv v hv 0).symm x : ExteriorAlgebra ℂ V) =
          (-((ρ v : ℝ) / ‖v‖ ^ 2 : ℂ)) • cliffordSymbol v x.val
      rw [cliffordSymbolParityEquiv_symm_apply]
      simp only [smul_smul, div_eq_mul_inv, mul_neg]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem exists_invariantRadialCutoff {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E]
    (action_preserves_inner : ∀ (g : G) (u v : E), inner ℂ (g • u) (g • v) = inner ℂ u v) :
    ∃ cutoff : C(E, I),
      (∀ v ∈ Metric.ball 0 1, cutoff v = 0) ∧
      (∀ v ∉ Metric.closedBall 0 2, cutoff v = 1) ∧
      (∀ (g : G) (v : E), cutoff (g • v) = cutoff v) ∧
      (∀ (g : G) (v : E), g • v ∈ Metric.closedBall 0 2 ↔ v ∈ Metric.closedBall 0 2) := by
  have normInvariant (g : G) (v : E) : ‖g • v‖ = ‖v‖ := by
    have h := congrArg Complex.re (action_preserves_inner g v v)
    have hLeft : (inner ℂ (g • v) (g • v)).re = ‖g • v‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hRight : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hLeft, hRight] at h
    nlinarith [norm_nonneg (g • v), norm_nonneg v]
  let cutoff : C(E, I) := ⟨fun v ↦ Set.projIcc 0 1 zero_le_one (‖v‖ - 1),
    continuous_projIcc.comp (continuous_norm.sub continuous_const)⟩
  refine ⟨cutoff, ?_, ?_, ?_, ?_⟩
  · intro v hv
    apply projIcc_eq_zero.mpr
    have hv' : ‖v‖ < 1 := by simpa using hv
    linarith
  · intro v hv
    apply projIcc_eq_one.mpr
    have hv' : 2 < ‖v‖ := by simpa using hv
    linarith
  · intro g v
    change Set.projIcc 0 1 zero_le_one (‖g • v‖ - 1) = _
    rw [normInvariant]
    rfl
  · intro g v
    simp only [Metric.mem_closedBall, dist_zero_right, normInvariant]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [ContinuousSMul G V] [ContinuousSMul G W] in
private theorem exteriorParityTensorEquiv_equivariant {i j k j' k' : ZMod 2} :
    let PV := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
    let PW := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
    let PS := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (WithLp 2 (V × W)))
    ∀ (L : ((PV j ⊗[ℂ] PW k) × (PV j' ⊗[ℂ] PW k')) ≃ₗ[ℂ] PS i),
      (∀ w, (L w).val = exteriorTensorToSum
        (TensorProduct.map (PV j).subtype (PW k).subtype w.1 +
          TensorProduct.map (PV j').subtype (PW k').subtype w.2)) →
      ∀ (g : G) (w : (PV j ⊗[ℂ] PW k) × (PV j' ⊗[ℂ] PW k')),
        L (TensorProduct.map (exteriorParityAction g j) (exteriorParityAction g k) w.1,
          TensorProduct.map (exteriorParityAction g j') (exteriorParityAction g k') w.2) =
            exteriorParityAction g i (L w) := by
  intro PV PW PS L hL g w
  have hTin (g : G) (j k : ZMod 2) (w : PV j ⊗[ℂ] PW k) :
      TensorProduct.map (PV j).subtype (PW k).subtype
          (TensorProduct.map (exteriorParityAction g j) (exteriorParityAction g k) w) =
        TensorProduct.map
          (ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ V g)).toLinearMap
          (ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ W g)).toLinearMap
            (TensorProduct.map (PV j).subtype (PW k).subtype w) := by
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul x y => rfl
  apply Subtype.ext
  rw [hL]
  change _ = ExteriorAlgebra.map (DistribSMul.toLinearMap ℂ (WithLp 2 (V × W)) g) (L w).val
  rw [hL, hTin, hTin, ← map_add]
  exact (exteriorTensorToSum_properties (G := G) (V := V) (W := W)).2.1 g _

private theorem map_weightedCoordinates {E F H : Type}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup H] [Module ℂ H] (L : E × F →ₗ[ℂ] H)
    (w : E × F) (a b : ℂ) :
    a • L (w.1, 0) + b • L (0, w.2) = L (a • w.1, b • w.2) := by
  rw [← L.map_smul, ← L.map_smul, ← L.map_add]
  apply congrArg L
  apply Prod.ext
  · change a • w.1 + b • (0 : E) = a • w.1
    rw [smul_zero, add_zero]
  · change a • (0 : F) + b • w.2 = b • w.2
    rw [smul_zero, zero_add]

omit [CompactSpace G] in
private theorem exteriorBott_isIsomorphic_reciprocal :
    let hsum : ∀ (g : G) (u v : WithLp 2 (V × W)),
        inner ℂ (g • u) (g • v) = inner ℂ u v := fun g u v ↦
      congrArg₂ (fun a b : ℂ ↦ a + b)
        (hV g (WithLp.ofLp u).1 (WithLp.ofLp v).1)
        (hW g (WithLp.ofLp u).2 (WithLp.ofLp v).2)
    let a := equivariantExteriorBottTriple hV
    let b := equivariantExteriorBottTriple hW
    let e := (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm
    let p : C(V × W, WithLp 2 (V × W)) := ⟨e, e.continuous⟩
    let c := (equivariantExteriorBottTriple hsum).pullback p
      (fun _ _ ↦ rfl) e.toHomeomorph.isProperMap
    let E₀ := a.1.externalProductSource b.1
    let E₁ := a.1.externalProductTarget b.1
    ∀ (datum : CompactSupportTriple E₀.Fiber E₁.Fiber)
        (hdatum : datum.IsEquivariant
          (a.externalProductSourceAction b) (a.externalProductTargetAction b)),
      (0 : V × W) ∈ datum.control →
      (∀ (z : (datum.controlᶜ : Set (V × W))) (w : E₀.Fiber z.val),
        datum.boundary.linearEquiv z w = reciprocalTensorSymbol
          (cliffordSymbolParity z.val.1 0) (-cliffordSymbolParity z.val.1 1)
          (cliffordSymbolParity z.val.2 0) (-cliffordSymbolParity z.val.2 1) w) →
      (EquivariantSupportBundleTriple.ofBoundary E₀ E₁ datum
        (a.externalProductSourceAction b) (a.externalProductTargetAction b) hdatum).IsIsomorphic
          c := by
  classical
  intro hsum a b e p c E₀ E₁ datum hdatum hzero hboundary
  let S := WithLp 2 (V × W)
  let := exteriorAlgebraNormedAddCommGroup V
  let := exteriorAlgebraNormedSpace V
  let := exteriorAlgebraNormedAddCommGroup W
  let := exteriorAlgebraNormedSpace W
  let := exteriorAlgebraNormedAddCommGroup S
  let := exteriorAlgebraNormedSpace S
  let PV := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
  let PW := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
  let PS := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ S)
  let (j : ZMod 2) := modelTopology (PV j) (Bundle.Trivial V (PV j))
  let (j : ZMod 2) := modelTopology (PW j) (Bundle.Trivial W (PW j))
  let (j : ZMod 2) := modelTopology (PS j) (Bundle.Trivial S (PS j))
  let A₁ := EquivariantSupportBundleTriple.ofBoundary E₀ E₁ datum
    (a.externalProductSourceAction b) (a.externalProductTargetAction b) hdatum
  -- The ordered tensor identification has a negative odd-odd source coordinate.
  obtain ⟨L₀, L₁, hL₀, hL₁⟩ := exists_exteriorParityTensorEquiv (V := V) (W := W)
  let first := (a.1.source.pullback ContinuousMap.fst).tensor
    (b.1.source.pullback (ContinuousMap.snd : C(V × W, W)))
  let second := (a.1.target.pullback ContinuousMap.fst).tensor
    (b.1.target.pullback (ContinuousMap.snd : C(V × W, W)))
  let third := (a.1.target.pullback ContinuousMap.fst).tensor
    (b.1.source.pullback (ContinuousMap.snd : C(V × W, W)))
  let fourth := (a.1.source.pullback ContinuousMap.fst).tensor
    (b.1.target.pullback (ContinuousMap.snd : C(V × W, W)))
  let u₀ := constantTensorHom p (L₀.toLinearMap.comp (LinearMap.inl ℂ _ _))
  let u₁ := constantTensorHom p (L₀.toLinearMap.comp (LinearMap.inr ℂ _ _))
  let v₀ := constantTensorHom p (L₁.toLinearMap.comp (LinearMap.inl ℂ _ _))
  let v₁ := constantTensorHom p (L₁.toLinearMap.comp (LinearMap.inr ℂ _ _))
  let fu := combineHom E₀ c.1.source
    (u₀.comp (sumFst (E := first.Fiber) (F := second.Fiber)))
    (u₁.comp (sumSnd (E := first.Fiber) (F := second.Fiber)))
    (ContinuousMap.const _ 1) (ContinuousMap.const _ (-1))
  let fv := combineHom E₁ c.1.target
    (v₀.comp (sumFst (E := third.Fiber) (F := fourth.Fiber)))
    (v₁.comp (sumSnd (E := third.Fiber) (F := fourth.Fiber)))
    (ContinuousMap.const _ 1) (ContinuousMap.const _ 1)
  have hfu (z : V × W) (w : E₀.Fiber z) : fu.linearMap z w = L₀ (w.1, -w.2) := by
    change (1 : ℂ) • L₀ (w.1, 0) + (-1 : ℂ) • L₀ (0, w.2) = L₀ (w.1, -w.2)
    have h := map_weightedCoordinates L₀.toLinearMap w 1 (-1)
    change _ = L₀ ((1 : ℂ) • w.1, (-1 : ℂ) • w.2) at h
    simpa only [LinearEquiv.coe_toLinearMap, one_smul, neg_one_smul] using h
  have hfv (z : V × W) (w : E₁.Fiber z) : fv.linearMap z w = L₁ w := by
    change (1 : ℂ) • L₁ (w.1, 0) + (1 : ℂ) • L₁ (0, w.2) = L₁ (w.1, w.2)
    have h := map_weightedCoordinates L₁.toLinearMap w 1 1
    change _ = L₁ ((1 : ℂ) • w.1, (1 : ℂ) • w.2) at h
    simpa only [LinearEquiv.coe_toLinearMap, one_smul] using h
  have hfubij (z : V × W) : Function.Bijective (fu.linearMap z) := by
    have hsign : Function.Involutive
        (fun w : (PV 0 ⊗[ℂ] PW 0) × (PV 1 ⊗[ℂ] PW 1) ↦ (w.1, -w.2)) := by
      intro w
      simp
    have hfun : (fun w ↦ fu.linearMap z w) = fun w ↦ L₀ (w.1, -w.2) := funext (hfu z)
    rw [show (fu.linearMap z : E₀.Fiber z → c.1.source.Fiber z) =
      (fun w ↦ L₀ (w.1, -w.2)) from hfun]
    exact L₀.bijective.comp hsign.bijective
  have hfvbij (z : V × W) : Function.Bijective (fv.linearMap z) := by
    rw [show (fv.linearMap z : E₁.Fiber z → c.1.target.Fiber z) =
      (fun w ↦ L₁ w) from funext (hfv z)]
    exact L₁.bijective
  let u := fu.toIso hfubij
  let v := fv.toIso hfvbij
  have hL₀eqv := exteriorParityTensorEquiv_equivariant (G := G) L₀ hL₀
  have hL₁eqv := exteriorParityTensorEquiv_equivariant (G := G) L₁ hL₁
  have hueqv : u.IsEquivariant A₁.2.sourceAction c.2.sourceAction := by
    intro g z w
    change fu.linearMap (g • z) ((a.externalProductSourceAction b).linearMap g z w) =
      exteriorParityAction g 0 (fu.linearMap z w)
    rw [hfu, hfu]
    change L₀ (TensorProduct.map (exteriorParityAction g 0) (exteriorParityAction g 0) w.1,
      -(TensorProduct.map (exteriorParityAction g 1) (exteriorParityAction g 1) w.2)) = _
    have hsign := map_neg (TensorProduct.map (exteriorParityAction g 1)
      (exteriorParityAction g 1)) w.2
    exact (congrArg (fun x ↦ L₀ (_, x)) hsign.symm).trans (hL₀eqv g (w.1, -w.2))
  have hveqv : v.IsEquivariant A₁.2.targetAction c.2.targetAction := by
    intro g z w
    change fv.linearMap (g • z) ((a.externalProductTargetAction b).linearMap g z w) =
      exteriorParityAction g 1 (fv.linearMap z w)
    rw [hfv, hfv]
    exact hL₁eqv g w
  have hcK : c.1.datum.control ⊆ datum.control := by
    intro z hz
    change p z ∈ ({0} : Set S) at hz
    have hz0 : z = 0 := e.injective (by simpa only [p, ContinuousMap.coe_mk,
      Set.mem_singleton_iff, map_zero] using hz)
    exact hz0.symm ▸ hzero
  refine ⟨datum.control, datum.isCompact_control, hdatum.invariant_control,
    Set.Subset.refl _, hcK, u, v, hueqv, hveqv, ?_⟩
  intro z w
  let zc : (c.1.datum.controlᶜ : Set (V × W)) :=
    ⟨z.val, fun hz ↦ z.property (hcK hz)⟩
  refine (congrArg (v.linearEquiv z.val)
    (datum.enlarge_apply datum.control datum.isCompact_control (Set.Subset.refl _) z w)).trans ?_
  refine (hfv z.val (datum.boundary.linearEquiv z w)).trans ?_
  refine (congrArg L₁ (hboundary z w)).trans ?_
  refine (exteriorParityTensorEquiv_symbol (V := V) (W := W)
    L₀ L₁ hL₀ hL₁ z.val.1 z.val.2 w).trans ?_
  have hcompare : c.1.datum.boundary.linearEquiv zc (fu.linearMap z.val w) =
      cliffordSymbolParity (WithLp.toLp 2 z.val) 0 (fu.linearMap z.val w) :=
    RelativeTriple.pullback_apply (exteriorBottTriple S).boundary p zc (fu.linearMap z.val w)
  exact ((c.1.datum.enlarge_apply datum.control datum.isCompact_control hcK z
    (fu.linearMap z.val w)).trans (hcompare.trans
      (congrArg (cliffordSymbolParity (WithLp.toLp 2 z.val) 0) (hfu z.val w)))).symm

include hV hW in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ContinuousSMul G V] [ContinuousSMul G W] in
private theorem reciprocalCliffordSymbol_equivariant (g : G) (z : V × W) :
    (reciprocalTensorSymbol (cliffordSymbolParity (g • z.1) 0)
          (-cliffordSymbolParity (g • z.1) 1) (cliffordSymbolParity (g • z.2) 0)
          (-cliffordSymbolParity (g • z.2) 1)).comp
        ((TensorProduct.map (exteriorParityAction g 0) (exteriorParityAction g 0)).prodMap
          (TensorProduct.map (exteriorParityAction g 1) (exteriorParityAction g 1))) =
        ((TensorProduct.map (exteriorParityAction g 1) (exteriorParityAction g 0)).prodMap
          (TensorProduct.map (exteriorParityAction g 0) (exteriorParityAction g 1))).comp
            (reciprocalTensorSymbol (cliffordSymbolParity z.1 0)
              (-cliffordSymbolParity z.1 1) (cliffordSymbolParity z.2 0)
              (-cliffordSymbolParity z.2 1)) := by
  let PV := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
  let PW := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
  have hD (j : ZMod 2) (v : PV j) :
      cliffordSymbolParity (g • z.1) j (exteriorParityAction g j v) =
        exteriorParityAction g (j + 1) (cliffordSymbolParity z.1 j v) :=
    LinearMap.congr_fun (cliffordSymbolParity_equivariant hV g z.1 j) v
  have hE (j : ZMod 2) (w : PW j) :
      cliffordSymbolParity (g • z.2) j (exteriorParityAction g j w) =
        exteriorParityAction g (j + 1) (cliffordSymbolParity z.2 j w) :=
    LinearMap.congr_fun (cliffordSymbolParity_equivariant hW g z.2 j) w
  symm
  apply reciprocalTensorSymbol_natural
  · intro x
    exact (hD 0 x).symm
  · intro x
    have h := congrArg Neg.neg (hD 1 x).symm
    change -(exteriorParityAction g 0) (cliffordSymbolParity z.1 1 x) =
      -(cliffordSymbolParity (g • z.1) 1) (exteriorParityAction g 1 x) at h
    exact (map_neg (exteriorParityAction g 0) (cliffordSymbolParity z.1 1 x)).trans h
  · intro x
    exact (hE 0 x).symm
  · intro x
    have h := congrArg Neg.neg (hE 1 x).symm
    change -(exteriorParityAction g 0) (cliffordSymbolParity z.2 1 x) =
      -(cliffordSymbolParity (g • z.2) 1) (exteriorParityAction g 1 x) at h
    exact (map_neg (exteriorParityAction g 0) (cliffordSymbolParity z.2 1 x)).trans h

-- The original tensor, pullback and model bundle topologies are retained throughout.
/-- The original Bott class of the orthogonal sum is the specified equivariant external product. -/
theorem equivariantExteriorBottClass_prod :
    letI := FiniteDimensional.proper ℂ V
    letI := FiniteDimensional.proper ℂ W
    let hsum : ∀ (g : G) (u v : WithLp 2 (V × W)),
        inner ℂ (g • u) (g • v) = inner ℂ u v := fun g u v ↦ by
      exact congrArg₂ (fun a b : ℂ ↦ a + b)
        (hV g (WithLp.ofLp u).1 (WithLp.ofLp v).1)
        (hW g (WithLp.ofLp u).2 (WithLp.ofLp v).2)
    let e := (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm
    equivariantSupportTripleKZeroPullback ⟨e, e.continuous⟩
        (fun _ _ ↦ rfl) e.toHomeomorph.isProperMap
        (equivariantExteriorBottClass hsum) =
      equivariantSupportKZeroExternalProduct
        (equivariantExteriorBottClass hV) (equivariantExteriorBottClass hW) := by
  /- Stage 1: choose invariant radial cutoffs rho and tau that vanish on
  neighborhoods of zero and equal one off closed balls L and M. Evaluate
  the existing equivariant external product on these exact original Bott
  triples and cutoffs. Its control is L times M; it is not reduced to zero
  before constructing a common-control homotopy.
  Stage 2: write f and g for the forward and reverse SG blocks in V, so
  gf=fg=-norm(v)^2. The reciprocal cutoff maps are rho*f and
  -rho/norm(v)^2*g, with the quotient extended by zero near zero. Interpolate
  their two scalar coefficients to one: a_t=(1-t)rho+t and
  b_t=(1-t)rho/norm(v)^2+t. The resulting pair is a_t*f and -b_t*g.
  Their composite scalar is a_t*b_t*norm(v)^2, nonnegative everywhere
  and positive off L. Treat W identically. The original reciprocal block
  therefore stays invertible off L times M, with the same continuous
  reciprocal-denominator inverse and the same group actions for all t.
  Stage 3: at the endpoint the pairs are (f_V,-g_V) and (f_W,-g_W).
  Precompose the even source by +1 on even-even and -1 on odd-odd. Its
  resulting even-to-odd matrix has blocks f_V, -g_W, f_W, g_V, exactly
  the SG graded sum from exteriorTensorToSum_properties. This constant
  equivariant bundle isomorphism is the necessary sign comparison between
  the reciprocal positive-square presentation and the negative-square SG
  presentation. Their raw displayed matrices are not asserted equal.
  Stage 4: restrict the actual ordered exterior tensor identification to
  the two parity sums. Its action, boundary and topology comparisons give
  the original exterior Bott triple of WithLp 2 (V times W), pulled back
  by precisely e. That homeomorphism sends (v,w) to its original Hilbert
  sum vector and zero to zero. Enlarge its zero control to L times M.
  The same equivariant homotopy and isomorphism relations prove the claimed
  equality in the original support group, without forgetting the action,
  using Bott bijectivity, or assuming either rank positive. -/
  classical
  let := exteriorAlgebraNormedAddCommGroup V
  let := exteriorAlgebraNormedSpace V
  let := exteriorAlgebraNormedAddCommGroup W
  let := exteriorAlgebraNormedSpace W
  let := exteriorAlgebraNormedAddCommGroup (WithLp 2 (V × W))
  let := exteriorAlgebraNormedSpace (WithLp 2 (V × W))
  let := FiniteDimensional.proper ℂ V
  let := FiniteDimensional.proper ℂ W
  let S := WithLp 2 (V × W)
  let hsum : ∀ (g : G) (u v : S), inner ℂ (g • u) (g • v) = inner ℂ u v :=
    fun g u v ↦ congrArg₂ (fun a b : ℂ ↦ a + b)
      (hV g (WithLp.ofLp u).1 (WithLp.ofLp v).1)
      (hW g (WithLp.ofLp u).2 (WithLp.ofLp v).2)
  let a := equivariantExteriorBottTriple hV
  let b := equivariantExteriorBottTriple hW
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm
  let p : C(V × W, S) := ⟨e, e.continuous⟩
  let c := (equivariantExteriorBottTriple hsum).pullback p
    (fun _ _ ↦ rfl) e.toHomeomorph.isProperMap
  let PV := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
  let PW := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
  let PS := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ S)
  let (j : ZMod 2) := modelTopology (PV j) (Bundle.Trivial V (PV j))
  let (j : ZMod 2) := modelTopology (PW j) (Bundle.Trivial W (PW j))
  let (j : ZMod 2) := modelTopology (PS j) (Bundle.Trivial S (PS j))
  obtain ⟨ρ, hρzero, hρone, hρinv, hLinv⟩ := exists_invariantRadialCutoff hV
  obtain ⟨τ, hτzero, hτone, hτinv, hMinv⟩ := exists_invariantRadialCutoff hW
  let L : Set V := Metric.closedBall 0 2
  let M : Set W := Metric.closedBall 0 2
  have hL : IsCompact L := isCompact_closedBall 0 2
  have hM : IsCompact M := isCompact_closedBall 0 2
  have ha : a.1.datum.control ⊆ Metric.ball 0 1 := by
    change ({0} : Set V) ⊆ _
    simp
  have hb : b.1.datum.control ⊆ Metric.ball 0 1 := by
    change ({0} : Set W) ⊆ _
    simp
  let A₀ := supportedEquivariantExternalProductTriple a b
    ρ (Metric.ball 0 1) Metric.isOpen_ball ha hρzero L hL hρone
    τ (Metric.ball 0 1) Metric.isOpen_ball hb hτzero M hM hτone
    hρinv hLinv hτinv hMinv
  let E₀ := a.1.externalProductSource b.1
  let E₁ := a.1.externalProductTarget b.1
  let q₀ := blockHom
    (a.1.source.pullback ContinuousMap.fst) (a.1.target.pullback ContinuousMap.fst)
    (b.1.source.pullback ContinuousMap.snd) (b.1.target.pullback ContinuousMap.snd)
    ((a.1.datum.cutoffHom ρ _ Metric.isOpen_ball ha hρzero).pullback ContinuousMap.fst)
    ((a.1.datum.inverse.cutoffHom ρ _ Metric.isOpen_ball ha hρzero).pullback ContinuousMap.fst)
    ((b.1.datum.cutoffHom τ _ Metric.isOpen_ball hb hτzero).pullback ContinuousMap.snd)
    ((b.1.datum.inverse.cutoffHom τ _ Metric.isOpen_ball hb hτzero).pullback ContinuousMap.snd)
  let q₁ := blockHom
    (a.1.source.pullback ContinuousMap.fst) (a.1.target.pullback ContinuousMap.fst)
    (b.1.source.pullback ContinuousMap.snd) (b.1.target.pullback ContinuousMap.snd)
    ((cliffordParityHom V 1 0).pullback ContinuousMap.fst)
    ((cliffordParityHom V (-1) 1).pullback ContinuousMap.fst)
    ((cliffordParityHom W 1 0).pullback ContinuousMap.snd)
    ((cliffordParityHom W (-1) 1).pullback ContinuousMap.snd)
  have hq₀ (z : V × W) : q₀.linearMap z = reciprocalTensorSymbol
      ((ρ z.1 : ℂ) • cliffordSymbolParity z.1 0)
      (-((ρ z.1 : ℝ) / ‖z.1‖ ^ 2 : ℂ) • cliffordSymbolParity z.1 1)
      ((τ z.2 : ℂ) • cliffordSymbolParity z.2 0)
      (-((τ z.2 : ℝ) / ‖z.2‖ ^ 2 : ℂ) • cliffordSymbolParity z.2 1) := by
    change reciprocalTensorSymbol ((exteriorBottTriple V).cutoffLinearMap ρ z.1)
      ((exteriorBottTriple V).inverse.cutoffLinearMap ρ z.1)
      ((exteriorBottTriple W).cutoffLinearMap τ z.2)
      ((exteriorBottTriple W).inverse.cutoffLinearMap τ z.2) = _
    rw [(exteriorCutoff_parity V ρ (hρzero 0 (by simp)) z.1).1,
      (exteriorCutoff_parity V ρ (hρzero 0 (by simp)) z.1).2,
      (exteriorCutoff_parity W τ (hτzero 0 (by simp)) z.2).1,
      (exteriorCutoff_parity W τ (hτzero 0 (by simp)) z.2).2]
  have hq₁ (z : V × W) : q₁.linearMap z = reciprocalTensorSymbol
      (cliffordSymbolParity z.1 0) (-cliffordSymbolParity z.1 1)
      (cliffordSymbolParity z.2 0) (-cliffordSymbolParity z.2 1) := by
    dsimp only [q₁, blockHom, Hom.pullback, cliffordParityHom]
    simp only [one_smul, neg_one_smul]
    rfl
  let K : Set (V × W) := Set.prod L M
  have hK : IsCompact K := hL.prod hM
  have hKinv (g : G) (z : V × W) : g • z ∈ K ↔ z ∈ K :=
    and_congr (hLinv g z.1) (hMinv g z.2)
  have hoff (z : (Kᶜ : Set (V × W))) :
      (2 < ‖z.val.1‖ ∧ ρ z.val.1 = 1) ∨ (2 < ‖z.val.2‖ ∧ τ z.val.2 = 1) := by
    by_cases hv : z.val.1 ∈ L
    · have hw : z.val.2 ∉ M := fun hw ↦ z.property ⟨hv, hw⟩
      exact Or.inr ⟨by simpa [M] using hw, hτone _ hw⟩
    · exact Or.inl ⟨by simpa [L] using hv, hρone _ hv⟩
  let i := ContinuousMap.subtypeVal (Kᶜ : Set (V × W))
  have hqbij (t : I) (z : (Kᶜ : Set (V × W))) : Function.Bijective
      (((1 - (t : ℝ) : ℝ) : ℂ) • q₀.linearMap z.val + ((t : ℝ) : ℂ) • q₁.linearMap z.val) := by
    have hmix :
        ((1 - (t : ℝ) : ℝ) : ℂ) • q₀.linearMap z.val + ((t : ℝ) : ℂ) • q₁.linearMap z.val =
        reciprocalTensorSymbol
          ((((1 - (t : ℝ)) * ρ z.val.1 + t : ℝ) : ℂ) • cliffordSymbolParity z.val.1 0)
          (-(((1 - (t : ℝ)) * ρ z.val.1 / ‖z.val.1‖ ^ 2 + t : ℝ) : ℂ) •
            cliffordSymbolParity z.val.1 1)
          ((((1 - (t : ℝ)) * τ z.val.2 + t : ℝ) : ℂ) • cliffordSymbolParity z.val.2 0)
          (-(((1 - (t : ℝ)) * τ z.val.2 / ‖z.val.2‖ ^ 2 + t : ℝ) : ℂ) •
            cliffordSymbolParity z.val.2 1) := by
      rw [hq₀, hq₁]
      refine (reciprocalTensorSymbol_linearCombination
        ((ρ z.val.1 : ℂ) • cliffordSymbolParity z.val.1 0) (cliffordSymbolParity z.val.1 0)
        (-((ρ z.val.1 : ℝ) / ‖z.val.1‖ ^ 2 : ℂ) • cliffordSymbolParity z.val.1 1)
        (-cliffordSymbolParity z.val.1 1)
        ((τ z.val.2 : ℂ) • cliffordSymbolParity z.val.2 0) (cliffordSymbolParity z.val.2 0)
        (-((τ z.val.2 : ℝ) / ‖z.val.2‖ ^ 2 : ℂ) • cliffordSymbolParity z.val.2 1)
        (-cliffordSymbolParity z.val.2 1) _ _).symm.trans ?_
      congr 1 <;>
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
          add_smul, smul_smul, smul_neg, neg_smul, neg_add_rev, mul_div_assoc] <;> module
    rw [hmix]
    exact weightedReciprocalBlock_bijective z.val.1 z.val.2
      (ρ z.val.1) (τ z.val.2) t (hoff z)
  obtain ⟨qIso, hqIso⟩ := exists_interpolatedCutoffIso K E₀ E₁ q₀ q₁ hqbij
  have hq₁bij (z : (Kᶜ : Set (V × W))) :
      Function.Bijective ((q₁.pullback i).linearMap z) := by
    change Function.Bijective (q₁.linearMap z.val)
    simpa only [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, Complex.ofReal_one,
      zero_smul, one_smul, zero_add] using hqbij 1 z
  have hq₁eqv (g : G) (z : V × W) (u : E₀.Fiber z) :
      q₁.linearMap (g • z) ((a.externalProductSourceAction b).linearMap g z u) =
        (a.externalProductTargetAction b).linearMap g z (q₁.linearMap z u) := by
    rw [hq₁, hq₁]
    exact LinearMap.congr_fun (reciprocalCliffordSymbol_equivariant hV hW g z) u
  let A₁datum : CompactSupportTriple E₀.Fiber E₁.Fiber :=
    { control := K
      isCompact_control := hK
      boundary := (q₁.pullback i).toIso hq₁bij }
  have hA₁ : A₁datum.IsEquivariant (a.externalProductSourceAction b)
      (a.externalProductTargetAction b) := by
    refine ⟨hKinv, ?_⟩
    intro g z u
    exact hq₁eqv g z.val u
  let A₁ := EquivariantSupportBundleTriple.ofBoundary E₀ E₁ A₁datum
    (a.externalProductSourceAction b) (a.externalProductTargetAction b) hA₁
  have hq₀boundary (z : (Kᶜ : Set (V × W))) (u : E₀.Fiber z.val) :
      A₀.1.datum.boundary.linearEquiv z u = q₀.linearMap z.val u := rfl
  have hq₀eqv (g : G) (z : (Kᶜ : Set (V × W))) (u : E₀.Fiber z.val) :
      q₀.linearMap (g • z.val)
          ((a.externalProductSourceAction b).linearMap g z.val u) =
        (a.externalProductTargetAction b).linearMap g z.val (q₀.linearMap z.val u) := by
    exact A₀.2.isEquivariant.boundary_intertwines g z u
  have H := equivariantHomotopy_of_cutoffInterpolation E₀ E₁
    (a.externalProductSourceAction b) (a.externalProductTargetAction b)
    A₀.1.datum A₁datum K hK hKinv (Set.Subset.refl _) (Set.Subset.refl _) q₀ q₁
    (fun z u ↦ (hq₀boundary z u).symm.trans
      (A₀.1.datum.enlarge_apply K hK (Set.Subset.refl _) z u).symm)
    (fun z u ↦ (A₁datum.enlarge_apply K hK (Set.Subset.refl _) z u).symm)
    hq₀eqv (fun g z u ↦ hq₁eqv g z.val u) qIso hqIso
  have hA₀A₁ : A₀.kZeroClass = A₁.kZeroClass :=
    equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic E₀ E₁
      (a.externalProductSourceAction b) (a.externalProductTargetAction b)
      A₀.1.datum A₁datum A₀.2.isEquivariant hA₁ H
  have hzero : (0 : V × W) ∈ A₁datum.control := by
    change (0 : V) ∈ L ∧ (0 : W) ∈ M
    simp [L, M]
  have hA₁c := exteriorBott_isIsomorphic_reciprocal hV hW A₁datum hA₁ hzero
    (fun z w ↦ LinearMap.congr_fun (hq₁ z.val) w)
  -- Descend the same fixed-control homotopy and global square through the presentation.
  have heq (g : G) (z : V × W) : p (g • z) = g • p z := rfl
  change equivariantSupportTripleKZeroPullback p heq
    e.toHomeomorph.isProperMap (equivariantExteriorBottTriple hsum).kZeroClass =
      equivariantSupportKZeroExternalProduct a.kZeroClass b.kZeroClass
  refine (equivariantSupportTripleKZeroPullback_apply p heq e.toHomeomorph.isProperMap
    (equivariantExteriorBottTriple hsum)).trans ?_
  have hproduct := equivariantSupportKZeroExternalProduct_class a b
    ρ (Metric.ball 0 1) Metric.isOpen_ball ha hρzero L hL hρone
    τ (Metric.ball 0 1) Metric.isOpen_ball hb hτzero M hM hτone
    hρinv hLinv hτinv hMinv
  exact (equivariantSupportTripleKZero_generator_relations.1 A₁ c hA₁c).symm.trans
    (hA₀A₁.symm.trans hproduct.symm)

end AtiyahSinger
