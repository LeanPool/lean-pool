/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.Dual.MixedCartan
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.BlockMatrices

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
see Lib.GLn.Branching.Branching).

Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Tensors on complementary blocks lie in the Cartan component; integral, isometric,
equivariant product. Linearity, Fubini and integrality of class sums weighted by automorphism
groups. -/

@[expose] public section

namespace GRH

open GRH.HasFiniteType Fintype PolyRep Kronecker Matrix Sum

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [Fintype n] [Fintype N] [Fintype m]
  {kp km : Φ → _} [NormedField L] [IsUltrametricDist L] (ε : N ⊕ m ≃ n)

omit [Fintype n] in
lemma map_intCast_mul_mulVec (A : Matrix n m ℤ) (B : Matrix m N ℤ) (v : N → R) :
    (A * B).map (↑) *ᵥ v = A.map (↑) *ᵥ B.map (↑) *ᵥ v := by simp [← Int.coe_castRingHom]

lemma leftInv_mulVec_mixedCartan {η} : (mixedCartan ..).hasLeftInv.choose.map (@Int.cast R _) *ᵥ
    (mixedCartan
  n kp km).matrix.map (↑) *ᵥ η = η := by
  simp [↓← map_intCast_mul_mulVec, (mixedCartan ..).hasLeftInv.choose_spec]

lemma norm_schur_mulVec_le (F : FitsRanks N n kp) {A : _ → Matrix n N L} (h : ∀ τ i j, ‖A τ i
  j‖ ≤ 1) v : ‖schur kp A *ᵥ v‖ ≤ ‖v‖ := one_mul ‖v‖ ▸ norm_mulVec_le (congr($(schur_map F
  (⟨_, h · · ·⟩) NormedField.valuation.integer.subtype) · · ∈ _).ge (Subtype.prop _)) v

/-- The condition that |N| ≤ |n| and that the column multiplicities kp(τ, h) vanish for all τ
and all heights h with |N| ≤ h < |n|. -/
abbrev HasColumnsBelow n N [Fintype n] [Fintype N] (kp : Φ → _) := FitsRanks N n kp ∧
  schurDetExp N n kp = 0

/-- The bilinear product of vectors of weights kp, km: tensor their Schur images under the
N-columns of g and the m-columns of g⁻ᵀ, then apply an integral left inverse of `mixedCartan`. -/
noncomputable def cartanProduct (g : Φ → GL n R) :=
  ((vecMulVecBilin ..).compl₁₂ (schur kp (g · |>.val.submatrix
  id (ε ∘ inl))).mulVecLin (schur km fun τ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)).mulVecLin).compr₂
  (((mixedCartan ..).hasLeftInv.choose.map (↑)).mulVecLin ∘ₗ .pi fun p ↦ entryLinearMap _ _ p.1 p.2)

lemma HasColumnsBelow.schur_mul_schur (hN : HasColumnsBelow n N kp) (A : Φ → Matrix n N R) (B : Φ →
  Matrix N N R) :
  schur kp A * schur kp B = schur _ fun τ ↦ A τ * B τ := by simp_all [schur_mul_right]

variable (hN : HasColumnsBelow n N kp) (hm : HasColumnsBelow n m km) (ε :
  N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K]

include hN hm

omit [CharZero K] in
lemma map_cartanProduct (y : WeylIndex N kp → ℂ) (η : WeylIndex m km → ℂ) (f : ℂ →+* K) :
  f ∘ cartanProduct ε 1 y η = cartanProduct ε 1 (f ∘ y) (f ∘ η) :=
  funext (by simp_all [cartanProduct, ← mul_inclMatrix, ← map_inclMatrix f, schur_map, entrywise])

lemma mixedCartan_mulVec_cartanProduct y η : (mixedCartan n kp km).matrix.map (↑) *ᵥ cartanProduct ε
    1 y
  η = (vecMulVec (schur _ (fun _ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y) (schur _ (fun _ ↦
  inclMatrix K (ε ∘ inr)) *ᵥ η))ᵀ.vec := by exact congr($((ext_schur_weylEval (rowPos N) fun u y _ ↦
  ext_schur_weylEval (rowPos m) fun w η _ ↦ by
  let δ := (((equivFin N).sumCongr ((equivFin m).trans Fin.revPerm)).trans finSumFinEquiv).trans
    ((finCongr (by simp [← card_congr ε])).trans (equivFin n).symm)
  simp only [cartanProduct, Pi.one_apply, Units.val_one, one_classical, inv_one, transpose_one,
    LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulVecBilin_apply, vecMulVecBilin_apply_apply,
    LinearMap.coe_comp, Function.comp_apply]
  erw [(_ : LinearMap.pi _ _ = _), leftInv_mulVec_mixedCartan]
  all_goals try rw [(mixedCartan ..).intertwines fun τ ↦ (by
  simp : IsUnit (reindex ε δ (fromBlocks (u τ) 0 0
    (w τ)ᵀ⁻¹))).unit, MixedCartanEmbedding.top]
  ext
  simp only [FitsRanks.refl, schurDetExp_self, schur_mulVec_weylEval_of_detExp_zero,
    submatrix_apply, Matrix.one_apply, id_eq, Function.comp_apply, ite_mul, one_mul, zero_mul,
    LinearMap.pi_apply,
    entryLinearMap_apply, vecMulVec_apply, weylEval, nablaBasis, tableauPoly, minor, map_prod,
    RingHom.map_det, RingHom.mapMatrix_apply, map, of_apply, MvPolynomial.eval_X, inv_transpose_val,
    coe_units_inv, reindex_apply, IsUnit.unit_spec, inv_submatrix_equiv, Units.isUnit,
    isUnit_transpose, isUnit_nonsing_inv_iff, inv_fromBlocks_zero₂₁_of_isUnit_iff',
    Matrix.mul_zero, Matrix.zero_mul, neg_zero, transpose_submatrix, Fin.val_rev, ← card_congr ε,
    card_sum, kronecker_mulVec_vec, vec, mul_vecMulVec, transpose_apply, vecMulVec_mul,
    vecMul_transpose, *]
  convert mul_comm .. <;> simp [← ε.symm_apply_eq, permArray, reindex_equiv δ, δ,
    ← transpose_nonsing_inv, ← coe_units_inv] <;> cases ε.symm _ <;> simp <;>
    grind [Finset.univ.sum_eq_zero, Fin] : .compr₂ _ (mulVecLin _) = ((vecMulVecBilin
  ..).compl₁₂ (mulVecLin _) (mulVecLin _)).compr₂ (.pi fun _ ↦ entryLinearMap ..))) y η)

lemma weylRep_cartanProduct y η (g : _ → GL n K) :
  weylRep (mixedWeight n kp km) (-∑ i ∈ .Ico 1 (card n), km · i) g *ᵥ cartanProduct ε 1 y η =
  cartanProduct ε g y η := leftInv_mulVec_mixedCartan.symm.trans (congrArg _ (funext (by
  simp_all [↓MixedCartanEmbedding.intertwines, mixedCartan_mulVec_cartanProduct, mul_inclMatrix,
    HasColumnsBelow, mul_comm])))

lemma weylNormSq_cartanProduct (y : WeylIndex N kp → ℂ) (η : WeylIndex m km → ℂ)
    : weylNormSq (cartanProduct ε 1 y η) = weylNormSq y * weylNormSq η := by
  have h := mixedCartan_mulVec_cartanProduct hN hm ε y η
  have adjoint :
      ((mixedCartan n kp km).matrix.map (Int.cast : ℤ → ℂ))ᴴ =
        ((mixedCartan n kp km).matrixᵀ).map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp
  have isometry := congrArg (fun M : Matrix _ _ ℤ ↦ M.map (Int.castRingHom ℂ))
    (mixedCartan n kp km).gram_eq
  simp only [Int.coe_castRingHom, map_mul_intCast, ← adjoint] at isometry
  rw [show ((weylGram (fun _ : Φ ↦ n) kp ⊗ₖ weylGram (fun _ : Φ ↦ n) km).map
      (Int.cast : ℤ → ℂ)) = weylGramOver ⊗ₖ weylGramOver from
    GRH.map_kronecker (Int.castRingHom ℂ) _ _] at isometry
  convert congr((star $h ⬝ᵥ weylGramOver ⊗ₖ weylGramOver *ᵥ $h).re)
  · simp only [weylNormSq, star_mulVec, dotProduct_mulVec, ← isometry, mulVec_mulVec,
      Matrix.mul_assoc, vecMul_vecMul]
  · have columns {d : Type} (u : d ↪ n) :
        (inclMatrix ℂ u)ᴴ * inclMatrix ℂ u = 1 := by
      have adjoint : (inclMatrix ℂ u)ᴴ = (inclMatrix ℂ u)ᵀ := by
        ext i j
        simp [inclMatrix, Matrix.one_apply, apply_ite]
      rw [adjoint, inclMatrix_transpose_mul_self]
    let left : N ↪ n := ⟨ε ∘ inl, ε.injective.comp Sum.inl_injective⟩
    let right : m ↪ n := ⟨ε ∘ inr, ε.injective.comp Sum.inr_injective⟩
    have leftGram :
        (schur kp fun _ ↦ inclMatrix ℂ left)ᴴ *
          (weylGramOver * schur kp fun _ ↦ inclMatrix ℂ left) = weylGramOver := by
      rw [schur_conjTranspose_weylGram_schur hN.1]
      simp [columns]
    have rightGram :
        (schur km fun _ ↦ inclMatrix ℂ right)ᴴ *
          (weylGramOver * schur km fun _ ↦ inclMatrix ℂ right) = weylGramOver := by
      rw [schur_conjTranspose_weylGram_schur hm.1]
      simp [columns]
    change _ = (star (vecMulVec
      (schur kp (fun _ ↦ inclMatrix ℂ left) *ᵥ y)
      (schur km (fun _ ↦ inclMatrix ℂ right) *ᵥ η))ᵀ.vec ⬝ᵥ _ *ᵥ _).re
    simp only [transpose_vecMulVec, star_vec, ↓map_vecMulVec_star, star_mulVec,
      kronecker_mulVec_vec, mul_vecMulVec, mulVec_mulVec, vecMulVec_mul, vecMul_transpose,
      vec_dotProduct_vec, vecMul_vecMul, vecMulVec_mulVec, ← dotProduct_mulVec, op_smul_eq_smul,
      smul_vecMulVec, trace_smul, trace_vecMulVec, smul_eq_mul, mul_comm]
    erw [leftGram, rightGram, ← coe_weylNormSq, ← coe_weylNormSq, ← Complex.ofReal_mul,
      Complex.ofReal_re]

attribute [local simp] Finset.smul_sum classSum smul_smul

variable {G G' W W'} [Group G] [Group G'] {Γ} {K : Subgroup G} {Γ' K'} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] [TopologicalSpace G] [TopologicalSpace G'] [@HasFiniteType G _ Γ K
  _] [@HasFiniteType G' _ Γ' K' _] {A} [Ring A] [Algebra ℚ A] (a : A) (f : G → A)

omit hN hm

lemma map_classSum {F} [FunLike F W _] [AddMonoidHomClass F W W'] (L : F) f :
    L (classSum Γ K f) = classSum Γ K (L <| f ·) := by simp [map_rat_smul]

lemma classSum_sum {ι} s (f : ι → _ → W) :
    classSum Γ K (∑ i ∈ s, f i ·) = ∑ i ∈ s, classSum Γ K (f i) := by simpa using Finset.sum_comm

lemma classSum_comm (f : G → _ → W) : classSum Γ K (classSum Γ' K' <| f ·) = classSum Γ' K' fun g' ↦
    classSum Γ K (f · g') := by simpa [mul_comm] using Finset.sum_comm

lemma mul_classSum : a * classSum Γ K f = classSum Γ K (a * f ·) := by simp [Finset.mul_sum]

@[simp] lemma classSum_mul : classSum Γ K f * a = classSum Γ K (f · * a) := by simp [Finset.sum_mul]

lemma smul_classSum_mem {S} [SetLike S W] [AddSubmonoidClass S W] (p : S) {M} (hM : ∀ g, Nat.card
    (classAut Γ K g) ∣ M) {f} (hf : ∀ g, f g ∈ p) : M • classSum Γ K f ∈ p := by simp_all [
  ← smul_assoc, ← division_def, ← Nat.cast_div_charZero, Nat.cast_smul_eq_nsmul, sum_mem, nsmul_mem]

lemma classSum_le_card_mul_sq {f M} (h : ∀ g, √(f g) ≤ M) : classSum Γ K f ≤ Nat.card (DoubleCosets
  Γ K) * M ^ 2 := by
  have bounds g := (Real.sqrt_le_iff.mp (h g)).2
  simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  grw [bounds, Nat.cast_inv_le_one]
  simp

end GRH
