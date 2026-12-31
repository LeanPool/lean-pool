/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.CMHodgeStructures.EmbeddingDecomposition
public import LeanPool.CMHodgeStructures.ScalarDescent

/-!
# Embedding bases over a finite coefficient field

If a subfield of `ℂ` contains every conjugate of the acting number field,
the normalized complex embedding basis is already defined over that
coefficient field. The comparison uses the actual inclusion of tensor
coefficients into `ℂ`.

Copied from openai/math, commit 0364b3e (Apache-2.0),
`lean/OAI/AlgebraicGeometry/ComplexMultiplication/EmbeddingCoefficientField.lean`.
Modified for Lean Pool: see `LeanPool.CMHodgeStructures`.
-/

@[expose] public section

namespace LeanPool.CMHodgeStructures

noncomputable section

open scoped TensorProduct

variable (K : IntermediateField ℚ ℂ)

/-- Include a tensor's scalar coefficients in `ℂ`, fixing its rational factor. -/
def coefficientInclusion (U : Type*) [AddCommGroup U] [Module ℚ U] :
    K ⊗[ℚ] U →ₗ[ℚ] Complexification U :=
  TensorProduct.map K.val.toLinearMap LinearMap.id

@[simp]
theorem coefficientInclusion_tmul {U : Type*} [AddCommGroup U] [Module ℚ U]
    (a : K) (u : U) : coefficientInclusion K U (a ⊗ₜ[ℚ] u) = (a : ℂ) ⊗ₜ[ℚ] u := rfl

theorem coefficientInclusion_smul {U : Type*} [AddCommGroup U] [Module ℚ U]
    (a : K) (x : K ⊗[ℚ] U) :
    coefficientInclusion K U (a • x) = (a : ℂ) • coefficientInclusion K U x := by
  induction x using TensorProduct.inductionOn with
  | tmul b u => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp [smul_add, hx, hy]

/-- A rational linear map commutes with inclusion of coefficient fields. -/
theorem coefficientInclusion_baseChange {U V : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (f : U →ₗ[ℚ] V) (x : K ⊗[ℚ] U) :
    coefficientInclusion K V (f.baseChange K x) =
      f.baseChange ℂ (coefficientInclusion K U x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a u => rfl
  | add x y hx hy => simp [hx, hy]

/-- Scalar conjugation commutes with the scalar extension of a rational map. -/
theorem scalarConjugate_baseChange {U V : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (g : Gal(K/ℚ)) (f : U →ₗ[ℚ] V) (x : K ⊗[ℚ] U) :
    scalarConjugate ℚ K V g (f.baseChange K x) =
      f.baseChange K (scalarConjugate ℚ K U g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a u => rfl
  | add x y hx hy => simp [hx, hy]

variable (E : Type*) [Field E] [Algebra ℚ E]
variable (hK : ∀ σ : E →ₐ[ℚ] ℂ, σ.fieldRange ≤ K)

/-- A complex embedding with all its values regarded as coefficient-field elements. -/
def coefficientEmbedding (σ : E →ₐ[ℚ] ℂ) : E →ₐ[ℚ] K :=
  σ.codRestrict K.toSubalgebra (fun x => hK σ ⟨x, rfl⟩)

@[simp]
theorem coefficientEmbedding_coe (σ : E →ₐ[ℚ] ℂ) (x : E) :
    (coefficientEmbedding K E hK σ x : ℂ) = σ x := rfl

theorem coefficientEmbedding_injective : Function.Injective (coefficientEmbedding K E hK) := by
  intro σ τ h
  ext x
  exact congrArg (fun f : E →ₐ[ℚ] K => (f x : ℂ)) h

/-- Apply a coefficient-field automorphism to the values of a complex embedding. -/
def galoisCoefficientEmbedding (g : Gal(K/ℚ)) (σ : E →ₐ[ℚ] ℂ) : E →ₐ[ℚ] ℂ :=
  K.val.comp (g.toAlgHom.comp (coefficientEmbedding K E hK σ))

@[simp]
theorem coefficientEmbedding_galois (g : Gal(K/ℚ)) (σ : E →ₐ[ℚ] ℂ) (x : E) :
    coefficientEmbedding K E hK (galoisCoefficientEmbedding K E hK g σ) x =
      g (coefficientEmbedding K E hK σ x) := by
  apply Subtype.ext
  rfl

@[simp]
theorem galoisCoefficientEmbedding_one (σ : E →ₐ[ℚ] ℂ) :
    galoisCoefficientEmbedding K E hK 1 σ = σ := by
  ext x
  rfl

theorem galoisCoefficientEmbedding_mul (g h : Gal(K/ℚ)) (σ : E →ₐ[ℚ] ℂ) :
    galoisCoefficientEmbedding K E hK (g * h) σ =
      galoisCoefficientEmbedding K E hK g (galoisCoefficientEmbedding K E hK h σ) := by
  ext x
  change (g (h (coefficientEmbedding K E hK σ x)) : ℂ) =
    (g (coefficientEmbedding K E hK (galoisCoefficientEmbedding K E hK h σ) x) : ℂ)
  rw [coefficientEmbedding_galois]

/-- Changing scalar coefficients permutes the original embedding set. -/
def galoisCoefficientEmbeddingEquiv (g : Gal(K/ℚ)) : (E →ₐ[ℚ] ℂ) ≃ (E →ₐ[ℚ] ℂ) where
  toFun := galoisCoefficientEmbedding K E hK g
  invFun := galoisCoefficientEmbedding K E hK g⁻¹
  left_inv σ := by rw [← galoisCoefficientEmbedding_mul, inv_mul_cancel,
    galoisCoefficientEmbedding_one]
  right_inv σ := by rw [← galoisCoefficientEmbedding_mul, mul_inv_cancel,
    galoisCoefficientEmbedding_one]

variable [NumberField E]

/-- All restricted embeddings form a basis of the coefficient-valued rational dual. -/
def coefficientEmbeddingDualBasis : Module.Basis (E →ₐ[ℚ] ℂ) K (E →ₗ[ℚ] K) :=
  basisOfLinearIndependentOfCardEqFinrank' _
    ((linearIndependent_algHom_toLinearMap ℚ E K).comp _
      (coefficientEmbedding_injective K E hK))
    (by rw [AlgHom.card, Module.finrank_linearMap_self])

@[simp]
theorem coefficientEmbeddingDualBasis_apply (σ : E →ₐ[ℚ] ℂ) :
    coefficientEmbeddingDualBasis K E hK σ = (coefficientEmbedding K E hK σ).toLinearMap := by
  simp [coefficientEmbeddingDualBasis]

open Classical in
/-- The coefficient-field splitting is obtained by dualizing the embedding basis. -/
def coefficientFieldEquiv : K ⊗[ℚ] E ≃ₗ[K] ((E →ₐ[ℚ] ℂ) → K) :=
  (Module.evalEquiv K (K ⊗[ℚ] E)).trans
    ((coefficientEmbeddingDualBasis K E hK).map
      (LinearMap.liftBaseChangeEquiv K)).dualBasis.equivFun

open Classical in
theorem coefficientFieldEquiv_apply (x : K ⊗[ℚ] E) (σ : E →ₐ[ℚ] ℂ) :
    coefficientFieldEquiv K E hK x σ =
      (coefficientEmbedding K E hK σ).toLinearMap.liftBaseChange K x := by
  simp [coefficientFieldEquiv, Module.Basis.dualBasis_equivFun]

open Classical in
@[simp]
theorem coefficientFieldEquiv_tmul (z : K) (a : E) (σ : E →ₐ[ℚ] ℂ) :
    coefficientFieldEquiv K E hK (z ⊗ₜ[ℚ] a) σ = z * coefficientEmbedding K E hK σ a := by
  rw [coefficientFieldEquiv_apply]
  rfl

variable {E}
variable {U : Type*} [AddCommGroup U] [Module ℚ U] [Module E U] [IsScalarTower ℚ E U]
variable {H : WeightOneHodgeStructure U} (h : RankOneCMAction E H)

open Classical in
/-- The actual rank-one module splits over any field containing all embedding values. -/
def RankOneCMAction.coefficientEmbeddingEquiv : K ⊗[ℚ] U ≃ₗ[K] ((E →ₐ[ℚ] ℂ) → K) :=
  ((h.equivField.restrictScalars ℚ).baseChange ℚ K _ _).trans
    (coefficientFieldEquiv K E hK)

open Classical in
@[simp]
theorem RankOneCMAction.coefficientEmbeddingEquiv_tmul (z : K) (u : U) (σ : E →ₐ[ℚ] ℂ) :
    h.coefficientEmbeddingEquiv K hK (z ⊗ₜ[ℚ] u) σ =
      z * coefficientEmbedding K E hK σ (h.equivField u) := by
  simp [RankOneCMAction.coefficientEmbeddingEquiv]

open Classical in
/-- A normalized embedding basis using only the chosen field's coefficients. -/
def RankOneCMAction.coefficientEmbeddingBasis : Module.Basis (E →ₐ[ℚ] ℂ) K (K ⊗[ℚ] U) :=
  Module.Basis.ofEquivFun (h.coefficientEmbeddingEquiv K hK)

open Classical in
@[simp]
theorem RankOneCMAction.coefficientEmbeddingEquiv_basis (σ : E →ₐ[ℚ] ℂ) :
    h.coefficientEmbeddingEquiv K hK (h.coefficientEmbeddingBasis K hK σ) =
      Pi.single σ 1 := by
  simp [RankOneCMAction.coefficientEmbeddingBasis]

open Classical in
/-- The coefficient comparison agrees with every embedding coordinate. -/
theorem RankOneCMAction.complexEmbeddingEquiv_coefficientInclusion (x : K ⊗[ℚ] U) (σ : E →ₐ[ℚ] ℂ) :
    h.complexEmbeddingEquiv (coefficientInclusion K U x) σ =
      (h.coefficientEmbeddingEquiv K hK x σ : ℂ) := by
  induction x using TensorProduct.inductionOn with
  | tmul a u => simp
  | add x y hx hy => simp [hx, hy]

open Classical in
/-- Extending the normalized basis to `ℂ` gives the original complex basis exactly. -/
theorem RankOneCMAction.coefficientInclusion_embeddingBasis (σ : E →ₐ[ℚ] ℂ) :
    coefficientInclusion K U (h.coefficientEmbeddingBasis K hK σ) = h.embeddingBasis σ := by
  apply h.complexEmbeddingEquiv.injective
  ext τ
  rw [h.complexEmbeddingEquiv_coefficientInclusion K hK,
    h.coefficientEmbeddingEquiv_basis K hK, h.complexEmbeddingEquiv_embeddingBasis]
  by_cases he : σ = τ <;> simp [he]

open Classical in
/-- Embedding coordinates transform with the scalar coefficients. -/
theorem RankOneCMAction.coefficientEmbeddingEquiv_scalarConjugate (g : Gal(K/ℚ)) (x : K ⊗[ℚ] U)
    (σ : E →ₐ[ℚ] ℂ) :
    h.coefficientEmbeddingEquiv K hK (scalarConjugate ℚ K U g x)
        (galoisCoefficientEmbedding K E hK g σ) =
      g (h.coefficientEmbeddingEquiv K hK x σ) := by
  induction x using TensorProduct.inductionOn with
  | tmul a u => simp
  | add x y hx hy => simp [hx, hy]

open Classical in
/-- Scalar Galois conjugation permutes the normalized basis exactly. -/
theorem RankOneCMAction.scalarConjugate_coefficientEmbeddingBasis (g : Gal(K/ℚ)) (σ : E →ₐ[ℚ] ℂ) :
    scalarConjugate ℚ K U g (h.coefficientEmbeddingBasis K hK σ) =
      h.coefficientEmbeddingBasis K hK (galoisCoefficientEmbedding K E hK g σ) := by
  apply (h.coefficientEmbeddingEquiv K hK).injective
  apply funext
  intro τ
  obtain ⟨τ, rfl⟩ := (galoisCoefficientEmbeddingEquiv K E hK g).surjective τ
  change h.coefficientEmbeddingEquiv K hK
      (scalarConjugate ℚ K U g (h.coefficientEmbeddingBasis K hK σ))
        (galoisCoefficientEmbedding K E hK g τ) =
    h.coefficientEmbeddingEquiv K hK
      (h.coefficientEmbeddingBasis K hK (galoisCoefficientEmbedding K E hK g σ))
        (galoisCoefficientEmbedding K E hK g τ)
  rw [h.coefficientEmbeddingEquiv_scalarConjugate K hK,
    h.coefficientEmbeddingEquiv_basis K hK, h.coefficientEmbeddingEquiv_basis K hK]
  by_cases he : σ = τ
  · subst τ
    simp
  · have hne : galoisCoefficientEmbedding K E hK g σ ≠
        galoisCoefficientEmbedding K E hK g τ :=
      (galoisCoefficientEmbeddingEquiv K E hK g).injective.ne he
    simp [he, hne]

end

end LeanPool.CMHodgeStructures
