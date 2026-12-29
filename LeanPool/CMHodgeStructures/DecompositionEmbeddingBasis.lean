/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.CMHodgeStructures.Decomposition
public import LeanPool.CMHodgeStructures.EmbeddingHodgeType
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.Module.Rat

/-!
# Embedding basis for a CM decomposition with different fields

Complexification commutes with the actual internal direct sum. Applying the
embedding basis construction on each summand therefore gives a basis of the
whole weight-one space. Its vectors are the images under the actual subspace
inclusions, and their signs retain their geometric Hodge types.

Copied from openai/math, commit 0364b3e (Apache-2.0),
`lean/OAI/AlgebraicGeometry/ComplexMultiplication/DecompositionEmbeddingBasis.lean`.
Modified for Lean Pool: see `LeanPool.CMHodgeStructures`.
-/

@[expose] public section

noncomputable section

namespace LeanPool.CMHodgeStructures

/-- The dependent direct-sum basis inserts each component basis vector into its own summand. -/
theorem directSumBasis_apply {R I : Type*} [Semiring R] [DecidableEq I]
    {M J : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (basis : ∀ i, Module.Basis (J i) R (M i)) (i : I) (j : J i) :
    (DFinsupp.basis basis) ⟨i, j⟩ = DirectSum.lof R I M i (basis i j) := by
  simp only [DFinsupp.basis, DFinsupp.mapRange.linearEquiv, Module.Basis.coe_ofRepr,
    LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    sigmaFinsuppLequivDFinsupp_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
    EquivLike.coe_coe, sigmaFinsuppAddEquivDFinsupp_apply, sigmaFinsuppEquivDFinsupp_single]
  change DFinsupp.mapRange (fun k => (basis k).repr.symm)
    (fun k => map_zero _) (DFinsupp.single i (Finsupp.single j 1)) = _
  rw [DFinsupp.mapRange_single, Module.Basis.repr_symm_single, one_smul]
  rfl

end LeanPool.CMHodgeStructures

namespace LeanPool.CMHodgeStructures.CMDecomposition

open scoped DirectSum TensorProduct

variable {U : Type*} [AddCommGroup U] [Module ℚ U]
variable {H : WeightOneHodgeStructure U} (D : CMDecomposition H)

local instance (i : Fin D.numberOfComponents) : NumberField (D.component i).field :=
  (D.component i).cm.numberField

/-- The sum of complexified summands is the complexification of the original
space, using the same internal sum map as the rational decomposition. -/
def complexDirectSumEquiv :
    (⨁ i, Complexification (D.component i).subspace) ≃ₗ[ℂ] Complexification U :=
  (TensorProduct.directSumRight ℚ ℂ ℂ (fun i => (D.component i).subspace)).symm.trans
    (D.linearEquiv.baseChange ℚ ℂ _ _)

@[simp]
theorem complexDirectSumEquiv_lof_tmul (i : Fin D.numberOfComponents) (z : ℂ)
    (u : (D.component i).subspace) :
    D.complexDirectSumEquiv
      (DirectSum.lof ℂ _ (fun i => Complexification (D.component i).subspace) i (z ⊗ₜ[ℚ] u)) =
      z ⊗ₜ[ℚ] (u : U) := by
  simp [CMDecomposition.complexDirectSumEquiv]

/-- On an entire complexified component, the map is its actual scalar-extended inclusion. -/
theorem complexDirectSumEquiv_lof (i : Fin D.numberOfComponents)
    (x : Complexification (D.component i).subspace) :
    D.complexDirectSumEquiv
      (DirectSum.lof ℂ _ (fun i => Complexification (D.component i).subspace) i x) =
      (D.component i).subspace.subtype.baseChange ℂ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z u => simp

/-- The basis of one summand indexed by embeddings of that summand's own field. -/
def componentEmbeddingBasis (i : Fin D.numberOfComponents) :
    Module.Basis ((D.component i).field →ₐ[ℚ] ℂ) ℂ
      (Complexification (D.component i).subspace) :=
  (D.component i).cm.embeddingBasis

/-- Basis indices retain both the component and the embedding of its field. -/
abbrev EmbeddingIndex := Σ i : Fin D.numberOfComponents, (D.component i).field →ₐ[ℚ] ℂ

instance embeddingIndexFintype : Fintype D.EmbeddingIndex :=
  inferInstanceAs (Fintype (Σ i : Fin D.numberOfComponents, (D.component i).field →ₐ[ℚ] ℂ))

/-- All embedding lines together form a basis of the actual complexified space. -/
def embeddingBasis : Module.Basis D.EmbeddingIndex ℂ (Complexification U) :=
  (DFinsupp.basis D.componentEmbeddingBasis).map D.complexDirectSumEquiv

/-- Each global basis vector is included from its actual rational Hodge summand. -/
theorem embeddingBasis_apply (i : Fin D.numberOfComponents) (σ : (D.component i).field →ₐ[ℚ] ℂ) :
    D.embeddingBasis ⟨i, σ⟩ =
      (D.component i).subspace.subtype.baseChange ℂ (D.componentEmbeddingBasis i σ) := by
  change D.complexDirectSumEquiv ((DFinsupp.basis D.componentEmbeddingBasis) ⟨i, σ⟩) = _
  rw [directSumBasis_apply]
  exact D.complexDirectSumEquiv_lof i _

/-- Each sign is attached to its own field's actual embedding line. -/
def embeddingSign (j : D.EmbeddingIndex) : Bool :=
  (D.component j.1).cm.embeddingSign j.2

/-- Conjugation acts within each component's embedding set. -/
def conjugateIndex (j : D.EmbeddingIndex) : D.EmbeddingIndex :=
  ⟨j.1, conjugateEmbedding j.2⟩

@[simp]
theorem conjugateIndex_involutive (j : D.EmbeddingIndex) :
    D.conjugateIndex (D.conjugateIndex j) = j := by
  rcases j with ⟨i, σ⟩
  exact congrArg (fun τ => (⟨i, τ⟩ : D.EmbeddingIndex)) (conjugateEmbedding_involutive σ)

/-- Positive signs identify holomorphic basis vectors in the whole space. -/
theorem embeddingBasis_holomorphic (j : D.EmbeddingIndex) (hj : D.embeddingSign j = true) :
    D.embeddingBasis j ∈ H.holomorphic := by
  rcases j with ⟨i, σ⟩
  rw [D.embeddingBasis_apply]
  apply (D.component i).inclusion_hodge
  exact ((D.component i).cm.embeddingBasis_mem_holomorphic_iff σ).mpr hj

/-- Negative signs identify antiholomorphic basis vectors in the whole space. -/
theorem embeddingBasis_antiholomorphic (j : D.EmbeddingIndex) (hj : D.embeddingSign j = false) :
    D.embeddingBasis j ∈ H.antiholomorphic := by
  rcases j with ⟨i, σ⟩
  rw [D.embeddingBasis_apply]
  apply (D.component i).inclusion_hodge.map_antiholomorphic
  exact ((D.component i).cm.embeddingBasis_mem_antiholomorphic_iff σ).mpr hj

/-- The sign functions remain odd when the decomposition uses different CM fields. -/
theorem embeddingSign_conjugate (j : D.EmbeddingIndex) :
    D.embeddingSign (D.conjugateIndex j) = !D.embeddingSign j :=
  (D.component j.1).cm.embeddingSign_conjugate j.2

/-- Every vector has a finite, unique expansion in these actual embedding lines. -/
theorem sum_embeddingBasis (x : Complexification U) :
    ∑ j, D.embeddingBasis.repr x j • D.embeddingBasis j = x :=
  D.embeddingBasis.sum_repr x

end LeanPool.CMHodgeStructures.CMDecomposition

namespace LeanPool.CMHodgeStructures

/-!
# The full weight-one Hodge subspaces in the CM basis

The positive and negative embedding vectors span precisely the given
holomorphic and antiholomorphic subspaces. In particular, the nonzero
coordinates of a pure vector have its assigned Hodge sign.
-/

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

section

/-- Select one of the two given weight-one Hodge subspaces by its sign. -/
def WeightOneHodgeStructure.signSubspace (H : WeightOneHodgeStructure U) (b : Bool) :
    Submodule ℂ (Complexification U) := if b then H.holomorphic else H.antiholomorphic

theorem WeightOneHodgeStructure.signSubspace_isCompl (H : WeightOneHodgeStructure U) (b : Bool) :
    IsCompl (H.signSubspace b) (H.signSubspace (!b)) := by
  cases b
  · exact H.complementary.symm
  · exact H.complementary

end

variable {H : WeightOneHodgeStructure U} (D : CMDecomposition H)

theorem CMDecomposition.embeddingBasis_mem_signSubspace (j : D.EmbeddingIndex) :
    D.embeddingBasis j ∈ H.signSubspace (D.embeddingSign j) := by
  cases he : D.embeddingSign j
  · exact D.embeddingBasis_antiholomorphic j he
  · exact D.embeddingBasis_holomorphic j he

/-- Each prescribed Hodge subspace is the span of exactly its embedding basis vectors. -/
theorem CMDecomposition.signSubspace_eq_span_embeddingBasis (b : Bool) :
    H.signSubspace b = Submodule.span ℂ (D.embeddingBasis '' {j | D.embeddingSign j = b}) := by
  apply le_antisymm
  · intro x hx
    let P := (H.signSubspace b).projection (H.signSubspace (!b)) (H.signSubspace_isCompl b)
    have hp : P x = x := Submodule.projection_apply_of_mem_left (H.signSubspace_isCompl b) hx
    have he := congrArg P (D.embeddingBasis.sum_repr x)
    rw [hp] at he
    rw [← he]
    simp only [map_sum, map_smul]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : D.embeddingSign j = b
    · have hm : D.embeddingBasis j ∈ H.signSubspace b :=
        hj ▸ D.embeddingBasis_mem_signSubspace j
      have hb : P (D.embeddingBasis j) = D.embeddingBasis j :=
        Submodule.projection_apply_of_mem_left (H.signSubspace_isCompl b) hm
      rw [hb]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · have hj' : D.embeddingSign j = !b := by
        cases b <;> cases heq : D.embeddingSign j <;> simp_all
      have hm : D.embeddingBasis j ∈ H.signSubspace (!b) :=
        hj' ▸ D.embeddingBasis_mem_signSubspace j
      have hb : P (D.embeddingBasis j) = 0 :=
        Submodule.projection_apply_of_mem_right (H.signSubspace_isCompl b) hm
      rw [hb, smul_zero]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro x ⟨j, hj, rfl⟩
    exact hj ▸ D.embeddingBasis_mem_signSubspace j

/-- A nonzero coordinate of a pure weight-one vector has the same Hodge sign. -/
theorem CMDecomposition.embeddingBasis_repr_sign {b : Bool} {x : Complexification U}
    (hx : x ∈ H.signSubspace b) (j : D.EmbeddingIndex)
    (hj : D.embeddingBasis.repr x j ≠ 0) : D.embeddingSign j = b := by
  rw [D.signSubspace_eq_span_embeddingBasis b] at hx
  exact D.embeddingBasis.mem_span_image.mp hx (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hj))

end LeanPool.CMHodgeStructures

end
