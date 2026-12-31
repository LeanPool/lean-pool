/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.CMHodgeStructures.WeightOne
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Complex embedding decomposition of rank-one CM modules

The decomposition is constructed from actual field embeddings. Their linear
independence and the separable extension degree give a basis of the dual;
dualizing gives the canonical evaluation isomorphism on complexification.
No splitting isomorphism or eigenspace dimension is assumed.

Copied from openai/math, commit 0364b3e (Apache-2.0),
`lean/OAI/AlgebraicGeometry/ComplexMultiplication/EmbeddingDecomposition.lean`.
Modified for Lean Pool: see `LeanPool.CMHodgeStructures`.
-/

@[expose] public section

namespace LeanPool.CMHodgeStructures

noncomputable section

open scoped TensorProduct

variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E]

/-- The complex embeddings of a number field form a basis of its
complex-valued rational-linear dual. -/
def complexEmbeddingBasis : Module.Basis (E →ₐ[ℚ] ℂ) ℂ (E →ₗ[ℚ] ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_algHom_toLinearMap ℚ E ℂ)
    (by rw [AlgHom.card, Module.finrank_linearMap_self])

@[simp]
theorem complexEmbeddingBasis_apply (σ : E →ₐ[ℚ] ℂ) :
    complexEmbeddingBasis E σ = σ.toLinearMap := by
  simp [complexEmbeddingBasis]

/-- Extending each embedding gives the dual basis of the complexification. -/
def complexifiedEmbeddingBasis :
    Module.Basis (E →ₐ[ℚ] ℂ) ℂ (Module.Dual ℂ (Complexification E)) :=
  (complexEmbeddingBasis E).map (LinearMap.liftBaseChangeEquiv ℂ)

@[simp]
theorem complexifiedEmbeddingBasis_apply (σ : E →ₐ[ℚ] ℂ) (x : Complexification E) :
    complexifiedEmbeddingBasis E σ x = σ.toLinearMap.liftBaseChange ℂ x := by
  simp [complexifiedEmbeddingBasis]

open Classical in
/-- Canonical splitting of the complexification into all embedding coordinates. -/
def fieldComplexificationEquiv : Complexification E ≃ₗ[ℂ] ((E →ₐ[ℚ] ℂ) → ℂ) :=
  (Module.evalEquiv ℂ (Complexification E)).trans
    (complexifiedEmbeddingBasis E).dualBasis.equivFun

open Classical in
theorem fieldComplexificationEquiv_apply (x : Complexification E) (σ : E →ₐ[ℚ] ℂ) :
    fieldComplexificationEquiv E x σ = σ.toLinearMap.liftBaseChange ℂ x := by
  simp [fieldComplexificationEquiv, Module.Basis.dualBasis_equivFun]

@[simp]
theorem fieldComplexificationEquiv_tmul (z : ℂ) (a : E) (σ : E →ₐ[ℚ] ℂ) :
    fieldComplexificationEquiv E (z ⊗ₜ[ℚ] a) σ = z * σ a := by
  rw [fieldComplexificationEquiv_apply]
  rfl

open Classical in
/-- The coordinate idempotent for an embedding, as a vector in the actual
complexified field. -/
def embeddingVector (σ : E →ₐ[ℚ] ℂ) : Complexification E :=
  (fieldComplexificationEquiv E).symm (Pi.single σ 1)

open Classical in
@[simp]
theorem fieldComplexificationEquiv_embeddingVector (σ : E →ₐ[ℚ] ℂ) :
    fieldComplexificationEquiv E (embeddingVector E σ) = Pi.single σ 1 :=
  (fieldComplexificationEquiv E).apply_symm_apply _

/-- Multiplication by a field element acts diagonally on these coordinates. -/
theorem fieldComplexificationEquiv_scalar (a : E) (x : Complexification E)
    (σ : E →ₐ[ℚ] ℂ) :
    fieldComplexificationEquiv E ((scalarEndomorphism E a).baseChange ℂ x) σ =
      σ a * fieldComplexificationEquiv E x σ := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, mul_add]
  | tmul z b =>
    simp [scalarEndomorphism, mul_left_comm]

open Classical in
/-- Each coordinate vector is an eigenvector for every element of the field. -/
theorem embeddingVector_eigen (a : E) (σ : E →ₐ[ℚ] ℂ) :
    (scalarEndomorphism E a).baseChange ℂ (embeddingVector E σ) =
      σ a • embeddingVector E σ := by
  classical
  apply (fieldComplexificationEquiv E).injective
  ext τ
  rw [fieldComplexificationEquiv_scalar, map_smul,
    fieldComplexificationEquiv_embeddingVector]
  by_cases h : σ = τ
  · subst τ
    simp
  · simp [h]

open Classical in
/-- None of the embedding lines is a zero space. -/
theorem embeddingVector_ne_zero (σ : E →ₐ[ℚ] ℂ) : embeddingVector E σ ≠ 0 := by
  intro h
  have he := congrArg (fun x => fieldComplexificationEquiv E x σ) h
  simp at he

/-- The embedding vectors form a basis, not just a family of eigenvectors. -/
def fieldEmbeddingBasis : Module.Basis (E →ₐ[ℚ] ℂ) ℂ (Complexification E) :=
  Module.Basis.ofEquivFun (fieldComplexificationEquiv E)

open Classical in
@[simp]
theorem fieldEmbeddingBasis_apply (σ : E →ₐ[ℚ] ℂ) :
    fieldEmbeddingBasis E σ = embeddingVector E σ := by
  simp [fieldEmbeddingBasis, embeddingVector]

section ModuleAction

variable (U : Type*) [AddCommGroup U] [Module ℚ U] [Module E U] [IsScalarTower ℚ E U]

/-- The simultaneous eigenspace of the actual scalar action for an embedding. -/
def embeddingSpace (σ : E →ₐ[ℚ] ℂ) : Submodule ℂ (Complexification U) :=
  ⨅ a : E, Module.End.eigenspace ((scalarEndomorphism (U := U) E a).baseChange ℂ) (σ a)

omit [NumberField E] [IsScalarTower ℚ E U] in
@[simp]
theorem mem_embeddingSpace (σ : E →ₐ[ℚ] ℂ) (x : Complexification U) :
    x ∈ embeddingSpace E U σ ↔
      ∀ a : E, (scalarEndomorphism E a).baseChange ℂ x = σ a • x := by
  simp only [embeddingSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

end ModuleAction

variable {E}
variable {U : Type*} [AddCommGroup U] [Module ℚ U] [Module E U] [IsScalarTower ℚ E U]
variable {H : WeightOneHodgeStructure U} (h : RankOneCMAction E H)

/-- Complexification of the actual rank-one module, with all its embedding
coordinates. The choice of a field-linear generator only normalizes the vectors. -/
def RankOneCMAction.complexEmbeddingEquiv : Complexification U ≃ₗ[ℂ] ((E →ₐ[ℚ] ℂ) → ℂ) :=
  ((h.equivField.restrictScalars ℚ).baseChange ℚ ℂ _ _).trans
    (fieldComplexificationEquiv E)

@[simp]
theorem RankOneCMAction.complexEmbeddingEquiv_tmul (z : ℂ) (u : U) (σ : E →ₐ[ℚ] ℂ) :
    h.complexEmbeddingEquiv (z ⊗ₜ[ℚ] u) σ = z * σ (h.equivField u) := by
  simp [RankOneCMAction.complexEmbeddingEquiv]

/-- Scalar multiplication on the rank-one module is diagonal in its
embedding coordinates. -/
theorem RankOneCMAction.complexEmbeddingEquiv_scalar (a : E) (x : Complexification U)
    (σ : E →ₐ[ℚ] ℂ) :
    h.complexEmbeddingEquiv ((scalarEndomorphism E a).baseChange ℂ x) σ =
      σ a * h.complexEmbeddingEquiv x σ := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, mul_add]
  | tmul z u => simp [scalarEndomorphism, mul_left_comm]

/-- A basis of the complexified rank-one module indexed by field embeddings. -/
def RankOneCMAction.embeddingBasis : Module.Basis (E →ₐ[ℚ] ℂ) ℂ (Complexification U) :=
  Module.Basis.ofEquivFun h.complexEmbeddingEquiv

open Classical in
@[simp]
theorem RankOneCMAction.complexEmbeddingEquiv_embeddingBasis (σ : E →ₐ[ℚ] ℂ) :
    h.complexEmbeddingEquiv (h.embeddingBasis σ) = Pi.single σ 1 := by
  simp [RankOneCMAction.embeddingBasis]

open Classical in
/-- Every embedding basis vector has the specified eigenvalue for every
field scalar. -/
theorem RankOneCMAction.embeddingBasis_eigen (a : E) (σ : E →ₐ[ℚ] ℂ) :
    (scalarEndomorphism E a).baseChange ℂ (h.embeddingBasis σ) =
      σ a • h.embeddingBasis σ := by
  apply h.complexEmbeddingEquiv.injective
  ext τ
  rw [h.complexEmbeddingEquiv_scalar, map_smul, h.complexEmbeddingEquiv_embeddingBasis]
  by_cases he : σ = τ
  · subst τ
    simp
  · simp [he]

/-- An eigenvector belonging to one embedding has zero coordinates at every
other embedding. Distinct field embeddings are separated by a field element. -/
theorem RankOneCMAction.embeddingSpace_coordinate_zero (σ τ : E →ₐ[ℚ] ℂ) (hne : τ ≠ σ)
    {x : Complexification U} (hx : x ∈ embeddingSpace E U σ) :
    h.complexEmbeddingEquiv x τ = 0 := by
  have ha : ∃ a : E, τ a ≠ σ a := by
    by_contra hnot
    push Not at hnot
    exact hne (AlgHom.ext hnot)
  obtain ⟨a, ha⟩ := ha
  have he := congrArg (fun y => h.complexEmbeddingEquiv y τ)
    ((mem_embeddingSpace E U σ x).mp hx a)
  rw [h.complexEmbeddingEquiv_scalar, map_smul] at he
  change τ a * h.complexEmbeddingEquiv x τ = σ a * h.complexEmbeddingEquiv x τ at he
  by_contra hz
  exact ha (mul_right_cancel₀ hz he)

open Classical in
/-- Each simultaneous eigenspace is exactly the line of its embedding
basis vector. This excludes extra vectors with the same eigencharacter. -/
theorem RankOneCMAction.embeddingSpace_eq_span (σ : E →ₐ[ℚ] ℂ) :
    embeddingSpace E U σ = ℂ ∙ h.embeddingBasis σ := by
  apply le_antisymm
  · intro x hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨h.complexEmbeddingEquiv x σ, ?_⟩
    apply h.complexEmbeddingEquiv.injective
    ext τ
    rw [map_smul, h.complexEmbeddingEquiv_embeddingBasis]
    by_cases he : τ = σ
    · subst τ
      simp
    · rw [h.embeddingSpace_coordinate_zero σ τ he hx]
      simp [Ne.symm he]
  · apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact (mem_embeddingSpace E U σ _).mpr (fun a => h.embeddingBasis_eigen a σ)

include h in
/-- The joint eigenspaces in a rank-one CM module are genuinely one-dimensional. -/
theorem RankOneCMAction.embeddingSpace_finrank (σ : E →ₐ[ℚ] ℂ) :
    Module.finrank ℂ (embeddingSpace E U σ) = 1 := by
  rw [h.embeddingSpace_eq_span]
  exact finrank_span_singleton (h.embeddingBasis.ne_zero σ)

end

end LeanPool.CMHodgeStructures
