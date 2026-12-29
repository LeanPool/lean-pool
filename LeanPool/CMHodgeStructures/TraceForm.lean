/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.CMHodgeStructures.ImaginaryElement
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Trace.Basic

/-!
# The rational trace pairing for a CM type

For a totally imaginary element `ξ`, the pairing is
`(x,y) ↦ Tr(ξ · c(x) · y)`. It is alternating, and is nondegenerate
whenever `ξ` is nonzero. The scalar extension is computed in the actual
embedding coordinates, preparing its Hodge positivity calculation.

Copied from openai/math, commit 0364b3e (Apache-2.0),
`lean/OAI/AlgebraicGeometry/ComplexMultiplication/CM/TraceForm.lean`.
Modified for Lean Pool: see `LeanPool.CMHodgeStructures`.
-/

@[expose] public section

namespace LeanPool.CMHodgeStructures

noncomputable section

open scoped TensorProduct

variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

/-- Intrinsic CM conjugation as a rational algebra automorphism. -/
def cmFieldConjugation : E ≃ₐ[ℚ] E :=
  (NumberField.IsCMField.complexConj E).restrictScalars ℚ

@[simp]
theorem cmFieldConjugation_involutive (x : E) : cmFieldConjugation E (cmFieldConjugation E x) = x :=
  NumberField.IsCMField.complexConj_apply_apply E x

theorem cmFieldConjugation_embedding (σ : E →ₐ[ℚ] ℂ) (x : E) :
    σ (cmFieldConjugation E x) = star (σ x) :=
  NumberField.IsCMField.complexEmbedding_complexConj E σ.toRingHom x

/-- The rational trace pairing, with conjugation in its first slot. -/
def cmTracePairing (ξ : E) : LinearMap.BilinForm ℚ E :=
  (Algebra.traceForm ℚ E).compl₁₂ (ξ • (cmFieldConjugation E).toLinearMap) LinearMap.id

@[simp]
theorem cmTracePairing_apply (ξ x y : E) :
    cmTracePairing E ξ x y = Algebra.trace ℚ E (ξ * cmFieldConjugation E x * y) := rfl

/-- A totally imaginary coefficient makes the trace pairing skew-symmetric. -/
theorem cmTracePairing_skew (ξ : E) (hξ : cmFieldConjugation E ξ = -ξ) (x y : E) :
    cmTracePairing E ξ x y = -cmTracePairing E ξ y x := by
  calc
    cmTracePairing E ξ x y =
        Algebra.trace ℚ E (cmFieldConjugation E (ξ * cmFieldConjugation E x * y)) :=
      (Algebra.trace_eq_of_algEquiv (cmFieldConjugation E) _).symm
    _ = Algebra.trace ℚ E (-(ξ * cmFieldConjugation E y * x)) := by
      congr 1
      rw [map_mul, map_mul, hξ, cmFieldConjugation_involutive]
      ring
    _ = -cmTracePairing E ξ y x := map_neg _ _

theorem cmTracePairing_isAlt (ξ : E) (hξ : cmFieldConjugation E ξ = -ξ) :
    (cmTracePairing E ξ).IsAlt := by
  intro x
  have hs := cmTracePairing_skew E ξ hξ x x
  linarith

/-- Nondegeneracy follows from the separable field trace and the invertibility of `ξ`. -/
theorem cmTracePairing_nondegenerate (ξ : E) (hξ : ξ ≠ 0) :
    (cmTracePairing E ξ).Nondegenerate := by
  constructor
  · intro x hx
    have hz : ξ * cmFieldConjugation E x = 0 :=
      (traceForm_nondegenerate ℚ E).1 _ hx
    have hc := (mul_eq_zero.mp hz).resolve_left hξ
    apply (cmFieldConjugation E).injective
    simpa only [map_zero] using hc
  · intro y hy
    apply (traceForm_nondegenerate ℚ E).2 y
    intro z
    change Algebra.trace ℚ E (z * y) = 0
    have hz := hy (cmFieldConjugation E (ξ⁻¹ * z))
    simpa only [cmTracePairing_apply, cmFieldConjugation_involutive, ← mul_assoc,
      mul_inv_cancel₀ hξ, one_mul] using hz

/-- The actual complex base change of the rational pairing, expressed in embedding coordinates. -/
theorem cmTracePairing_complex (ξ : E) (u v : Complexification E) :
    (cmTracePairing E ξ).baseChange ℂ u v =
      ∑ σ : E →ₐ[ℚ] ℂ, σ ξ * fieldComplexificationEquiv E u (conjugateEmbedding σ) *
        fieldComplexificationEquiv E v σ := by
  induction u using TensorProduct.inductionOn with
  | add u w hu hw =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hu, hw, mul_add, add_mul,
      Finset.sum_add_distrib]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw =>
      simp only [map_add, Pi.add_apply, hv, hw, mul_add, Finset.sum_add_distrib]
    | tmul b y =>
      rw [LinearMap.BilinForm.baseChange_tmul, cmTracePairing_apply]
      rw [Algebra.smul_def]
      rw [trace_eq_sum_embeddings ℂ]
      simp only [map_mul, cmFieldConjugation_embedding, fieldComplexificationEquiv_tmul,
        conjugateEmbedding_apply]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      ring

variable {E} (ε : CMEmbeddingType E)

/-- The rational pairing associated to the imaginary element constructed by weak approximation. -/
def CMEmbeddingType.tracePairing : LinearMap.BilinForm ℚ E := cmTracePairing E ε.imaginaryElement

theorem CMEmbeddingType.tracePairing_isAlt : ε.tracePairing.IsAlt :=
  cmTracePairing_isAlt E ε.imaginaryElement ε.imaginaryElement_conjugate

theorem CMEmbeddingType.tracePairing_nondegenerate : ε.tracePairing.Nondegenerate :=
  cmTracePairing_nondegenerate E ε.imaginaryElement ε.imaginaryElement_ne_zero

end

end LeanPool.CMHodgeStructures
