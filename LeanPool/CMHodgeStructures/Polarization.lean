/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.CMHodgeStructures.TraceForm
public import Mathlib.Basic.Complex.BigOperators

/-!
# Rational polarizations of the constructed CM Hodge structures

The trace pairing vanishes on each pure weight-one type. With the
conjugation-in-the-first-slot convention, `i · Q(u, conjugate(u))`
is real and strictly positive on every nonzero holomorphic vector.
Its positivity is an explicit sum of squared embedding coordinates with
the positive imaginary coefficients supplied by weak approximation.
Integrality on a lattice and geometric realization are separate steps.

Copied from openai/math, commit 0364b3e (Apache-2.0),
`lean/OAI/AlgebraicGeometry/ComplexMultiplication/CM/Polarization.lean`.
Modified for Lean Pool: see `LeanPool.CMHodgeStructures`.
-/

@[expose] public section

namespace LeanPool.CMHodgeStructures

noncomputable section

open scoped TensorProduct

/-- Rational weight-one polarization data on the actual complexification.
The positivity convention is `i · Q(u, conjugate(u)) > 0` for holomorphic `u`. -/
structure WeightOnePolarization {U : Type*} [AddCommGroup U] [Module ℚ U]
    (H : WeightOneHodgeStructure U) where
  /-- The rational bilinear form. -/
  form : LinearMap.BilinForm ℚ U
  alternating : form.IsAlt
  nondegenerate : form.Nondegenerate
  holomorphic_isotropic : ∀ u ∈ H.holomorphic, ∀ v ∈ H.holomorphic, form.baseChange ℂ u v = 0
  hodge_self_real : ∀ u, (Complex.I * form.baseChange ℂ u (coefficientConjugation U u)).im = 0
  hodge_positive : ∀ u ∈ H.holomorphic, u ≠ 0 →
    0 < (Complex.I * form.baseChange ℂ u (coefficientConjugation U u)).re

variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

/-- Reindexing the trace formula by conjugate embeddings gives its sesquilinear expression. -/
theorem cmTracePairing_conjugate (ξ : E) (u v : Complexification E) :
    (cmTracePairing E ξ).baseChange ℂ u (coefficientConjugation E v) =
      ∑ σ : E →ₐ[ℚ] ℂ, star (σ ξ) * fieldComplexificationEquiv E u σ *
        star (fieldComplexificationEquiv E v σ) := by
  rw [cmTracePairing_complex]
  simp only [fieldComplexificationEquiv_conjugation]
  let e : Equiv.Perm (E →ₐ[ℚ] ℂ) :=
    ⟨conjugateEmbedding, conjugateEmbedding, conjugateEmbedding_involutive,
    conjugateEmbedding_involutive⟩
  let f (σ : E →ₐ[ℚ] ℂ) := σ ξ * fieldComplexificationEquiv E u (conjugateEmbedding σ) *
    star (fieldComplexificationEquiv E v (conjugateEmbedding σ))
  change (∑ σ, f σ) = _
  rw [← Equiv.sum_comp e f]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [f, e, Equiv.coe_fn_mk, conjugateEmbedding_involutive, conjugateEmbedding_apply]

/-- The imaginary coefficient is the weight of the squared coordinate in the Hodge metric. -/
theorem complex_trace_positive_weight (z a : ℂ) :
    (Complex.I * (star z * a * star a)).re = z.im * Complex.normSq a := by
  change (Complex.I * ((starRingEnd ℂ) z * a * (starRingEnd ℂ) a)).re = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.normSq_apply]
  ring

theorem complex_trace_real_weight (z a : ℂ) :
    (star z * a * star a).re = z.re * Complex.normSq a := by
  change ((starRingEnd ℂ) z * a * (starRingEnd ℂ) a).re = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- The Hodge metric is the weighted sum of squared embedding coordinates. -/
theorem cmTracePairing_hodge_norm (ξ : E) (u : Complexification E) :
    (Complex.I * (cmTracePairing E ξ).baseChange ℂ u (coefficientConjugation E u)).re =
      ∑ σ : E →ₐ[ℚ] ℂ, (σ ξ).im * Complex.normSq (fieldComplexificationEquiv E u σ) := by
  rw [cmTracePairing_conjugate, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl (fun σ _ => complex_trace_positive_weight _ _)

variable {E} (ε : CMEmbeddingType E)

/-- The trace pairing vanishes on pairs of vectors of the same pure Hodge type. -/
theorem CMEmbeddingType.tracePairing_type_isotropic (b : Bool) (u v : Complexification E)
    (hu : u ∈ ε.subspace b) (hv : v ∈ ε.subspace b) :
    ε.tracePairing.baseChange ℂ u v = 0 := by
  rw [CMEmbeddingType.tracePairing, cmTracePairing_complex]
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hz : fieldComplexificationEquiv E u (conjugateEmbedding σ) = 0
  · simp only [hz, mul_zero, zero_mul]
  · have hs := (ε.mem_subspace_iff b u).mp hu (conjugateEmbedding σ) hz
    have ht : fieldComplexificationEquiv E v σ = 0 := by
      by_contra hn
      have he := (ε.mem_subspace_iff b v).mp hv σ hn
      rw [ε.property, he] at hs
      cases b <;> simp at hs
    simp only [ht, mul_zero]

/-- Alternation of the rational trace form gives a real self-pairing after multiplication by `i`. -/
theorem CMEmbeddingType.tracePairing_hodge_self_real (u : Complexification E) :
    (Complex.I * ε.tracePairing.baseChange ℂ u (coefficientConjugation E u)).im = 0 := by
  rw [CMEmbeddingType.tracePairing, cmTracePairing_conjugate]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.re_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rw [complex_trace_real_weight, ε.imaginaryElement_re, zero_mul]

/-- The constructed trace form satisfies strict Hodge positivity. -/
theorem CMEmbeddingType.tracePairing_hodge_positive (u : Complexification E)
    (hu : u ∈ ε.hodgeStructure.holomorphic)
    (hne : u ≠ 0) :
    0 < (Complex.I * ε.tracePairing.baseChange ℂ u (coefficientConjugation E u)).re := by
  rw [CMEmbeddingType.tracePairing, cmTracePairing_hodge_norm]
  have hsign : ∀ σ, fieldComplexificationEquiv E u σ ≠ 0 → ε.val σ = true :=
    (ε.mem_subspace_iff true u).mp hu
  have hpos (σ : E →ₐ[ℚ] ℂ) (hσ : fieldComplexificationEquiv E u σ ≠ 0) :
      0 < (σ ε.imaginaryElement).im * Complex.normSq (fieldComplexificationEquiv E u σ) :=
    mul_pos (ε.imaginaryElement_positive σ (hsign σ hσ)) (Complex.normSq_pos.mpr hσ)
  have hn : ∀ σ ∈ (Finset.univ : Finset (E →ₐ[ℚ] ℂ)),
      0 ≤ (σ ε.imaginaryElement).im * Complex.normSq (fieldComplexificationEquiv E u σ) := by
    intro σ _
    by_cases hσ : fieldComplexificationEquiv E u σ = 0
    · simp [hσ]
    · exact (hpos σ hσ).le
  apply (Finset.sum_pos_iff_of_nonneg hn).mpr
  have hex : ∃ σ : E →ₐ[ℚ] ℂ, fieldComplexificationEquiv E u σ ≠ 0 := by
    by_contra! hz
    apply hne
    apply (fieldComplexificationEquiv E).injective
    apply funext
    intro σ
    simpa only [map_zero, Pi.zero_apply] using hz σ
  obtain ⟨σ, hσ⟩ := hex
  exact ⟨σ, Finset.mem_univ σ, hpos σ hσ⟩

/-- Every constructed rank-one CM Hodge structure is rationally polarizable. -/
def CMEmbeddingType.polarization : WeightOnePolarization ε.hodgeStructure where
  form := ε.tracePairing
  alternating := ε.tracePairing_isAlt
  nondegenerate := ε.tracePairing_nondegenerate
  holomorphic_isotropic u hu v hv := ε.tracePairing_type_isotropic true u v hu hv
  hodge_self_real := ε.tracePairing_hodge_self_real
  hodge_positive := ε.tracePairing_hodge_positive

end

end LeanPool.CMHodgeStructures
