/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertPauliForms

/-! Source-faithful two-fractional-eigenvector perturbation, with actual domain
forms. The full form-trace identity and domain membership from finite trace
are deliberately outside this theorem's scope. -/

@[expose] public section

noncomputable section
open Matrix InnerProductSpace
open scoped ComplexOrder
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem diagonal_complement (occ : Fin 2 → ℝ) :
    Matrix.diagonal (fun i => ((1 - occ i : ℝ) : ℂ)) =
      (1 : H2) - Matrix.diagonal (fun i => (occ i : ℂ)) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  simp

/-- Both perturbed operators are positive contractions on the whole Hilbert
space. Only the two eigenvalues must be interior; the complement may touch 0 or 1. -/
theorem global_fractional_perturb (G : H →L[ℂ] H) (hp : G.IsPositive)
    (hc : (1 - G).IsPositive) (f : Fin 2 → H) (hf : Orthonormal ℂ f)
    (occ : Fin 2 → ℝ) (heig : ∀ i, G (f i) = (occ i : ℂ) • f i)
    (hocc : ∀ i, 0 < occ i ∧ occ i < 1) (M : H2) (hM : M.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ (G + ε • lift f M).IsPositive ∧
      (1 - (G + ε • lift f M)).IsPositive ∧ (G - ε • lift f M).IsPositive ∧
      (1 - (G - ε • lift f M)).IsPositive := by
  obtain ⟨ε, hε, hplus, hcplus, hminus, hcminus⟩ := fractional_diagonal_perturb occ hocc M hM
  have hG := operator_decomposition G hp.isSelfAdjoint hf occ heig
  have hec : ∀ i, (1 - G) (f i) = ((1 - occ i : ℝ) : ℂ) • f i := by
    intro i
    simp only [_root_.sub_apply, one_apply_eq_self, heig,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hGc := operator_decomposition (1 - G) hc.isSelfAdjoint hf
    (fun i => 1 - occ i) hec
  rw [diagonal_complement] at hGc
  have hp_tail := positive_tail G hp f
  have hc_tail := positive_tail (1 - G) hc f
  have hplus_eq : G + ε • lift f M =
      lift f (Matrix.diagonal (fun i => (occ i : ℂ)) + ε • M) +
        (1 - projection f) * G * (1 - projection f) := by
    rw [lift_add, lift_real_smul]
    convert congrArg (fun X => X + ε • lift f M) hG using 1; abel
  have hminus_eq : G - ε • lift f M =
      lift f (Matrix.diagonal (fun i => (occ i : ℂ)) - ε • M) +
        (1 - projection f) * G * (1 - projection f) := by
    rw [lift_sub, lift_real_smul]
    convert congrArg (fun X => X - ε • lift f M) hG using 1; abel
  have hcplus_eq : 1 - (G + ε • lift f M) =
      lift f (1 - (Matrix.diagonal (fun i => (occ i : ℂ)) + ε • M)) +
        (1 - projection f) * (1 - G) * (1 - projection f) := by
    rw [lift_sub, lift_add, lift_real_smul]
    have h := hGc
    rw [lift_sub] at h
    convert congrArg (fun X => X - ε • lift f M) h using 1 <;> abel
  have hcminus_eq : 1 - (G - ε • lift f M) =
      lift f (1 - (Matrix.diagonal (fun i => (occ i : ℂ)) - ε • M)) +
        (1 - projection f) * (1 - G) * (1 - projection f) := by
    rw [lift_sub, lift_sub, lift_real_smul]
    have h := hGc
    rw [lift_sub] at h
    convert congrArg (fun X => X + ε • lift f M) h using 1 <;> abel
  refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
  · rw [hplus_eq]; exact (lift_positive f hplus).add hp_tail
  · rw [hcplus_eq]; exact (lift_positive f hcplus).add hc_tail
  · rw [hminus_eq]; exact (lift_positive f hminus).add hp_tail
  · rw [hcminus_eq]; exact (lift_positive f hcminus).add hc_tail

/-- Actual Hilbert and genuine-form version of DRE9 Section 3's local split.
Explicit domain membership is required; full extended resource traces are not supplied. -/
theorem two_eigenvector_form_split (G : H →L[ℂ] H) (hp : G.IsPositive)
    (hc : (1 - G).IsPositive) (D : Submodule ℂ H) (E Q : PositiveForm D)
    (f : Fin 2 → D) (hf : Orthonormal ℂ (fun i => (f i : H)))
    (occ : Fin 2 → ℝ) (heig : ∀ i, G (f i) = (occ i : ℂ) • (f i : H))
    (hocc : ∀ i, 0 < occ i ∧ occ i < 1) :
    ∃ (M : H2) (A : H →L[ℂ] H) (ε : ℝ),
      A = lift (fun i => (f i : H)) M ∧ M.IsHermitian ∧ IsSelfAdjoint A ∧ A ≠ 0 ∧
      FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range A.toLinearMap) ≤ 2 ∧
      (∀ x, A x ∈ D) ∧ (∀ x, A x ∈ Submodule.span ℂ (Set.range (fun i => (f i : H)))) ∧
      (∀ x, (∀ i, inner ℂ (f i : H) x = 0) → A x = 0) ∧ 0 < ε ∧
      LinearMap.trace ℂ (Submodule.span ℂ (Set.range (fun i => (f i : H))))
        (spanRestriction (fun i => (f i : H)) M) = 0 ∧
      numberIncrement (fun i => (f i : H)) A = 0 ∧
      formIncrement E f M = 0 ∧ formIncrement Q f M = 0 ∧
      (∀ r : ℝ, numberIncrement (fun i => (f i : H)) (r • A) = 0 ∧
        formIncrement E f (r • M) = 0 ∧ formIncrement Q f (r • M) = 0) ∧
      (G + ε • A).IsPositive ∧ (1 - (G + ε • A)).IsPositive ∧
      (G - ε • A).IsPositive ∧ (1 - (G - ε • A)).IsPositive := by
  obtain ⟨M, hM, hM0, ht, hE, hQ⟩ := two_resources_nonzero
    (formMatrix E f) (formMatrix Q f) (formMatrix_hermitian E f) (formMatrix_hermitian Q f)
  obtain ⟨ε, hε, hplus, hcplus, hminus, hcminus⟩ := global_fractional_perturb G hp hc
    (fun i => (f i : H)) hf occ heig hocc M hM
  refine ⟨M, lift (fun i => (f i : H)) M, ε, rfl, hM, lift_selfAdjoint _ hM,
    lift_ne_zero hf hM0, lift_finite_rank hf M, lift_rank_at_most_two hf M,
    lift_mem_domain f M, lift_mem_span _ M, ?_, hε, ?_, ?_, ?_, ?_, ?_,
    hplus, hcplus, hminus, hcminus⟩
  · intro x hx; exact lift_annihilates_orthogonal _ M hx
  · rw [spanRestriction_trace hf, ht]
  · rw [numberIncrement_lift hf, ht]
  · rw [formIncrement_lift E hf, hE]
  · rw [formIncrement_lift Q hf, hQ]
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · rw [← lift_real_smul, numberIncrement_lift hf, Matrix.trace_smul, ht, smul_zero]
    · rw [formIncrement_lift E hf, Matrix.mul_smul, Matrix.trace_smul, hE, smul_zero]
    · rw [formIncrement_lift Q hf, Matrix.mul_smul, Matrix.trace_smul, hQ, smul_zero]

end C112.Hilbert
