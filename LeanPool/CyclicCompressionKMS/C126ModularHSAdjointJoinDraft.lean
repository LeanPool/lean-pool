/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ModularHSBinaryCertificateJoinDraft

/-!
C126 / 017a: exact finite Hilbert--Schmidt adjoint of the canonical-certificate
binary right action. The focused private compile and ordinary axiom audit passed.
No matrix commutation is assumed. The right order U_i * Pi_i * F is essential.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix C126ModularHSCertificatesDraft

namespace C126ModularHSAdjointJoinDraft

variable {N : Type*} [Fintype N] [DecidableEq N]

open C126ModularHSBinaryCertificateJoinDraft

omit [DecidableEq N] in
/-- The algebraic map called `mixVstar` in the binary certificate join is
literally adjoint to its `mixV` for the conjugate-linear-first trace pairing.
This theorem uses the existing definitions rather than duplicating them. -/
theorem binary_mixVstar_hs_pairing
    (w : Fin 2 → ℝ) (F : Matrix N N ℂ)
    (Pi : Fin 2 → Matrix N N ℂ)
    (hF : Fᴴ = F) (hPi : ∀ i, (Pi i)ᴴ = Pi i)
    (T : Matrix N N ℂ) (U : Fin 2 → Matrix N N ℂ) :
    (∑ i, Matrix.trace ((mixV w F Pi T i)ᴴ * U i)) =
      Matrix.trace (Tᴴ * mixVstar w F Pi U) := by
  classical
  change (∑ i, Matrix.trace (((w i : ℂ) • (T * F * Pi i))ᴴ * U i)) =
    Matrix.trace (Tᴴ * (∑ i, (w i : ℂ) • (U i * Pi i * F)))
  calc
    (∑ i, Matrix.trace (((w i : ℂ) • (T * F * Pi i))ᴴ * U i)) =
        ∑ i, Matrix.trace (Tᴴ * ((w i : ℂ) • (U i * Pi i * F))) := by
      apply Finset.sum_congr rfl
      intro i _
      have hw : star (w i : ℂ) = (w i : ℂ) := by simp
      calc
        Matrix.trace (((w i : ℂ) • (T * F * Pi i))ᴴ * U i) =
            (w i : ℂ) • Matrix.trace ((Pi i * (F * Tᴴ)) * U i) := by
          simp only [Matrix.conjTranspose_smul, hw, Matrix.conjTranspose_mul,
            hPi i, hF, Matrix.smul_mul, Matrix.trace_smul]
        _ = (w i : ℂ) • Matrix.trace ((Pi i * F) * (Tᴴ * U i)) := by
          simp only [mul_assoc]
        _ = (w i : ℂ) • Matrix.trace ((Tᴴ * U i) * (Pi i * F)) := by
          rw [Matrix.trace_mul_comm]
        _ = (w i : ℂ) • Matrix.trace (Tᴴ * (U i * Pi i * F)) := by
          simp only [mul_assoc]
        _ = Matrix.trace (Tᴴ * ((w i : ℂ) • (U i * Pi i * F))) := by
          rw [Matrix.mul_smul, Matrix.trace_smul]
    _ = Matrix.trace (Tᴴ * (∑ i, (w i : ℂ) • (U i * Pi i * F))) := by
      rw [Matrix.mul_sum, Matrix.trace_sum]

/-- The block roots and inverse mean root used in the six strict-PD
certificates are Hermitian. This statement itself does not need PosDef. -/
theorem faithful_roots_hermitian
    (q : Fin 2 → ℝ) (Ri : Fin 2 → Matrix N N ℂ) :
    (∀ i, (rootBlock Ri i)ᴴ = rootBlock Ri i) ∧
      (inverseRootMean q Ri)ᴴ = inverseRootMean q Ri := by
  constructor
  · intro i
    exact (CFC.sqrt_nonneg (Ri i)).posSemidef.isHermitian.eq
  · rw [inverseRootMean, Matrix.conjTranspose_nonsing_inv]
    exact congrArg (fun X : Matrix N N ℂ => X⁻¹)
      ((CFC.sqrt_nonneg (weighted q Ri)).posSemidef.isHermitian.eq)

/-- Specialization of the same pairing to the faithful binary roots. The
positive-weight and strict-PD hypotheses belong to the sibling certificates;
the adjoint pairing needs only their Hermiticity. -/
theorem faithful_binary_hs_pairing
    (q : Fin 2 → ℝ) (Ri : Fin 2 → Matrix N N ℂ)
    (T : Matrix N N ℂ) (U : Fin 2 → Matrix N N ℂ) :
    (∑ i, Matrix.trace
      ((mixV (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri) T i)ᴴ * U i)) =
      Matrix.trace (Tᴴ *
        mixVstar (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri) U) := by
  obtain ⟨hPi, hF⟩ := faithful_roots_hermitian q Ri
  exact binary_mixVstar_hs_pairing (rootWeight q) (inverseRootMean q Ri)
    (rootBlock Ri) hF hPi T U

end C126ModularHSAdjointJoinDraft
