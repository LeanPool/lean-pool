/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CPTraceBound

/-! The completely bounded trace norm of an actual finite Kraus CP map.
The convention is the real supremum over all natural-number ancilla dimensions
and all complex matrices whose genuine Tr sqrt(XᴴX) is at most one. This is
standard CP norm mathematics, not a novelty claim. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

omit [Fintype n] [DecidableEq n] in
lemma matrixAmplification_smul {m : Type*}
    (z : ℂ) (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    matrixAmplification (z • T) X = z • matrixAmplification T X := by
  ext a b
  rfl

/-- Genuine all-input finite-ancilla diamond values, with system indices first.
Fin 0 is harmless and Fin 1 contains the unamplified attaining state. -/
def diamondValues (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Set ℝ :=
  {r | ∃ m : ℕ, ∃ X : Matrix (n × Fin m) (n × Fin m) ℂ,
    norm X ≤ 1 ∧ r = norm (matrixAmplification T X)}

/-- The real completely bounded trace norm convention. For CP maps below the
set is proved nonempty and bounded; no finite stabilizing dimension is assumed. -/
def diamondNorm (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ := sSup (diamondValues T)

lemma zero_mem_diamondValues (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    0 ∈ diamondValues T := by
  refine ⟨0, 0, by simp, ?_⟩
  have he : matrixAmplification T (0 : Matrix (n × Fin 0) (n × Fin 0) ℂ) = 0 :=
    Subsingleton.elim _ _
  rw [he, norm_zero]

lemma noise_diamondValues_le (L : k → Matrix n n ℂ) :
    ∀ r ∈ diamondValues (noiseOperator L).toLinearMap, r ≤ ‖jumpIntensity L‖ := by
  rintro r ⟨m, X, hX, rfl⟩
  exact (noiseMap_amplification_norm_le L X).trans
    (mul_le_of_le_one_right (_root_.norm_nonneg _) hX)

lemma noise_diamondNorm_le (L : k → Matrix n n ℂ) :
    diamondNorm (noiseOperator L).toLinearMap ≤ ‖jumpIntensity L‖ :=
  csSup_le ⟨0, zero_mem_diamondValues _⟩ (noise_diamondValues_le L)

/-- A PSD rank-one eigenprojector attains the effect norm. It is constructed
from the actual unitary diagonalization of the Kraus effect, without a duality
or intensity-bound premise. -/
theorem noise_norm_attained [Nonempty n] (L : k → Matrix n n ℂ) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ Matrix.trace P = 1 ∧
      norm P = 1 ∧ norm (noiseMap L P) = ‖jumpIntensity L‖ := by
  let Q := jumpIntensity L
  let hQ := jumpIntensity_posSemidef L
  have hm : ‖Q‖ ∈ spectrum ℝ Q := CStarAlgebra.norm_mem_spectrum_of_nonneg Q hQ.nonneg
  rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues] at hm
  obtain ⟨i, hi⟩ := hm
  let E : Matrix n n ℂ := Matrix.diagonal (Pi.single i 1)
  let U := hQ.isHermitian.eigenvectorUnitary
  let P := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U E
  have hE : E.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    by_cases hj : j = i <;> simp [hj]
  have hP : P.PosSemidef := by
    simpa only [P, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hE.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  have ht : Matrix.trace P = 1 := by
    rw [trace_conjugate]
    simp [E, Matrix.trace_diagonal]
  have hQP : Q * P = (‖Q‖ : ℂ) • P := by
    change jumpIntensity L * P = (‖Q‖ : ℂ) • P
    rw [hQ.isHermitian.spectral_theorem]
    change Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
      (Matrix.diagonal (fun j => (hQ.isHermitian.eigenvalues j : ℂ))) *
      Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U E =
      (‖Q‖ : ℂ) • Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U E
    rw [← map_mul, ← map_smul]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases ha : a = i
      · subst a
        simp [E, hi]
      · simp [E, ha]
    · simp [E, hab]
  refine ⟨P, hP, ht, ?_, ?_⟩
  · rw [norm_of_posSemidef hP, ht]
    rfl
  · rw [norm_of_posSemidef (noiseMap_posSemidef L hP), noiseMap_trace, hQP,
      Matrix.trace_smul, ht]
    simp [Q]

lemma noise_effect_norm_mem_diamondValues [Nonempty n] (L : k → Matrix n n ℂ) :
    ‖jumpIntensity L‖ ∈ diamondValues (noiseOperator L).toLinearMap := by
  obtain ⟨P, hP, ht, hn, hout⟩ := noise_norm_attained L
  let X : Matrix (n × Fin 1) (n × Fin 1) ℂ := P.submatrix Prod.fst Prod.fst
  have hX : X.PosSemidef := hP.submatrix Prod.fst
  have htX : Matrix.trace X = Matrix.trace P := by
    simp [X, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  have he : matrixAmplification (noiseOperator L).toLinearMap X =
      (noiseMap L P).submatrix Prod.fst Prod.fst := by
    ext a b
    rfl
  have htY : Matrix.trace ((noiseMap L P).submatrix Prod.fst Prod.fst :
      Matrix (n × Fin 1) (n × Fin 1) ℂ) = Matrix.trace (noiseMap L P) := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  refine ⟨1, X, ?_, ?_⟩
  · rw [norm_of_posSemidef hX, htX, ht]
    norm_num
  · rw [he, norm_of_posSemidef ((noiseMap_posSemidef L hP).submatrix Prod.fst),
      htY, ← norm_of_posSemidef (noiseMap_posSemidef L hP), hout]

/-- Exact actual CP-map diamond norm identity, including empty system spaces.
No restriction to states or Hermitian inputs appears in the norm convention. -/
theorem noise_diamondNorm_eq (L : k → Matrix n n ℂ) :
    diamondNorm (noiseOperator L).toLinearMap = ‖jumpIntensity L‖ := by
  apply le_antisymm (noise_diamondNorm_le L)
  have hb : BddAbove (diamondValues (noiseOperator L).toLinearMap) :=
    ⟨‖jumpIntensity L‖, noise_diamondValues_le L⟩
  cases isEmpty_or_nonempty n with
  | inl h =>
    have hz : jumpIntensity L = 0 := Subsingleton.elim _ _
    rw [hz, _root_.norm_zero]
    exact le_csSup hb (zero_mem_diamondValues _)
  | inr h =>
    exact le_csSup hb (noise_effect_norm_mem_diamondValues L)

end C113.SchattenOne
