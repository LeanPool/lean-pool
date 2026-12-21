/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Freely290.IntegralEquivalence

/-! Replay the diagonal sign changes by testing only the three cross coefficients. -/

@[expose] public section

namespace Freely290.SignedBasisReplay

/-- Read the three signs in the order used by the signed permutation tables. -/
def signs (key : Fin 8) : Fin 4 → ℤ :=
  ![if key.val.testBit 2 then -1 else 1,
    if key.val.testBit 1 then -1 else 1,
    if key.val.testBit 0 then -1 else 1, 1]

/-- The change of basis that fixes the last coordinate. -/
def signMatrix (key : Fin 8) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal (signs key)

private theorem unimodular_signMatrix : ∀ key, unimodularCheck (signMatrix key) = true := by
  decide +kernel

private theorem sign_mul_self : ∀ key i, signs key i * signs key i = 1 := by
  decide +kernel

private theorem diagonal_coefficient (key : Fin 8) (i : Fin 4) (x : ℤ) :
    signs key i * x * signs key i = x := by
  calc
    signs key i * x * signs key i = (signs key i * signs key i) * x := by ring
    _ = x := by rw [sign_mul_self, one_mul]

private theorem last_sign (key : Fin 8) : signs key 3 = 1 := rfl

/-- The coefficient matrix shared by the two diagonal escalation families. -/
def coefficientMatrix (third last : ℤ) (cross : Fin 3 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, cross 0], ![0, 2, 0, cross 1], ![0, 0, third, cross 2], ![0, 0, 0, last]]

private theorem pullback_signMatrix (third last : ℤ) (cross : Fin 3 → ℤ) (key : Fin 8) :
    matrixPullback (coefficientMatrix third last cross) (signMatrix key) =
      coefficientMatrix third last (fun i ↦ signs key i.castSucc * cross i) := by
  ext i j
  rw [matrixPullback, signMatrix, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [coefficientMatrix, last_sign, diagonal_coefficient, sign_mul_self]

private theorem quadraticEq_coefficients (third last : ℤ) (a b : Fin 3 → ℤ) :
    matrixQuadraticEqCheck (coefficientMatrix third last a) (coefficientMatrix third last b) =
      true ↔ a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 := by
  simp only [matrixQuadraticEqCheck, decide_eq_true_eq]
  constructor
  · intro entries
    exact ⟨by simpa [coefficientMatrix] using entries 0 3,
      by simpa [coefficientMatrix] using entries 1 3,
      by simpa [coefficientMatrix] using entries 2 3⟩
  · rintro ⟨h₀, h₁, h₂⟩ i j
    fin_cases i <;> fin_cases j <;> simp [coefficientMatrix, h₀, h₁, h₂]

/-- Compare the only coefficients affected by the signs. -/
def crossCheck (key : Fin 8) (a b : Fin 3 → ℤ) : Bool :=
  (signs key 0 * a 0 == b 0) && ((signs key 1 * a 1 == b 1) && (signs key 2 * a 2 == b 2))

theorem crossCheck_eq_true (third last : ℤ) (key : Fin 8) (a b : Fin 3 → ℤ) :
    crossCheck key a b = true ↔
      matrixChangeOfBasisCheck (coefficientMatrix third last a) (coefficientMatrix third last b)
        (signMatrix key) = true := by
  simp only [matrixChangeOfBasisCheck, decide_eq_true_eq, unimodular_signMatrix, true_and,
    matrixSubformCheck, pullback_signMatrix, quadraticEq_coefficients, crossCheck,
    Bool.and_eq_true, beq_iff_eq]
  rfl

end Freely290.SignedBasisReplay
