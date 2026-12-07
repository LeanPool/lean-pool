/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualLorentzChartLocalUniqueness
public import LeanPool.C179Clock.C179Cover.ActualIndividualLorentz
public import LeanPool.C179Clock.C179Cover.ActualNativeDiagonalLaurent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Native Lorentz Rows Det. -/

@[expose] public section
namespace C179Cover

open Matrix A62U5.Deck
open scoped MatrixGroups
noncomputable section

/-- The diagonal matrix of the signed Lorentz bilinear form. -/
def c179LorentzJ : CoverMatrix := Matrix.diagonal ![1, -1, -1]

/-- The diagonal Lorentz matrix is an involution. -/
theorem c179_lorentz_J_square : c179LorentzJ * c179LorentzJ = 1 := by
  change Matrix.diagonal (![1, -1, -1] : Fin 3 → ℝ) *
    Matrix.diagonal (![1, -1, -1] : Fin 3 → ℝ) = 1
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin 3 => (![1, -1, -1] : Fin 3 → ℝ) i *
      (![1, -1, -1] : Fin 3 → ℝ) i) = fun _ => (1 : ℝ) := by
    funext i
    fin_cases i <;> norm_num
  rw [h, Matrix.diagonal_one]

private theorem c179_lorentz_standard_pair (i j : Fin 3) :
    lorentzPair (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = c179LorentzJ i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [lorentzPair, c179LorentzJ, Matrix.diagonal_apply, Pi.single_apply]

private theorem c179_lorentz_column_entry (M : CoverMatrix) (i j : Fin 3) :
    (Mᵀ * c179LorentzJ * M) i j = lorentzPair (M.col i) (M.col j) := by
  rw [Matrix.mul_apply]
  simp [c179LorentzJ, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.col,
    Fin.sum_univ_three, lorentzPair]
  ring

/-- A row Gram entry is the Lorentz pairing of the corresponding rows. -/
theorem c179_lorentz_row_entry (M : CoverMatrix) (i j : Fin 3) :
    (M * c179LorentzJ * Mᵀ) i j = lorentzPair (M i) (M j) := by
  rw [Matrix.mul_apply]
  simp [c179LorentzJ, Matrix.mul_diagonal, Matrix.transpose_apply,
    Fin.sum_univ_three, lorentzPair]
  ring

/-- A matrix preserving the Lorentz pairing also preserves its row Gram matrix. -/
theorem c179_row_lorentz_of_pair (M : CoverMatrix)
    (h : ∀ u v : CoverVector, lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v) :
    M * c179LorentzJ * Mᵀ = c179LorentzJ := by
  have hCol : Mᵀ * c179LorentzJ * M = c179LorentzJ := by
    apply Matrix.ext
    intro i j
    rw [c179_lorentz_column_entry]
    have ht := h (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, c179_lorentz_standard_pair] at ht
    exact ht
  have hLeft : (c179LorentzJ * Mᵀ * c179LorentzJ) * M = 1 := by
    calc
      _ = c179LorentzJ * (Mᵀ * c179LorentzJ * M) := by simp only [mul_assoc]
      _ = _ := by rw [hCol, c179_lorentz_J_square]
  have hRight : M * (c179LorentzJ * Mᵀ * c179LorentzJ) = 1 :=
    (_root_.mul_eq_one_comm).mp hLeft
  calc
    M * c179LorentzJ * Mᵀ = (M * (c179LorentzJ * Mᵀ * c179LorentzJ)) * c179LorentzJ := by
      simp only [mul_assoc, c179_lorentz_J_square, mul_one]
    _ = _ := by rw [hRight, one_mul]

theorem c179_actual_deck_row_lorentz_matrix (p : PGL(2, ℝ)) :
    actualDeckMatrix p * c179LorentzJ * (actualDeckMatrix p)ᵀ = c179LorentzJ :=
  c179_row_lorentz_of_pair _ (c179_actual_individual_deck_lorentz p)

theorem c179_actual_deck_rows_for_chart (p : PGL(2, ℝ)) :
    c179LorentzChartRows (actualDeckMatrix p) := by
  let M := actualDeckMatrix p
  have hRow (i j : Fin 3) : lorentzPair (M i) (M j) = c179LorentzJ i j := by
    rw [← c179_lorentz_row_entry, c179_actual_deck_row_lorentz_matrix]
  change lorentzPair (M 0) (M 0) = 1 ∧ lorentzPair (M 1) (M 1) = -1 ∧
    lorentzPair (M 0) (M 1) = 0 ∧ lorentzPair (M 0) (M 2) = 0 ∧
    lorentzPair (M 1) (M 2) = 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [c179LorentzJ, Matrix.diagonal_apply] using hRow 0 0
  · simpa [c179LorentzJ, Matrix.diagonal_apply] using hRow 1 1
  · simpa [c179LorentzJ, Matrix.diagonal_apply] using hRow 0 1
  · simpa [c179LorentzJ, Matrix.diagonal_apply] using hRow 0 2
  · simpa [c179LorentzJ, Matrix.diagonal_apply] using hRow 1 2

theorem c179_normalized_lorentz_det_cube (A : A62U5.Deck.RGL) :
    (normalizedLorentz A).det = A.det.val ^ 3 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.det_fin_three]
  simp [normalizedLorentz]
  ring

theorem c179_actual_deck_det_one_of_GL_det_one (A : A62U5.Deck.RGL)
    (hA : A.det.val = 1) : (actualDeckMatrix (ProjGenLinGroup.mk A)).det = 1 := by
  rw [actual_deck_eq_of_normalized _ (by rw [hA, abs_one]), c179_normalized_lorentz_det_cube,
    hA, one_pow]

theorem c179_native_diagonal_label_det_one (a : ℝˣ) :
    (actualDeckMatrix (c179NativeDiagonalLabel a)).det = 1 := by
  apply c179_actual_deck_det_one_of_GL_det_one
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change (Matrix.diagonal (c179DiagonalEntries a)).det = 1
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  exact a.mul_inv

theorem c179_native_conj_diagonal_label_det_one (p : PGL(2, ℝ)) (a : ℝˣ) :
    (actualDeckMatrix (p * c179NativeDiagonalLabel a * p⁻¹)).det = 1 := by
  rw [actual_deck_mul, actual_deck_mul, Matrix.det_mul, Matrix.det_mul,
    c179_native_diagonal_label_det_one, mul_one, ← Matrix.det_mul, ← actual_deck_mul,
    mul_inv_cancel, actual_deck_one, Matrix.det_one]

end
end C179Cover
