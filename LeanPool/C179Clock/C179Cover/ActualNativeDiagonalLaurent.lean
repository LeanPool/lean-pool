/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeDeckAction
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.FinCases

/-! Appendix E: Actual Native Diagonal Laurent. -/

@[expose] public section
namespace C179Cover
noncomputable section

open Matrix
open scoped MatrixGroups

/-- The reciprocal pair of diagonal entries of the determinant-one diagonal family. -/
def c179DiagonalEntries (r : ℝˣ) : Fin 2 → ℝ :=
  ![(r : ℝ), ((r⁻¹ : ℝˣ) : ℝ)]

private theorem c179_diagonal_entries_mul (r s : ℝˣ) :
    c179DiagonalEntries (r * s) = fun i => c179DiagonalEntries r i * c179DiagonalEntries s i := by
  funext i
  fin_cases i
  · rfl
  · change (((r * s)⁻¹ : ℝˣ) : ℝ) = ((r⁻¹ : ℝˣ) : ℝ) * ((s⁻¹ : ℝˣ) : ℝ)
    rw [_root_.mul_inv_rev, Units.val_mul, mul_comm]

/-- The invertible two-by-two diagonal matrix associated with a nonzero real parameter. -/
def c179DiagonalGLValue (r : ℝˣ) : A62U5.Deck.RGL :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal (c179DiagonalEntries r))
    (by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      change (r : ℝ) * ((r⁻¹ : ℝˣ) : ℝ) ≠ 0
      rw [Units.mul_inv]
      exact one_ne_zero)

/-- The group homomorphism from real units to the native diagonal matrices. -/
def c179NativeDiagonalGL : ℝˣ →* A62U5.Deck.RGL where
  toFun := c179DiagonalGLValue
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change Matrix.diagonal (c179DiagonalEntries 1) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    have h : c179DiagonalEntries 1 = fun _ => (1 : ℝ) := by
      funext k
      fin_cases k <;> rfl
    rw [h, Matrix.diagonal_one]
  map_mul' r s := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change Matrix.diagonal (c179DiagonalEntries (r * s)) i j =
      (Matrix.diagonal (c179DiagonalEntries r) * Matrix.diagonal (c179DiagonalEntries s)) i j
    rw [Matrix.diagonal_mul_diagonal, c179_diagonal_entries_mul]

/-- The projective group label of the native determinant-one diagonal family. -/
def c179NativeDiagonalLabel : ℝˣ →* PGL(2, ℝ) :=
  ProjGenLinGroup.mk.comp c179NativeDiagonalGL

private theorem c179_native_diagonal_det (r : ℝˣ) : |(c179NativeDiagonalGL r).det.val| = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change |(Matrix.diagonal (c179DiagonalEntries r)).det| = 1
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  change |(r : ℝ) * ((r⁻¹ : ℝˣ) : ℝ)| = 1
  rw [Units.mul_inv, abs_one]

theorem c179_native_diagonal_lorentz (r : ℝˣ) :
    actualDeckMatrix (c179NativeDiagonalLabel r) =
      let a : ℝ := r
      let b : ℝ := (r⁻¹ : ℝˣ)
      !![(a ^ 2 + b ^ 2) / 2, 0, (a ^ 2 - b ^ 2) / 2;
         0, 1, 0;
         (a ^ 2 - b ^ 2) / 2, 0, (a ^ 2 + b ^ 2) / 2] := by
  change actualDeckMatrix (ProjGenLinGroup.mk (c179NativeDiagonalGL r)) = _
  rw [actual_deck_eq_of_normalized _ (c179_native_diagonal_det r)]
  have h00 : c179NativeDiagonalGL r 0 0 = (r : ℝ) := rfl
  have h11 : c179NativeDiagonalGL r 1 1 = ((r⁻¹ : ℝˣ) : ℝ) := rfl
  have h01 : c179NativeDiagonalGL r 0 1 = 0 := rfl
  have h10 : c179NativeDiagonalGL r 1 0 = 0 := rfl
  simp [normalizedLorentz, h00, h11, h01, h10]

theorem c179_native_diagonal_power_conjugacy (q : PGL(2, ℝ)) (r : ℝˣ) (n : ℕ) :
    (q * c179NativeDiagonalLabel r * q⁻¹) ^ n =
      q * c179NativeDiagonalLabel (r ^ n) * q⁻¹ := by
  rw [map_pow]
  exact conj_pow

end
end C179Cover
