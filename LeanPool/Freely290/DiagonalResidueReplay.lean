/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Freely290.ResidueGridReplay
public import LeanPool.Freely290.RegularDiagonalPeriodic
public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! Replay residue grids for the diagonal source forms. -/

@[expose] public section

namespace Freely290.DiagonalResidueReplay

/-- Compute the diagonal form directly from its three coefficients. -/
def diagonalValue (kind : RegularDiagonalKind) (a b c : ℤ) : ℤ :=
  (regularDiagonalWeights kind 0 : ℤ) * (a * a) +
    (regularDiagonalWeights kind 1 : ℤ) * (b * b) +
    (regularDiagonalWeights kind 2 : ℤ) * (c * c)

theorem diagonalValue_eq (kind : RegularDiagonalKind) (a b c : ℤ) :
    diagonalValue kind a b c = matrixValue (regularDiagonalMatrix kind) ![a, b, c] := by
  simp [diagonalValue, matrixValue, regularDiagonalMatrix, Matrix.diagonal, Fin.sum_univ_three]
  ring

theorem diagonalBlock_eq_true {d count : ℕ} (kind : RegularDiagonalKind)
    (denominator coefficient : ℕ) (changes : Fin count → Matrix (Fin d) (Fin 4) ℤ)
    (good : ℤ → Bool) (w : ℕ) (a : Fin denominator)
    (choose : Fin denominator → Fin denominator → Fin count) :
    ResidueGridReplay.gridCheck changes ((w : ℤ) % (denominator : ℤ)) a
        (fun b c ↦ good (diagonalValue kind a.val b.val c.val +
          (coefficient : ℤ) * (w : ℤ) ^ 2)) choose = true ↔
      rationalPeriodicResidueBlockCheck (regularDiagonalMatrix kind) denominator coefficient
        changes good w a choose = true := by
  rw [ResidueGridReplay.gridCheck_eq_true]
  simp only [rationalPeriodicResidueBlockCheck, coordinateAllDecision_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, or_iff_not_imp_left, not_not, diagonalValue_eq]

/-- Replay diagonal forms using three products in place of a matrix sum. -/
scoped instance (priority := 1200) diagonalBlockDecidable {d count : ℕ}
    (kind : RegularDiagonalKind) (denominator coefficient : ℕ)
    (changes : Fin count → Matrix (Fin d) (Fin 4) ℤ) (good : ℤ → Bool)
    (w : ℕ) (a : Fin denominator) (choose : Fin denominator → Fin denominator → Fin count) :
    Decidable (rationalPeriodicResidueBlockCheck (regularDiagonalMatrix kind) denominator
      coefficient changes good w a choose = true) :=
  decidable_of_iff _ (diagonalBlock_eq_true kind denominator coefficient changes good w a choose)

theorem threeSquaresBlock_eq_true {d count : ℕ} (denominator coefficient : ℕ)
    (changes : Fin count → Matrix (Fin d) (Fin 4) ℤ) (good : ℤ → Bool)
    (w : ℕ) (a : Fin denominator) (choose : Fin denominator → Fin denominator → Fin count) :
    ResidueGridReplay.gridCheck changes ((w : ℤ) % (denominator : ℤ)) a
        (fun b c ↦ good ((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + (c.val : ℤ) ^ 2 +
          (coefficient : ℤ) * (w : ℤ) ^ 2)) choose = true ↔
      rationalThreeSquaresResidueBlockCheck denominator coefficient changes good w a choose =
        true := by
  rw [ResidueGridReplay.gridCheck_eq_true, rationalThreeSquaresResidueBlockCheck,
    decide_eq_true_eq]

/-- Use the same residue grid when the source form is a sum of three squares. -/
scoped instance (priority := 1200) threeSquaresBlockDecidable {d count : ℕ}
    (denominator coefficient : ℕ) (changes : Fin count → Matrix (Fin d) (Fin 4) ℤ)
    (good : ℤ → Bool) (w : ℕ) (a : Fin denominator)
    (choose : Fin denominator → Fin denominator → Fin count) :
    Decidable (rationalThreeSquaresResidueBlockCheck denominator coefficient changes good w a
      choose = true) :=
  decidable_of_iff _ (threeSquaresBlock_eq_true denominator coefficient changes good w a choose)

end Freely290.DiagonalResidueReplay
