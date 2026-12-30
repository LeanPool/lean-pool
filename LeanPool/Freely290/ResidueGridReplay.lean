/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Freely290.RationalPeriodicTernaryTailCertificate

/-! Direct arithmetic for rational residue grids. -/

@[expose] public section

namespace Freely290.ResidueGridReplay

/-- Lay out the coefficient rows once, before visiting the residue pairs. -/
def gridCheck {d count denominator : ℕ}
    (changes : Fin count → Matrix (Fin d) (Fin 4) ℤ) (shift : ℤ) (a : Fin denominator)
    (eligible : Fin denominator → Fin denominator → Bool)
    (choose : Fin denominator → Fin denominator → Fin count) : Bool :=
  let matrices := Array.ofFn fun i : Fin count ↦ (List.finRange d).map fun j ↦
    (changes i j 0, changes i j 1, changes i j 2, changes i j 3)
  (List.finRange denominator).all fun b ↦ (List.finRange denominator).all fun c ↦
    !(eligible b c) ||
      let index := choose b c
      let rows := matrices[index.val]'(by simpa only [matrices, Array.size_ofFn] using index.isLt)
      rows.all fun (first, second, third, fourth) ↦
        (first * (a.val : ℤ) + second * (b.val : ℤ) + third * (c.val : ℤ) +
          fourth * shift) % (denominator : ℤ) == 0

theorem gridCheck_eq_true {d count denominator : ℕ}
    (changes : Fin count → Matrix (Fin d) (Fin 4) ℤ) (shift : ℤ) (a : Fin denominator)
    (eligible : Fin denominator → Fin denominator → Bool)
    (choose : Fin denominator → Fin denominator → Fin count) :
    gridCheck changes shift a eligible choose = true ↔
      ∀ b c, eligible b c = true →
        residueDivisibilityCheck (changes (choose b c)) (denominator : ℤ)
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), shift] = true := by
  simp only [gridCheck, Array.getElem_ofFn, List.all_map, Function.comp_apply, Fin.eta,
    List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, or_iff_not_imp_left, not_not, beq_iff_eq, residueDivisibilityCheck,
    decide_eq_true_eq, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Int.dvd_iff_emod_eq_zero]
  rfl

/-- The direct test is equivalent to the original periodic block test. -/
theorem periodicBlock_eq_true {d count : ℕ} (B : Matrix (Fin 3) (Fin 3) ℤ)
    (denominator coefficient : ℕ) (changes : Fin count → Matrix (Fin d) (Fin 4) ℤ)
    (good : ℤ → Bool) (w : ℕ) (a : Fin denominator)
    (choose : Fin denominator → Fin denominator → Fin count) :
    gridCheck changes ((w : ℤ) % (denominator : ℤ)) a
        (fun b c ↦ good (matrixValueForReplay B ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
          (coefficient : ℤ) * (w : ℤ) ^ 2)) choose = true ↔
      rationalPeriodicResidueBlockCheck B denominator coefficient changes good w a choose =
        true := by
  rw [gridCheck_eq_true]
  simp only [rationalPeriodicResidueBlockCheck, coordinateAllDecision_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, or_iff_not_imp_left, not_not,
    matrixValueForReplay_eq_value]

/-- Select direct arithmetic for periodic residue certificate replay. -/
scoped instance (priority := 1100) periodicBlockDecidable {d count : ℕ}
    (B : Matrix (Fin 3) (Fin 3) ℤ) (denominator coefficient : ℕ)
    (changes : Fin count → Matrix (Fin d) (Fin 4) ℤ) (good : ℤ → Bool)
    (w : ℕ) (a : Fin denominator) (choose : Fin denominator → Fin denominator → Fin count) :
    Decidable (rationalPeriodicResidueBlockCheck B denominator coefficient changes good w a
      choose = true) :=
  decidable_of_iff _ (periodicBlock_eq_true B denominator coefficient changes good w a choose)

end Freely290.ResidueGridReplay
