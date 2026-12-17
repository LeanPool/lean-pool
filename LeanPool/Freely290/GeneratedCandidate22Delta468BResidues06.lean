/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta468BResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 468 bresidues 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 0
table.
-/
def candidate22Delta468BChoose6At0 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 9, 0, 0, 0, 0, 19, 0, 0, 19, 0, 0, 19, 0, 0, 5, 0, 0, 5, 0, 0, 5, 0, 0,
          0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 0
        candidate22Delta468BChoose6At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 1
table.
-/
def candidate22Delta468BChoose6At1 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 26, 0, 0, 0, 8, 3, 0, 1, 0, 0, 13, 0, 2, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 23, 0, 0, 0, 14, 0, 0, 0, 0, 7, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 2, 0, 0, 3, 0, 8, 0, 0, 0, 0, 27, 15, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 1
        candidate22Delta468BChoose6At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 2
table.
-/
def candidate22Delta468BChoose6At2 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 0, 8, 0, 0, 4, 0, 7, 0, 0, 10, 0, 0, 0, 0, 24, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 0, 8, 22, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 2, 0, 3, 1, 0, 12, 0, 0, 2,
          0, 4] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 2
        candidate22Delta468BChoose6At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 3
table.
-/
def candidate22Delta468BChoose6At3 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 0, 5, 0, 0, 5, 0, 0, 19, 0, 0, 19, 0, 0, 19, 0, 0,
          0, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 3
        candidate22Delta468BChoose6At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 4
table.
-/
def candidate22Delta468BChoose6At4 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 27, 15, 0, 0, 0,
          9, 0, 0, 9, 0, 0, 9, 0, 0, 2, 10, 0, 7, 0, 0, 12, 0, 8, 1, 3, 0, 13, 0, 0, 4, 0,
          2, 11, 0, 0, 11, 0, 0, 11, 0, 0, 0, 0, 0, 0, 4, 26, 0, 0, 0, 0, 0, 14, 0, 0, 0,
          0, 7, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_4_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 4
        candidate22Delta468BChoose6At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 5
table.
-/
def candidate22Delta468BChoose6At5 (b c : Fin 9) : Fin 30 :=
  (#[11, 0, 0, 11, 0, 0, 11, 0, 0, 0, 0, 25, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 8, 22, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 14, 0, 13, 0, 0, 1, 0, 7, 7, 1, 0, 2, 0, 0, 12, 0,
          4, 6, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0,
          24, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_5_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 5
        candidate22Delta468BChoose6At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 6
table.
-/
def candidate22Delta468BChoose6At6 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 9, 0, 0, 0, 0, 18, 0, 0, 18, 0, 0, 18, 0, 0, 18, 0, 0, 18, 0, 0, 18, 0,
          0, 0, 0, 0, 0, 11, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_6_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 6
        candidate22Delta468BChoose6At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 7
table.
-/
def candidate22Delta468BChoose6At7 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 10, 0, 3, 0, 0, 2, 0, 8, 0, 0, 14, 0, 0, 0, 0, 7, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 26, 0, 0, 0, 0, 0, 0, 0, 27, 15, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 23, 0, 4, 3, 0, 8, 0, 0, 1,
          0, 2] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_7_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 7
        candidate22Delta468BChoose6At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 468 b choose 6 8
table.
-/
def candidate22Delta468BChoose6At8 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 3, 0, 0, 0, 2, 1, 0, 7, 0, 0, 3, 0, 4, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 2, 0, 0, 0, 10, 0, 0, 0, 0, 24, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 14, 0, 1, 0, 0, 8, 0, 7, 0, 0, 0, 0, 8, 22, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate22Delta468BResidue6_8_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 9 26
        candidate22Delta468BChange (candidate22Delta468BGood 6) 6 8
        candidate22Delta468BChoose6At8 =
      true :=
  by decide +kernel

theorem candidate22Delta468BResidues6_cover (a b c : Fin 9)
    (hgood :
      candidate22Delta468BGood 6
          (matrixValue (regularDiagonalMatrix .oneOneTwo)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            26 * (6 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 30,
      residueDivisibilityCheck (candidate22Delta468BChange i) 9
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (6 : ℤ) % 9] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta468BChoose6At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta468BChoose6At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta468BChoose6At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta468BChoose6At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta468BChoose6At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta468BChoose6At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta468BChoose6At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta468BChoose6At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_7_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta468BChoose6At8 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta468BResidue6_8_checked b c
          hgood⟩

end Freely290
