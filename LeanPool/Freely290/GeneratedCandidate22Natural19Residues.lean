/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Natural19Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 22 natural 19 residues

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 0 a 00
table.
-/
def candidate22Natural19Selector0A00 (b c : Fin 8) : Fin 5 :=
  (#[0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 3, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 4, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector0A00_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 0) 0 0 candidate22Natural19Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 0 a 01
table.
-/
def candidate22Natural19Selector0A01 (b c : Fin 8) : Fin 5 :=
  (#[0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 0, 4, 0, 3, 0, 4, 0, 1, 0, 1,
          0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 0, 3, 0, 4, 0,
          3, 0, 1, 0, 1, 0, 1, 0, 1] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector0A01_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 0) 0 1 candidate22Natural19Selector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 0 a 02
table.
-/
def candidate22Natural19Selector0A02 (b c : Fin 8) : Fin 5 :=
  (#[0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 3, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 4, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector0A02_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 0) 0 2 candidate22Natural19Selector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 0 a 03
table.
-/
def candidate22Natural19Selector0A03 (b c : Fin 8) : Fin 5 :=
  (#[0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 0, 4, 0, 3, 0, 4, 0, 1, 0, 1,
          0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 0, 3, 0, 4, 0,
          3, 0, 1, 0, 1, 0, 1, 0, 1] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector0A03_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 0) 0 3 candidate22Natural19Selector0A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 0 a 04
table.
-/
def candidate22Natural19Selector0A04 (b c : Fin 8) : Fin 5 :=
  (#[0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 3, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 4, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector0A04_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 0) 0 4 candidate22Natural19Selector0A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 0 a 05
table.
-/
def candidate22Natural19Selector0A05 (b c : Fin 8) : Fin 5 :=
  (#[0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 0, 4, 0, 3, 0, 4, 0, 1, 0, 1,
          0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 0, 3, 0, 4, 0,
          3, 0, 1, 0, 1, 0, 1, 0, 1] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector0A05_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 0) 0 5 candidate22Natural19Selector0A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 0 a 06
table.
-/
def candidate22Natural19Selector0A06 (b c : Fin 8) : Fin 5 :=
  (#[0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 3, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 4, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector0A06_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 0) 0 6 candidate22Natural19Selector0A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 0 a 07
table.
-/
def candidate22Natural19Selector0A07 (b c : Fin 8) : Fin 5 :=
  (#[0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 0, 4, 0, 3, 0, 4, 0, 1, 0, 1,
          0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 0, 3, 0, 4, 0,
          3, 0, 1, 0, 1, 0, 1, 0, 1] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector0A07_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 0) 0 7 candidate22Natural19Selector0A07 =
      true :=
  by decide +kernel

theorem candidate22Natural19ResidueCover0 (a b c : Fin 8)
    (h :
      candidate22Natural19Good 0
          (matrixValue (oneTwoSixMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (102 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 5,
      residueDivisibilityCheck (candidate22Natural19Changes i) 8
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 8] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Natural19Selector0A00 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector0A00_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector0A01 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector0A01_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector0A02 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector0A02_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector0A03 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector0A03_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector0A04 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector0A04_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector0A05 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector0A05_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector0A06 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector0A06_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector0A07 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector0A07_checked b
          c h⟩

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 1 a 00
table.
-/
def candidate22Natural19Selector1A00 (b c : Fin 8) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector1A00_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 1) 1 0 candidate22Natural19Selector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 1 a 01
table.
-/
def candidate22Natural19Selector1A01 (b c : Fin 8) : Fin 5 :=
  (#[0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector1A01_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 1) 1 1 candidate22Natural19Selector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 1 a 02
table.
-/
def candidate22Natural19Selector1A02 (b c : Fin 8) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector1A02_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 1) 1 2 candidate22Natural19Selector1A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 1 a 03
table.
-/
def candidate22Natural19Selector1A03 (b c : Fin 8) : Fin 5 :=
  (#[0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector1A03_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 1) 1 3 candidate22Natural19Selector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 1 a 04
table.
-/
def candidate22Natural19Selector1A04 (b c : Fin 8) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector1A04_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 1) 1 4 candidate22Natural19Selector1A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 1 a 05
table.
-/
def candidate22Natural19Selector1A05 (b c : Fin 8) : Fin 5 :=
  (#[0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector1A05_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 1) 1 5 candidate22Natural19Selector1A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 1 a 06
table.
-/
def candidate22Natural19Selector1A06 (b c : Fin 8) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector1A06_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 1) 1 6 candidate22Natural19Selector1A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 natural 19 selector 1 a 07
table.
-/
def candidate22Natural19Selector1A07 (b c : Fin 8) : Fin 5 :=
  (#[0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 5)).getD
    (8 * b.val + c.val) 0

theorem candidate22Natural19Selector1A07_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 8 102 candidate22Natural19Changes
        (candidate22Natural19Good 1) 1 7 candidate22Natural19Selector1A07 =
      true :=
  by decide +kernel

theorem candidate22Natural19ResidueCover1 (a b c : Fin 8)
    (h :
      candidate22Natural19Good 1
          (matrixValue (oneTwoSixMatrix) ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (102 : ℤ) * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 5,
      residueDivisibilityCheck (candidate22Natural19Changes i) 8
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 8] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Natural19Selector1A00 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector1A00_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector1A01 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector1A01_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector1A02 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector1A02_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector1A03 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector1A03_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector1A04 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector1A04_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector1A05 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector1A05_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector1A06 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector1A06_checked b
          c h⟩
  · exact
      ⟨candidate22Natural19Selector1A07 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Natural19Selector1A07_checked b
          c h⟩

/-- The candidate 22 natural 19 tail data used to prove representability. -/
def candidate22Natural19Tail :
    RationalPeriodicTernaryTailCertificate candidate22Natural19Matrix (oneTwoSixPeriodic)
    where
  denominator := 8
  denominator_pos := by decide
  coefficient := 102
  count := 5
  changes := candidate22Natural19Changes
  changes_checked := candidate22Natural19Changes_checked
  shifts := 2
  good := candidate22Natural19Good
  good_periodic := candidate22Natural19Good_periodic
  residue_cover := by
    intro w a b c h
    fin_cases w
    · exact candidate22Natural19ResidueCover0 a b c h
    · exact candidate22Natural19ResidueCover1 a b c h
  period := 8
  period_pos := by decide
  four_dvd := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  bound := 102
  rows := candidate22Natural19Rows
  rows_checked := candidate22Natural19Rows_checked

end Freely290
