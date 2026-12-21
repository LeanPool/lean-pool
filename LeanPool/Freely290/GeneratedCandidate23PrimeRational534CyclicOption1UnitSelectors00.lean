/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23PrimeRational534CyclicOption1UnitNormalizationCore
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 23 prime rational 534 cyclic option 1 unit selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 23 prime rational 534 cyclic
option 1 unit selector 1 a 00 table.
-/
def candidate23PrimeRational534CyclicOption1UnitSelector1A00 (b c : Fin 5) : Fin 8 :=
  (#[0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 0, 4, 6, 0, 5, 0, 0, 0, 0] :
        Array (Fin 8)).getD
    (5 * b.val + c.val) 0

theorem candidate23PrimeRational534CyclicOption1UnitSelector1A00_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 7
        candidate23PrimeRational534Piece01Changes
        candidate23PrimeRational534CyclicOption1UnitGood1 1 0
        candidate23PrimeRational534CyclicOption1UnitSelector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 23 prime rational 534 cyclic
option 1 unit selector 1 a 01 table.
-/
def candidate23PrimeRational534CyclicOption1UnitSelector1A01 (b c : Fin 5) : Fin 8 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 8)).getD
    (5 * b.val + c.val) 0

theorem candidate23PrimeRational534CyclicOption1UnitSelector1A01_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 7
        candidate23PrimeRational534Piece01Changes
        candidate23PrimeRational534CyclicOption1UnitGood1 1 1
        candidate23PrimeRational534CyclicOption1UnitSelector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 23 prime rational 534 cyclic
option 1 unit selector 1 a 02 table.
-/
def candidate23PrimeRational534CyclicOption1UnitSelector1A02 (b c : Fin 5) : Fin 8 :=
  (#[0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] :
        Array (Fin 8)).getD
    (5 * b.val + c.val) 0

theorem candidate23PrimeRational534CyclicOption1UnitSelector1A02_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 7
        candidate23PrimeRational534Piece01Changes
        candidate23PrimeRational534CyclicOption1UnitGood1 1 2
        candidate23PrimeRational534CyclicOption1UnitSelector1A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 23 prime rational 534 cyclic
option 1 unit selector 1 a 03 table.
-/
def candidate23PrimeRational534CyclicOption1UnitSelector1A03 (b c : Fin 5) : Fin 8 :=
  (#[0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0] :
        Array (Fin 8)).getD
    (5 * b.val + c.val) 0

theorem candidate23PrimeRational534CyclicOption1UnitSelector1A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 7
        candidate23PrimeRational534Piece01Changes
        candidate23PrimeRational534CyclicOption1UnitGood1 1 3
        candidate23PrimeRational534CyclicOption1UnitSelector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 23 prime rational 534 cyclic
option 1 unit selector 1 a 04 table.
-/
def candidate23PrimeRational534CyclicOption1UnitSelector1A04 (b c : Fin 5) : Fin 8 :=
  (#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 8)).getD
    (5 * b.val + c.val) 0

theorem candidate23PrimeRational534CyclicOption1UnitSelector1A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 7
        candidate23PrimeRational534Piece01Changes
        candidate23PrimeRational534CyclicOption1UnitGood1 1 4
        candidate23PrimeRational534CyclicOption1UnitSelector1A04 =
      true :=
  by decide +kernel

end Freely290
