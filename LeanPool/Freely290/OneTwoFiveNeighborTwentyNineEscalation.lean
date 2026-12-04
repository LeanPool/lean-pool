/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup00
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup01
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup02
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup03
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup04
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup05
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup06
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup07
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup08
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup09
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup10
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup11
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborTwentyNineLookup12

/-! # One two five neighbor twenty nine escalation -/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup table for finite certificate replay. -/
def oneTwoFiveNeighborTwentyNineUpgradeLookup :
    Fin 13 → Fin 17 → Fin 29 → (Fin 317 × Fin 8) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookupBlock00,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock01,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock02,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock03,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock04,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock05,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock06,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock07,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock08,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock09,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock10,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock11,
    oneTwoFiveNeighborTwentyNineUpgradeLookupBlock12]

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow00_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (0, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 0 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (0, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 0 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup00At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow01_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (1, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 1 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (1, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 1 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup01At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow02_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 2 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 2 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup02At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow03_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 3 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 3 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup03At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow04_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 4 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 4 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup04At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow05_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 5 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 5 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup05At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow06_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 6 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 6 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup06At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow07_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 7 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 7 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup07At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow08_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 8 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 8 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup08At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow09_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 9 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 9 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup09At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow10_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 10 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 10 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup10At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow11_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 11 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 11 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup11At16_checked

private theorem oneTwoFiveNeighborTwentyNineUpgradeLookupRow12_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (12, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup 12 j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (12, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup 12 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At00_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At01_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At02_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At03_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At04_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At05_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At06_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At07_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At08_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At09_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At10_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At11_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At12_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At13_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At14_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At15_checked
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookup12At16_checked

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup_checked (i : Fin 13) (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup i j k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (i, j, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup i j k).2) =
          true := by
  fin_cases i
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow00_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow01_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow02_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow03_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow04_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow05_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow06_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow07_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow08_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow09_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow10_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow11_checked j
  · exact oneTwoFiveNeighborTwentyNineUpgradeLookupRow12_checked j

theorem oneTwoFiveNeighborTwentyNineUpgrade_represents_squarefree_or_fifteen_square
    (c : OneTwoFiveNeighborTwentyNineUpgradeCode)
    (hc : OneTwoFiveNeighborTwentyNineUpgradeValid c) {n : ℕ} (hn : 0 < n)
    (hs : Squarefree n) :
    Represents (oneTwoFiveNeighborTwentyNineUpgradeForm c) n ∨ ∃ d : ℕ, n = 15 * d ^ 2 :=
  by
  have h := oneTwoFiveNeighborTwentyNineUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  rcases
    oneTwoFiveNeighborTwentyNineUpgradeRepresentative_represents_squarefree_or_fifteen_square
      (oneTwoFiveNeighborTwentyNineUpgradeLookup c.1 c.2.1 c.2.2).1 hn hs with
    hrep | h15
  · exact Or.inl ((matrixChangeOfBasisCheck_represents_iff h n).mpr hrep)
  · exact Or.inr h15

variable {M : Type*} [AddCommGroup M]

theorem oneTwoFiveNeighborTwentyNineUpgrade_universal_of_comp_and_fifteen
    {Q : QuadraticForm ℤ M} (c : OneTwoFiveNeighborTwentyNineUpgradeCode)
    (hc : OneTwoFiveNeighborTwentyNineUpgradeValid c) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = oneTwoFiveNeighborTwentyNineUpgradeForm c) (h15 : Represents Q 15) :
    Universal Q := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  rcases
    oneTwoFiveNeighborTwentyNineUpgrade_represents_squarefree_or_fifteen_square c hc hn
      hs with
    hrep | ⟨d, hd⟩
  · apply represents_of_comp f
    rw [hf]
    exact hrep
  · rw [hd]
    simpa only [mul_comm] using h15.sq_mul d

end Freely290
