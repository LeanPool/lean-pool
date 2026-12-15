/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup00
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup01
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup02
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup03
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup04
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup05
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup06
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup07
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup08
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup09
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup10
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup11
public import LeanPool.Freely290.GeneratedOneTwoFiveNeighborLookup12

/-! # One two five neighbor escalation -/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup : Fin 13 → Fin 17 → Fin 21 → (Fin 264 × Fin 8) :=
  ![oneTwoFiveNeighborUpgradeLookupBlock00, oneTwoFiveNeighborUpgradeLookupBlock01,
    oneTwoFiveNeighborUpgradeLookupBlock02, oneTwoFiveNeighborUpgradeLookupBlock03,
    oneTwoFiveNeighborUpgradeLookupBlock04, oneTwoFiveNeighborUpgradeLookupBlock05,
    oneTwoFiveNeighborUpgradeLookupBlock06, oneTwoFiveNeighborUpgradeLookupBlock07,
    oneTwoFiveNeighborUpgradeLookupBlock08, oneTwoFiveNeighborUpgradeLookupBlock09,
    oneTwoFiveNeighborUpgradeLookupBlock10, oneTwoFiveNeighborUpgradeLookupBlock11,
    oneTwoFiveNeighborUpgradeLookupBlock12]

private theorem oneTwoFiveNeighborUpgradeLookupRow00_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 0 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 0 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup00At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup00At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow01_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 1 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 1 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup01At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup01At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow02_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 2 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 2 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup02At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup02At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow03_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 3 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 3 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup03At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup03At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow04_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 4 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 4 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup04At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup04At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow05_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 5 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 5 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup05At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup05At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow06_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (6, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 6 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (6, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 6 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup06At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup06At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow07_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (7, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 7 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (7, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 7 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup07At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup07At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow08_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (8, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 8 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (8, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 8 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup08At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup08At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow09_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 9 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 9 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup09At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup09At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow10_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 10 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 10 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup10At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup10At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow11_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 11 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 11 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup11At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup11At16_checked

private theorem oneTwoFiveNeighborUpgradeLookupRow12_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup 12 j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup 12 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveNeighborUpgradeLookup12At00_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At01_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At02_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At03_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At04_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At05_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At06_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At07_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At08_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At09_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At10_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At11_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At12_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At13_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At14_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At15_checked
  · exact oneTwoFiveNeighborUpgradeLookup12At16_checked

theorem oneTwoFiveNeighborUpgradeLookup_checked (i : Fin 13) (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup i j k).1))
            (oneTwoFiveNeighborUpgradeMatrix (i, j, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup i j k).2) =
          true := by
  fin_cases i
  · exact oneTwoFiveNeighborUpgradeLookupRow00_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow01_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow02_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow03_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow04_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow05_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow06_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow07_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow08_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow09_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow10_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow11_checked j
  · exact oneTwoFiveNeighborUpgradeLookupRow12_checked j

theorem oneTwoFiveNeighborUpgrade_represents_squarefree_or_fifteen_square
    (c : OneTwoFiveNeighborUpgradeCode) (hc : OneTwoFiveNeighborUpgradeValid c) {n : ℕ}
    (hn : 0 < n) (hs : Squarefree n) :
    Represents (oneTwoFiveNeighborUpgradeForm c) n ∨ ∃ d : ℕ, n = 15 * d ^ 2 :=
  by
  have h := oneTwoFiveNeighborUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  rcases
    oneTwoFiveNeighborUpgradeRepresentative_represents_squarefree_or_fifteen_square
      (oneTwoFiveNeighborUpgradeLookup c.1 c.2.1 c.2.2).1 hn hs with
    hrep | h15
  · exact Or.inl ((matrixChangeOfBasisCheck_represents_iff h n).mpr hrep)
  · exact Or.inr h15

variable {M : Type*} [AddCommGroup M]

theorem oneTwoFiveNeighborUpgrade_universal_of_comp_and_fifteen {Q : QuadraticForm ℤ M}
    (c : OneTwoFiveNeighborUpgradeCode) (hc : OneTwoFiveNeighborUpgradeValid c)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M) (hf : Q.comp f = oneTwoFiveNeighborUpgradeForm c)
    (h15 : Represents Q 15) : Universal Q :=
  by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  rcases oneTwoFiveNeighborUpgrade_represents_squarefree_or_fifteen_square c hc hn hs with
    hrep | ⟨d, hd⟩
  · apply represents_of_comp f
    rw [hf]
    exact hrep
  · rw [hd]
    simpa only [mul_comm] using h15.sq_mul d

end Freely290
