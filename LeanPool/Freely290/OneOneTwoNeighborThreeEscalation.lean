/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup00
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup01
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup02
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup03
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup04
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup05
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup06
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup07
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup08
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup09
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup10
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup11
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup12
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup13
public import LeanPool.Freely290.GeneratedOneOneTwoNeighborThreeLookup14

/-! # One one two neighbor three escalation -/


@[expose] public section

namespace Freely290

/-- The one one two neighbor three upgrade lookup table for finite certificate replay. -/
def oneOneTwoNeighborThreeUpgradeLookup : Fin 15 → Fin 21 → Fin 33 → (Fin 565 × Fin 8) :=
  ![oneOneTwoNeighborThreeUpgradeLookupBlock00,
    oneOneTwoNeighborThreeUpgradeLookupBlock01,
    oneOneTwoNeighborThreeUpgradeLookupBlock02,
    oneOneTwoNeighborThreeUpgradeLookupBlock03,
    oneOneTwoNeighborThreeUpgradeLookupBlock04,
    oneOneTwoNeighborThreeUpgradeLookupBlock05,
    oneOneTwoNeighborThreeUpgradeLookupBlock06,
    oneOneTwoNeighborThreeUpgradeLookupBlock07,
    oneOneTwoNeighborThreeUpgradeLookupBlock08,
    oneOneTwoNeighborThreeUpgradeLookupBlock09,
    oneOneTwoNeighborThreeUpgradeLookupBlock10,
    oneOneTwoNeighborThreeUpgradeLookupBlock11,
    oneOneTwoNeighborThreeUpgradeLookupBlock12,
    oneOneTwoNeighborThreeUpgradeLookupBlock13,
    oneOneTwoNeighborThreeUpgradeLookupBlock14]

private theorem oneOneTwoNeighborThreeUpgradeLookupRow00_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (0, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 0 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (0, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 0 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup00At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup00At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow01_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (1, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 1 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (1, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 1 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup01At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup01At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow02_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (2, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 2 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (2, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 2 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup02At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup02At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow03_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (3, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 3 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (3, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 3 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup03At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup03At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow04_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (4, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 4 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (4, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 4 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup04At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup04At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow05_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (5, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 5 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (5, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 5 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup05At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup05At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow06_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (6, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 6 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (6, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 6 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup06At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup06At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow07_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (7, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 7 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (7, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 7 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup07At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup07At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow08_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (8, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 8 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (8, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 8 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup08At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup08At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow09_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (9, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 9 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (9, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 9 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup09At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup09At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow10_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (10, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 10 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (10, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 10 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup10At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup10At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow11_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (11, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 11 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (11, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 11 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup11At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup11At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow12_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (12, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 12 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (12, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 12 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup12At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup12At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow13_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (13, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 13 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (13, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 13 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup13At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup13At20_checked

private theorem oneOneTwoNeighborThreeUpgradeLookupRow14_checked (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (14, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup 14 j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (14, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup 14 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoNeighborThreeUpgradeLookup14At00_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At01_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At02_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At03_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At04_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At05_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At06_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At07_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At08_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At09_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At10_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At11_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At12_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At13_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At14_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At15_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At16_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At17_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At18_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At19_checked
  · exact oneOneTwoNeighborThreeUpgradeLookup14At20_checked

theorem oneOneTwoNeighborThreeUpgradeLookup_checked (i : Fin 15) (j : Fin 21) :
    ∀ k : Fin 33,
      OneOneTwoNeighborThreeUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoNeighborThreeUpgradeMatrix
              (oneOneTwoNeighborThreeUpgradeRepresentativeCodes
                (oneOneTwoNeighborThreeUpgradeLookup i j k).1))
            (oneOneTwoNeighborThreeUpgradeMatrix (i, j, k))
            (oneOneTwoNeighborThreeUpgradeAutomorphisms
              (oneOneTwoNeighborThreeUpgradeLookup i j k).2) =
          true := by
  fin_cases i
  · exact oneOneTwoNeighborThreeUpgradeLookupRow00_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow01_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow02_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow03_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow04_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow05_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow06_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow07_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow08_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow09_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow10_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow11_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow12_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow13_checked j
  · exact oneOneTwoNeighborThreeUpgradeLookupRow14_checked j

theorem oneOneTwoNeighborThreeUpgrade_represents_squarefree_or_thirty_square
    (c : OneOneTwoNeighborThreeUpgradeCode) (hc : OneOneTwoNeighborThreeUpgradeValid c)
    {n : ℕ} (hn : 0 < n) (hs : Squarefree n) :
    Represents (oneOneTwoNeighborThreeUpgradeForm c) n ∨ ∃ d : ℕ, n = 30 * d ^ 2 :=
  by
  have h := oneOneTwoNeighborThreeUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  rcases
    oneOneTwoNeighborThreeUpgradeRepresentative_represents_squarefree_or_thirty_square
      (oneOneTwoNeighborThreeUpgradeLookup c.1 c.2.1 c.2.2).1 hn hs with
    hrep | hthirty
  · exact Or.inl ((matrixChangeOfBasisCheck_represents_iff h n).mpr hrep)
  · exact Or.inr hthirty

variable {M : Type*} [AddCommGroup M]

/-- The ambient critical representation of thirty supplies every checked square fallback.
-/
theorem oneOneTwoNeighborThreeUpgrade_universal_of_comp_and_thirty {Q : QuadraticForm ℤ M}
    (c : OneOneTwoNeighborThreeUpgradeCode) (hc : OneOneTwoNeighborThreeUpgradeValid c)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M) (hf : Q.comp f = oneOneTwoNeighborThreeUpgradeForm c)
    (h30 : Represents Q 30) : Universal Q :=
  by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  rcases
    oneOneTwoNeighborThreeUpgrade_represents_squarefree_or_thirty_square c hc hn hs with
    hrep | ⟨d, hd⟩
  · apply represents_of_comp f
    rw [hf]
    exact hrep
  · rw [hd]
    simpa only [mul_comm] using h30.sq_mul d

end Freely290
