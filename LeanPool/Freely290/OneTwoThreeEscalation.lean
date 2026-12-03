/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneTwoThreeLookup00
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup01
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup02
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup03
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup04
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup05
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup06
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup07
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup08
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup09
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup10
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup11
public import LeanPool.Freely290.GeneratedOneTwoThreeLookup12

/-! # One two three escalation -/


@[expose] public section

namespace Freely290

/-- The one two three upgrade lookup table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup : Fin 13 → Fin 17 → Fin 21 → (Fin 415 × Fin 8) :=
  ![oneTwoThreeUpgradeLookupBlock00, oneTwoThreeUpgradeLookupBlock01,
    oneTwoThreeUpgradeLookupBlock02, oneTwoThreeUpgradeLookupBlock03,
    oneTwoThreeUpgradeLookupBlock04, oneTwoThreeUpgradeLookupBlock05,
    oneTwoThreeUpgradeLookupBlock06, oneTwoThreeUpgradeLookupBlock07,
    oneTwoThreeUpgradeLookupBlock08, oneTwoThreeUpgradeLookupBlock09,
    oneTwoThreeUpgradeLookupBlock10, oneTwoThreeUpgradeLookupBlock11,
    oneTwoThreeUpgradeLookupBlock12]

private theorem oneTwoThreeUpgradeLookupRow00_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 0 j k).1))
            (oneTwoThreeUpgradeMatrix (0, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 0 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup00At00_checked
  · exact oneTwoThreeUpgradeLookup00At01_checked
  · exact oneTwoThreeUpgradeLookup00At02_checked
  · exact oneTwoThreeUpgradeLookup00At03_checked
  · exact oneTwoThreeUpgradeLookup00At04_checked
  · exact oneTwoThreeUpgradeLookup00At05_checked
  · exact oneTwoThreeUpgradeLookup00At06_checked
  · exact oneTwoThreeUpgradeLookup00At07_checked
  · exact oneTwoThreeUpgradeLookup00At08_checked
  · exact oneTwoThreeUpgradeLookup00At09_checked
  · exact oneTwoThreeUpgradeLookup00At10_checked
  · exact oneTwoThreeUpgradeLookup00At11_checked
  · exact oneTwoThreeUpgradeLookup00At12_checked
  · exact oneTwoThreeUpgradeLookup00At13_checked
  · exact oneTwoThreeUpgradeLookup00At14_checked
  · exact oneTwoThreeUpgradeLookup00At15_checked
  · exact oneTwoThreeUpgradeLookup00At16_checked

private theorem oneTwoThreeUpgradeLookupRow01_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 1 j k).1))
            (oneTwoThreeUpgradeMatrix (1, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 1 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup01At00_checked
  · exact oneTwoThreeUpgradeLookup01At01_checked
  · exact oneTwoThreeUpgradeLookup01At02_checked
  · exact oneTwoThreeUpgradeLookup01At03_checked
  · exact oneTwoThreeUpgradeLookup01At04_checked
  · exact oneTwoThreeUpgradeLookup01At05_checked
  · exact oneTwoThreeUpgradeLookup01At06_checked
  · exact oneTwoThreeUpgradeLookup01At07_checked
  · exact oneTwoThreeUpgradeLookup01At08_checked
  · exact oneTwoThreeUpgradeLookup01At09_checked
  · exact oneTwoThreeUpgradeLookup01At10_checked
  · exact oneTwoThreeUpgradeLookup01At11_checked
  · exact oneTwoThreeUpgradeLookup01At12_checked
  · exact oneTwoThreeUpgradeLookup01At13_checked
  · exact oneTwoThreeUpgradeLookup01At14_checked
  · exact oneTwoThreeUpgradeLookup01At15_checked
  · exact oneTwoThreeUpgradeLookup01At16_checked

private theorem oneTwoThreeUpgradeLookupRow02_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 2 j k).1))
            (oneTwoThreeUpgradeMatrix (2, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 2 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup02At00_checked
  · exact oneTwoThreeUpgradeLookup02At01_checked
  · exact oneTwoThreeUpgradeLookup02At02_checked
  · exact oneTwoThreeUpgradeLookup02At03_checked
  · exact oneTwoThreeUpgradeLookup02At04_checked
  · exact oneTwoThreeUpgradeLookup02At05_checked
  · exact oneTwoThreeUpgradeLookup02At06_checked
  · exact oneTwoThreeUpgradeLookup02At07_checked
  · exact oneTwoThreeUpgradeLookup02At08_checked
  · exact oneTwoThreeUpgradeLookup02At09_checked
  · exact oneTwoThreeUpgradeLookup02At10_checked
  · exact oneTwoThreeUpgradeLookup02At11_checked
  · exact oneTwoThreeUpgradeLookup02At12_checked
  · exact oneTwoThreeUpgradeLookup02At13_checked
  · exact oneTwoThreeUpgradeLookup02At14_checked
  · exact oneTwoThreeUpgradeLookup02At15_checked
  · exact oneTwoThreeUpgradeLookup02At16_checked

private theorem oneTwoThreeUpgradeLookupRow03_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (3, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 3 j k).1))
            (oneTwoThreeUpgradeMatrix (3, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 3 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup03At00_checked
  · exact oneTwoThreeUpgradeLookup03At01_checked
  · exact oneTwoThreeUpgradeLookup03At02_checked
  · exact oneTwoThreeUpgradeLookup03At03_checked
  · exact oneTwoThreeUpgradeLookup03At04_checked
  · exact oneTwoThreeUpgradeLookup03At05_checked
  · exact oneTwoThreeUpgradeLookup03At06_checked
  · exact oneTwoThreeUpgradeLookup03At07_checked
  · exact oneTwoThreeUpgradeLookup03At08_checked
  · exact oneTwoThreeUpgradeLookup03At09_checked
  · exact oneTwoThreeUpgradeLookup03At10_checked
  · exact oneTwoThreeUpgradeLookup03At11_checked
  · exact oneTwoThreeUpgradeLookup03At12_checked
  · exact oneTwoThreeUpgradeLookup03At13_checked
  · exact oneTwoThreeUpgradeLookup03At14_checked
  · exact oneTwoThreeUpgradeLookup03At15_checked
  · exact oneTwoThreeUpgradeLookup03At16_checked

private theorem oneTwoThreeUpgradeLookupRow04_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (4, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 4 j k).1))
            (oneTwoThreeUpgradeMatrix (4, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 4 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup04At00_checked
  · exact oneTwoThreeUpgradeLookup04At01_checked
  · exact oneTwoThreeUpgradeLookup04At02_checked
  · exact oneTwoThreeUpgradeLookup04At03_checked
  · exact oneTwoThreeUpgradeLookup04At04_checked
  · exact oneTwoThreeUpgradeLookup04At05_checked
  · exact oneTwoThreeUpgradeLookup04At06_checked
  · exact oneTwoThreeUpgradeLookup04At07_checked
  · exact oneTwoThreeUpgradeLookup04At08_checked
  · exact oneTwoThreeUpgradeLookup04At09_checked
  · exact oneTwoThreeUpgradeLookup04At10_checked
  · exact oneTwoThreeUpgradeLookup04At11_checked
  · exact oneTwoThreeUpgradeLookup04At12_checked
  · exact oneTwoThreeUpgradeLookup04At13_checked
  · exact oneTwoThreeUpgradeLookup04At14_checked
  · exact oneTwoThreeUpgradeLookup04At15_checked
  · exact oneTwoThreeUpgradeLookup04At16_checked

private theorem oneTwoThreeUpgradeLookupRow05_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (5, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 5 j k).1))
            (oneTwoThreeUpgradeMatrix (5, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 5 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup05At00_checked
  · exact oneTwoThreeUpgradeLookup05At01_checked
  · exact oneTwoThreeUpgradeLookup05At02_checked
  · exact oneTwoThreeUpgradeLookup05At03_checked
  · exact oneTwoThreeUpgradeLookup05At04_checked
  · exact oneTwoThreeUpgradeLookup05At05_checked
  · exact oneTwoThreeUpgradeLookup05At06_checked
  · exact oneTwoThreeUpgradeLookup05At07_checked
  · exact oneTwoThreeUpgradeLookup05At08_checked
  · exact oneTwoThreeUpgradeLookup05At09_checked
  · exact oneTwoThreeUpgradeLookup05At10_checked
  · exact oneTwoThreeUpgradeLookup05At11_checked
  · exact oneTwoThreeUpgradeLookup05At12_checked
  · exact oneTwoThreeUpgradeLookup05At13_checked
  · exact oneTwoThreeUpgradeLookup05At14_checked
  · exact oneTwoThreeUpgradeLookup05At15_checked
  · exact oneTwoThreeUpgradeLookup05At16_checked

private theorem oneTwoThreeUpgradeLookupRow06_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (6, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 6 j k).1))
            (oneTwoThreeUpgradeMatrix (6, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 6 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup06At00_checked
  · exact oneTwoThreeUpgradeLookup06At01_checked
  · exact oneTwoThreeUpgradeLookup06At02_checked
  · exact oneTwoThreeUpgradeLookup06At03_checked
  · exact oneTwoThreeUpgradeLookup06At04_checked
  · exact oneTwoThreeUpgradeLookup06At05_checked
  · exact oneTwoThreeUpgradeLookup06At06_checked
  · exact oneTwoThreeUpgradeLookup06At07_checked
  · exact oneTwoThreeUpgradeLookup06At08_checked
  · exact oneTwoThreeUpgradeLookup06At09_checked
  · exact oneTwoThreeUpgradeLookup06At10_checked
  · exact oneTwoThreeUpgradeLookup06At11_checked
  · exact oneTwoThreeUpgradeLookup06At12_checked
  · exact oneTwoThreeUpgradeLookup06At13_checked
  · exact oneTwoThreeUpgradeLookup06At14_checked
  · exact oneTwoThreeUpgradeLookup06At15_checked
  · exact oneTwoThreeUpgradeLookup06At16_checked

private theorem oneTwoThreeUpgradeLookupRow07_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (7, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 7 j k).1))
            (oneTwoThreeUpgradeMatrix (7, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 7 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup07At00_checked
  · exact oneTwoThreeUpgradeLookup07At01_checked
  · exact oneTwoThreeUpgradeLookup07At02_checked
  · exact oneTwoThreeUpgradeLookup07At03_checked
  · exact oneTwoThreeUpgradeLookup07At04_checked
  · exact oneTwoThreeUpgradeLookup07At05_checked
  · exact oneTwoThreeUpgradeLookup07At06_checked
  · exact oneTwoThreeUpgradeLookup07At07_checked
  · exact oneTwoThreeUpgradeLookup07At08_checked
  · exact oneTwoThreeUpgradeLookup07At09_checked
  · exact oneTwoThreeUpgradeLookup07At10_checked
  · exact oneTwoThreeUpgradeLookup07At11_checked
  · exact oneTwoThreeUpgradeLookup07At12_checked
  · exact oneTwoThreeUpgradeLookup07At13_checked
  · exact oneTwoThreeUpgradeLookup07At14_checked
  · exact oneTwoThreeUpgradeLookup07At15_checked
  · exact oneTwoThreeUpgradeLookup07At16_checked

private theorem oneTwoThreeUpgradeLookupRow08_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (8, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 8 j k).1))
            (oneTwoThreeUpgradeMatrix (8, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 8 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup08At00_checked
  · exact oneTwoThreeUpgradeLookup08At01_checked
  · exact oneTwoThreeUpgradeLookup08At02_checked
  · exact oneTwoThreeUpgradeLookup08At03_checked
  · exact oneTwoThreeUpgradeLookup08At04_checked
  · exact oneTwoThreeUpgradeLookup08At05_checked
  · exact oneTwoThreeUpgradeLookup08At06_checked
  · exact oneTwoThreeUpgradeLookup08At07_checked
  · exact oneTwoThreeUpgradeLookup08At08_checked
  · exact oneTwoThreeUpgradeLookup08At09_checked
  · exact oneTwoThreeUpgradeLookup08At10_checked
  · exact oneTwoThreeUpgradeLookup08At11_checked
  · exact oneTwoThreeUpgradeLookup08At12_checked
  · exact oneTwoThreeUpgradeLookup08At13_checked
  · exact oneTwoThreeUpgradeLookup08At14_checked
  · exact oneTwoThreeUpgradeLookup08At15_checked
  · exact oneTwoThreeUpgradeLookup08At16_checked

private theorem oneTwoThreeUpgradeLookupRow09_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (9, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 9 j k).1))
            (oneTwoThreeUpgradeMatrix (9, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 9 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup09At00_checked
  · exact oneTwoThreeUpgradeLookup09At01_checked
  · exact oneTwoThreeUpgradeLookup09At02_checked
  · exact oneTwoThreeUpgradeLookup09At03_checked
  · exact oneTwoThreeUpgradeLookup09At04_checked
  · exact oneTwoThreeUpgradeLookup09At05_checked
  · exact oneTwoThreeUpgradeLookup09At06_checked
  · exact oneTwoThreeUpgradeLookup09At07_checked
  · exact oneTwoThreeUpgradeLookup09At08_checked
  · exact oneTwoThreeUpgradeLookup09At09_checked
  · exact oneTwoThreeUpgradeLookup09At10_checked
  · exact oneTwoThreeUpgradeLookup09At11_checked
  · exact oneTwoThreeUpgradeLookup09At12_checked
  · exact oneTwoThreeUpgradeLookup09At13_checked
  · exact oneTwoThreeUpgradeLookup09At14_checked
  · exact oneTwoThreeUpgradeLookup09At15_checked
  · exact oneTwoThreeUpgradeLookup09At16_checked

private theorem oneTwoThreeUpgradeLookupRow10_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 10 j k).1))
            (oneTwoThreeUpgradeMatrix (10, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 10 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup10At00_checked
  · exact oneTwoThreeUpgradeLookup10At01_checked
  · exact oneTwoThreeUpgradeLookup10At02_checked
  · exact oneTwoThreeUpgradeLookup10At03_checked
  · exact oneTwoThreeUpgradeLookup10At04_checked
  · exact oneTwoThreeUpgradeLookup10At05_checked
  · exact oneTwoThreeUpgradeLookup10At06_checked
  · exact oneTwoThreeUpgradeLookup10At07_checked
  · exact oneTwoThreeUpgradeLookup10At08_checked
  · exact oneTwoThreeUpgradeLookup10At09_checked
  · exact oneTwoThreeUpgradeLookup10At10_checked
  · exact oneTwoThreeUpgradeLookup10At11_checked
  · exact oneTwoThreeUpgradeLookup10At12_checked
  · exact oneTwoThreeUpgradeLookup10At13_checked
  · exact oneTwoThreeUpgradeLookup10At14_checked
  · exact oneTwoThreeUpgradeLookup10At15_checked
  · exact oneTwoThreeUpgradeLookup10At16_checked

private theorem oneTwoThreeUpgradeLookupRow11_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 11 j k).1))
            (oneTwoThreeUpgradeMatrix (11, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 11 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup11At00_checked
  · exact oneTwoThreeUpgradeLookup11At01_checked
  · exact oneTwoThreeUpgradeLookup11At02_checked
  · exact oneTwoThreeUpgradeLookup11At03_checked
  · exact oneTwoThreeUpgradeLookup11At04_checked
  · exact oneTwoThreeUpgradeLookup11At05_checked
  · exact oneTwoThreeUpgradeLookup11At06_checked
  · exact oneTwoThreeUpgradeLookup11At07_checked
  · exact oneTwoThreeUpgradeLookup11At08_checked
  · exact oneTwoThreeUpgradeLookup11At09_checked
  · exact oneTwoThreeUpgradeLookup11At10_checked
  · exact oneTwoThreeUpgradeLookup11At11_checked
  · exact oneTwoThreeUpgradeLookup11At12_checked
  · exact oneTwoThreeUpgradeLookup11At13_checked
  · exact oneTwoThreeUpgradeLookup11At14_checked
  · exact oneTwoThreeUpgradeLookup11At15_checked
  · exact oneTwoThreeUpgradeLookup11At16_checked

private theorem oneTwoThreeUpgradeLookupRow12_checked (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup 12 j k).1))
            (oneTwoThreeUpgradeMatrix (12, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup 12 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoThreeUpgradeLookup12At00_checked
  · exact oneTwoThreeUpgradeLookup12At01_checked
  · exact oneTwoThreeUpgradeLookup12At02_checked
  · exact oneTwoThreeUpgradeLookup12At03_checked
  · exact oneTwoThreeUpgradeLookup12At04_checked
  · exact oneTwoThreeUpgradeLookup12At05_checked
  · exact oneTwoThreeUpgradeLookup12At06_checked
  · exact oneTwoThreeUpgradeLookup12At07_checked
  · exact oneTwoThreeUpgradeLookup12At08_checked
  · exact oneTwoThreeUpgradeLookup12At09_checked
  · exact oneTwoThreeUpgradeLookup12At10_checked
  · exact oneTwoThreeUpgradeLookup12At11_checked
  · exact oneTwoThreeUpgradeLookup12At12_checked
  · exact oneTwoThreeUpgradeLookup12At13_checked
  · exact oneTwoThreeUpgradeLookup12At14_checked
  · exact oneTwoThreeUpgradeLookup12At15_checked
  · exact oneTwoThreeUpgradeLookup12At16_checked

theorem oneTwoThreeUpgradeLookup_checked (i : Fin 13) (j : Fin 17) :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup i j k).1))
            (oneTwoThreeUpgradeMatrix (i, j, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup i j k).2) =
          true := by
  fin_cases i
  · exact oneTwoThreeUpgradeLookupRow00_checked j
  · exact oneTwoThreeUpgradeLookupRow01_checked j
  · exact oneTwoThreeUpgradeLookupRow02_checked j
  · exact oneTwoThreeUpgradeLookupRow03_checked j
  · exact oneTwoThreeUpgradeLookupRow04_checked j
  · exact oneTwoThreeUpgradeLookupRow05_checked j
  · exact oneTwoThreeUpgradeLookupRow06_checked j
  · exact oneTwoThreeUpgradeLookupRow07_checked j
  · exact oneTwoThreeUpgradeLookupRow08_checked j
  · exact oneTwoThreeUpgradeLookupRow09_checked j
  · exact oneTwoThreeUpgradeLookupRow10_checked j
  · exact oneTwoThreeUpgradeLookupRow11_checked j
  · exact oneTwoThreeUpgradeLookupRow12_checked j

/-- All positive squarefree values outside the two critical exceptions are represented. -/
theorem oneTwoThreeUpgrade_represents_squarefree_of_ne_critical
    (c : OneTwoThreeUpgradeCode) (hc : OneTwoThreeUpgradeValid c) {n : ℕ} (hn : 0 < n)
    (hs : Squarefree n) (hn26 : n ≠ 26) (hn58 : n ≠ 58) :
    Represents (oneTwoThreeUpgradeForm c) n :=
  by
  have h := oneTwoThreeUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  exact
    (matrixChangeOfBasisCheck_represents_iff h n).mpr
      (oneTwoThreeUpgradeRepresentative_represents_squarefree_of_ne_critical
        (oneTwoThreeUpgradeLookup c.1 c.2.1 c.2.2).1 hn hs hn26 hn58)

variable {M : Type*} [AddCommGroup M]

/-- Ambient representations of 26 and 58 fill the two possible missing tests. -/
theorem oneTwoThreeUpgrade_universal_of_comp_and_critical {Q : QuadraticForm ℤ M}
    (c : OneTwoThreeUpgradeCode) (hc : OneTwoThreeUpgradeValid c)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M) (hf : Q.comp f = oneTwoThreeUpgradeForm c)
    (h26 : Represents Q 26) (h58 : Represents Q 58) : Universal Q :=
  by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  by_cases hn26 : n = 26
  · simpa only [hn26] using h26
  · by_cases hn58 : n = 58
    · simpa only [hn58] using h58
    · apply represents_of_comp f
      rw [hf]
      exact oneTwoThreeUpgrade_represents_squarefree_of_ne_critical c hc hn hs hn26 hn58

end Freely290
