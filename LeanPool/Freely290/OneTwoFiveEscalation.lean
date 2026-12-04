/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneTwoFiveLookup00
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup01
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup02
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup03
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup04
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup05
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup06
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup07
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup08
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup09
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup10
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup11
public import LeanPool.Freely290.GeneratedOneTwoFiveLookup12

/-! # One two five escalation -/


@[expose] public section

namespace Freely290

/-- The one two five upgrade lookup table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup : Fin 13 → Fin 17 → Fin 29 → (Fin 530 × Fin 8) :=
  ![oneTwoFiveUpgradeLookupBlock00, oneTwoFiveUpgradeLookupBlock01,
    oneTwoFiveUpgradeLookupBlock02, oneTwoFiveUpgradeLookupBlock03,
    oneTwoFiveUpgradeLookupBlock04, oneTwoFiveUpgradeLookupBlock05,
    oneTwoFiveUpgradeLookupBlock06, oneTwoFiveUpgradeLookupBlock07,
    oneTwoFiveUpgradeLookupBlock08, oneTwoFiveUpgradeLookupBlock09,
    oneTwoFiveUpgradeLookupBlock10, oneTwoFiveUpgradeLookupBlock11,
    oneTwoFiveUpgradeLookupBlock12]

private theorem oneTwoFiveUpgradeLookupRow00_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 0 j k).1))
            (oneTwoFiveUpgradeMatrix (0, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 0 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup00At00_checked
  · exact oneTwoFiveUpgradeLookup00At01_checked
  · exact oneTwoFiveUpgradeLookup00At02_checked
  · exact oneTwoFiveUpgradeLookup00At03_checked
  · exact oneTwoFiveUpgradeLookup00At04_checked
  · exact oneTwoFiveUpgradeLookup00At05_checked
  · exact oneTwoFiveUpgradeLookup00At06_checked
  · exact oneTwoFiveUpgradeLookup00At07_checked
  · exact oneTwoFiveUpgradeLookup00At08_checked
  · exact oneTwoFiveUpgradeLookup00At09_checked
  · exact oneTwoFiveUpgradeLookup00At10_checked
  · exact oneTwoFiveUpgradeLookup00At11_checked
  · exact oneTwoFiveUpgradeLookup00At12_checked
  · exact oneTwoFiveUpgradeLookup00At13_checked
  · exact oneTwoFiveUpgradeLookup00At14_checked
  · exact oneTwoFiveUpgradeLookup00At15_checked
  · exact oneTwoFiveUpgradeLookup00At16_checked

private theorem oneTwoFiveUpgradeLookupRow01_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 1 j k).1))
            (oneTwoFiveUpgradeMatrix (1, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 1 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup01At00_checked
  · exact oneTwoFiveUpgradeLookup01At01_checked
  · exact oneTwoFiveUpgradeLookup01At02_checked
  · exact oneTwoFiveUpgradeLookup01At03_checked
  · exact oneTwoFiveUpgradeLookup01At04_checked
  · exact oneTwoFiveUpgradeLookup01At05_checked
  · exact oneTwoFiveUpgradeLookup01At06_checked
  · exact oneTwoFiveUpgradeLookup01At07_checked
  · exact oneTwoFiveUpgradeLookup01At08_checked
  · exact oneTwoFiveUpgradeLookup01At09_checked
  · exact oneTwoFiveUpgradeLookup01At10_checked
  · exact oneTwoFiveUpgradeLookup01At11_checked
  · exact oneTwoFiveUpgradeLookup01At12_checked
  · exact oneTwoFiveUpgradeLookup01At13_checked
  · exact oneTwoFiveUpgradeLookup01At14_checked
  · exact oneTwoFiveUpgradeLookup01At15_checked
  · exact oneTwoFiveUpgradeLookup01At16_checked

private theorem oneTwoFiveUpgradeLookupRow02_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (2, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 2 j k).1))
            (oneTwoFiveUpgradeMatrix (2, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 2 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup02At00_checked
  · exact oneTwoFiveUpgradeLookup02At01_checked
  · exact oneTwoFiveUpgradeLookup02At02_checked
  · exact oneTwoFiveUpgradeLookup02At03_checked
  · exact oneTwoFiveUpgradeLookup02At04_checked
  · exact oneTwoFiveUpgradeLookup02At05_checked
  · exact oneTwoFiveUpgradeLookup02At06_checked
  · exact oneTwoFiveUpgradeLookup02At07_checked
  · exact oneTwoFiveUpgradeLookup02At08_checked
  · exact oneTwoFiveUpgradeLookup02At09_checked
  · exact oneTwoFiveUpgradeLookup02At10_checked
  · exact oneTwoFiveUpgradeLookup02At11_checked
  · exact oneTwoFiveUpgradeLookup02At12_checked
  · exact oneTwoFiveUpgradeLookup02At13_checked
  · exact oneTwoFiveUpgradeLookup02At14_checked
  · exact oneTwoFiveUpgradeLookup02At15_checked
  · exact oneTwoFiveUpgradeLookup02At16_checked

private theorem oneTwoFiveUpgradeLookupRow03_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 3 j k).1))
            (oneTwoFiveUpgradeMatrix (3, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 3 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup03At00_checked
  · exact oneTwoFiveUpgradeLookup03At01_checked
  · exact oneTwoFiveUpgradeLookup03At02_checked
  · exact oneTwoFiveUpgradeLookup03At03_checked
  · exact oneTwoFiveUpgradeLookup03At04_checked
  · exact oneTwoFiveUpgradeLookup03At05_checked
  · exact oneTwoFiveUpgradeLookup03At06_checked
  · exact oneTwoFiveUpgradeLookup03At07_checked
  · exact oneTwoFiveUpgradeLookup03At08_checked
  · exact oneTwoFiveUpgradeLookup03At09_checked
  · exact oneTwoFiveUpgradeLookup03At10_checked
  · exact oneTwoFiveUpgradeLookup03At11_checked
  · exact oneTwoFiveUpgradeLookup03At12_checked
  · exact oneTwoFiveUpgradeLookup03At13_checked
  · exact oneTwoFiveUpgradeLookup03At14_checked
  · exact oneTwoFiveUpgradeLookup03At15_checked
  · exact oneTwoFiveUpgradeLookup03At16_checked

private theorem oneTwoFiveUpgradeLookupRow04_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (4, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 4 j k).1))
            (oneTwoFiveUpgradeMatrix (4, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 4 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup04At00_checked
  · exact oneTwoFiveUpgradeLookup04At01_checked
  · exact oneTwoFiveUpgradeLookup04At02_checked
  · exact oneTwoFiveUpgradeLookup04At03_checked
  · exact oneTwoFiveUpgradeLookup04At04_checked
  · exact oneTwoFiveUpgradeLookup04At05_checked
  · exact oneTwoFiveUpgradeLookup04At06_checked
  · exact oneTwoFiveUpgradeLookup04At07_checked
  · exact oneTwoFiveUpgradeLookup04At08_checked
  · exact oneTwoFiveUpgradeLookup04At09_checked
  · exact oneTwoFiveUpgradeLookup04At10_checked
  · exact oneTwoFiveUpgradeLookup04At11_checked
  · exact oneTwoFiveUpgradeLookup04At12_checked
  · exact oneTwoFiveUpgradeLookup04At13_checked
  · exact oneTwoFiveUpgradeLookup04At14_checked
  · exact oneTwoFiveUpgradeLookup04At15_checked
  · exact oneTwoFiveUpgradeLookup04At16_checked

private theorem oneTwoFiveUpgradeLookupRow05_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (5, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 5 j k).1))
            (oneTwoFiveUpgradeMatrix (5, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 5 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup05At00_checked
  · exact oneTwoFiveUpgradeLookup05At01_checked
  · exact oneTwoFiveUpgradeLookup05At02_checked
  · exact oneTwoFiveUpgradeLookup05At03_checked
  · exact oneTwoFiveUpgradeLookup05At04_checked
  · exact oneTwoFiveUpgradeLookup05At05_checked
  · exact oneTwoFiveUpgradeLookup05At06_checked
  · exact oneTwoFiveUpgradeLookup05At07_checked
  · exact oneTwoFiveUpgradeLookup05At08_checked
  · exact oneTwoFiveUpgradeLookup05At09_checked
  · exact oneTwoFiveUpgradeLookup05At10_checked
  · exact oneTwoFiveUpgradeLookup05At11_checked
  · exact oneTwoFiveUpgradeLookup05At12_checked
  · exact oneTwoFiveUpgradeLookup05At13_checked
  · exact oneTwoFiveUpgradeLookup05At14_checked
  · exact oneTwoFiveUpgradeLookup05At15_checked
  · exact oneTwoFiveUpgradeLookup05At16_checked

private theorem oneTwoFiveUpgradeLookupRow06_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (6, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 6 j k).1))
            (oneTwoFiveUpgradeMatrix (6, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 6 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup06At00_checked
  · exact oneTwoFiveUpgradeLookup06At01_checked
  · exact oneTwoFiveUpgradeLookup06At02_checked
  · exact oneTwoFiveUpgradeLookup06At03_checked
  · exact oneTwoFiveUpgradeLookup06At04_checked
  · exact oneTwoFiveUpgradeLookup06At05_checked
  · exact oneTwoFiveUpgradeLookup06At06_checked
  · exact oneTwoFiveUpgradeLookup06At07_checked
  · exact oneTwoFiveUpgradeLookup06At08_checked
  · exact oneTwoFiveUpgradeLookup06At09_checked
  · exact oneTwoFiveUpgradeLookup06At10_checked
  · exact oneTwoFiveUpgradeLookup06At11_checked
  · exact oneTwoFiveUpgradeLookup06At12_checked
  · exact oneTwoFiveUpgradeLookup06At13_checked
  · exact oneTwoFiveUpgradeLookup06At14_checked
  · exact oneTwoFiveUpgradeLookup06At15_checked
  · exact oneTwoFiveUpgradeLookup06At16_checked

private theorem oneTwoFiveUpgradeLookupRow07_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (7, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 7 j k).1))
            (oneTwoFiveUpgradeMatrix (7, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 7 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup07At00_checked
  · exact oneTwoFiveUpgradeLookup07At01_checked
  · exact oneTwoFiveUpgradeLookup07At02_checked
  · exact oneTwoFiveUpgradeLookup07At03_checked
  · exact oneTwoFiveUpgradeLookup07At04_checked
  · exact oneTwoFiveUpgradeLookup07At05_checked
  · exact oneTwoFiveUpgradeLookup07At06_checked
  · exact oneTwoFiveUpgradeLookup07At07_checked
  · exact oneTwoFiveUpgradeLookup07At08_checked
  · exact oneTwoFiveUpgradeLookup07At09_checked
  · exact oneTwoFiveUpgradeLookup07At10_checked
  · exact oneTwoFiveUpgradeLookup07At11_checked
  · exact oneTwoFiveUpgradeLookup07At12_checked
  · exact oneTwoFiveUpgradeLookup07At13_checked
  · exact oneTwoFiveUpgradeLookup07At14_checked
  · exact oneTwoFiveUpgradeLookup07At15_checked
  · exact oneTwoFiveUpgradeLookup07At16_checked

private theorem oneTwoFiveUpgradeLookupRow08_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (8, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 8 j k).1))
            (oneTwoFiveUpgradeMatrix (8, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 8 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup08At00_checked
  · exact oneTwoFiveUpgradeLookup08At01_checked
  · exact oneTwoFiveUpgradeLookup08At02_checked
  · exact oneTwoFiveUpgradeLookup08At03_checked
  · exact oneTwoFiveUpgradeLookup08At04_checked
  · exact oneTwoFiveUpgradeLookup08At05_checked
  · exact oneTwoFiveUpgradeLookup08At06_checked
  · exact oneTwoFiveUpgradeLookup08At07_checked
  · exact oneTwoFiveUpgradeLookup08At08_checked
  · exact oneTwoFiveUpgradeLookup08At09_checked
  · exact oneTwoFiveUpgradeLookup08At10_checked
  · exact oneTwoFiveUpgradeLookup08At11_checked
  · exact oneTwoFiveUpgradeLookup08At12_checked
  · exact oneTwoFiveUpgradeLookup08At13_checked
  · exact oneTwoFiveUpgradeLookup08At14_checked
  · exact oneTwoFiveUpgradeLookup08At15_checked
  · exact oneTwoFiveUpgradeLookup08At16_checked

private theorem oneTwoFiveUpgradeLookupRow09_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (9, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 9 j k).1))
            (oneTwoFiveUpgradeMatrix (9, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 9 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup09At00_checked
  · exact oneTwoFiveUpgradeLookup09At01_checked
  · exact oneTwoFiveUpgradeLookup09At02_checked
  · exact oneTwoFiveUpgradeLookup09At03_checked
  · exact oneTwoFiveUpgradeLookup09At04_checked
  · exact oneTwoFiveUpgradeLookup09At05_checked
  · exact oneTwoFiveUpgradeLookup09At06_checked
  · exact oneTwoFiveUpgradeLookup09At07_checked
  · exact oneTwoFiveUpgradeLookup09At08_checked
  · exact oneTwoFiveUpgradeLookup09At09_checked
  · exact oneTwoFiveUpgradeLookup09At10_checked
  · exact oneTwoFiveUpgradeLookup09At11_checked
  · exact oneTwoFiveUpgradeLookup09At12_checked
  · exact oneTwoFiveUpgradeLookup09At13_checked
  · exact oneTwoFiveUpgradeLookup09At14_checked
  · exact oneTwoFiveUpgradeLookup09At15_checked
  · exact oneTwoFiveUpgradeLookup09At16_checked

private theorem oneTwoFiveUpgradeLookupRow10_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (10, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 10 j k).1))
            (oneTwoFiveUpgradeMatrix (10, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 10 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup10At00_checked
  · exact oneTwoFiveUpgradeLookup10At01_checked
  · exact oneTwoFiveUpgradeLookup10At02_checked
  · exact oneTwoFiveUpgradeLookup10At03_checked
  · exact oneTwoFiveUpgradeLookup10At04_checked
  · exact oneTwoFiveUpgradeLookup10At05_checked
  · exact oneTwoFiveUpgradeLookup10At06_checked
  · exact oneTwoFiveUpgradeLookup10At07_checked
  · exact oneTwoFiveUpgradeLookup10At08_checked
  · exact oneTwoFiveUpgradeLookup10At09_checked
  · exact oneTwoFiveUpgradeLookup10At10_checked
  · exact oneTwoFiveUpgradeLookup10At11_checked
  · exact oneTwoFiveUpgradeLookup10At12_checked
  · exact oneTwoFiveUpgradeLookup10At13_checked
  · exact oneTwoFiveUpgradeLookup10At14_checked
  · exact oneTwoFiveUpgradeLookup10At15_checked
  · exact oneTwoFiveUpgradeLookup10At16_checked

private theorem oneTwoFiveUpgradeLookupRow11_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (11, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 11 j k).1))
            (oneTwoFiveUpgradeMatrix (11, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 11 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup11At00_checked
  · exact oneTwoFiveUpgradeLookup11At01_checked
  · exact oneTwoFiveUpgradeLookup11At02_checked
  · exact oneTwoFiveUpgradeLookup11At03_checked
  · exact oneTwoFiveUpgradeLookup11At04_checked
  · exact oneTwoFiveUpgradeLookup11At05_checked
  · exact oneTwoFiveUpgradeLookup11At06_checked
  · exact oneTwoFiveUpgradeLookup11At07_checked
  · exact oneTwoFiveUpgradeLookup11At08_checked
  · exact oneTwoFiveUpgradeLookup11At09_checked
  · exact oneTwoFiveUpgradeLookup11At10_checked
  · exact oneTwoFiveUpgradeLookup11At11_checked
  · exact oneTwoFiveUpgradeLookup11At12_checked
  · exact oneTwoFiveUpgradeLookup11At13_checked
  · exact oneTwoFiveUpgradeLookup11At14_checked
  · exact oneTwoFiveUpgradeLookup11At15_checked
  · exact oneTwoFiveUpgradeLookup11At16_checked

private theorem oneTwoFiveUpgradeLookupRow12_checked (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup 12 j k).1))
            (oneTwoFiveUpgradeMatrix (12, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup 12 j k).2) =
          true := by
  fin_cases j
  · exact oneTwoFiveUpgradeLookup12At00_checked
  · exact oneTwoFiveUpgradeLookup12At01_checked
  · exact oneTwoFiveUpgradeLookup12At02_checked
  · exact oneTwoFiveUpgradeLookup12At03_checked
  · exact oneTwoFiveUpgradeLookup12At04_checked
  · exact oneTwoFiveUpgradeLookup12At05_checked
  · exact oneTwoFiveUpgradeLookup12At06_checked
  · exact oneTwoFiveUpgradeLookup12At07_checked
  · exact oneTwoFiveUpgradeLookup12At08_checked
  · exact oneTwoFiveUpgradeLookup12At09_checked
  · exact oneTwoFiveUpgradeLookup12At10_checked
  · exact oneTwoFiveUpgradeLookup12At11_checked
  · exact oneTwoFiveUpgradeLookup12At12_checked
  · exact oneTwoFiveUpgradeLookup12At13_checked
  · exact oneTwoFiveUpgradeLookup12At14_checked
  · exact oneTwoFiveUpgradeLookup12At15_checked
  · exact oneTwoFiveUpgradeLookup12At16_checked

theorem oneTwoFiveUpgradeLookup_checked (i : Fin 13) (j : Fin 17) :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup i j k).1))
            (oneTwoFiveUpgradeMatrix (i, j, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup i j k).2) =
          true := by
  fin_cases i
  · exact oneTwoFiveUpgradeLookupRow00_checked j
  · exact oneTwoFiveUpgradeLookupRow01_checked j
  · exact oneTwoFiveUpgradeLookupRow02_checked j
  · exact oneTwoFiveUpgradeLookupRow03_checked j
  · exact oneTwoFiveUpgradeLookupRow04_checked j
  · exact oneTwoFiveUpgradeLookupRow05_checked j
  · exact oneTwoFiveUpgradeLookupRow06_checked j
  · exact oneTwoFiveUpgradeLookupRow07_checked j
  · exact oneTwoFiveUpgradeLookupRow08_checked j
  · exact oneTwoFiveUpgradeLookupRow09_checked j
  · exact oneTwoFiveUpgradeLookupRow10_checked j
  · exact oneTwoFiveUpgradeLookupRow11_checked j
  · exact oneTwoFiveUpgradeLookupRow12_checked j

theorem oneTwoFiveUpgrade_represents_squarefree_or_critical_square
    (c : OneTwoFiveUpgradeCode) (hc : OneTwoFiveUpgradeValid c) {n : ℕ} (hn : 0 < n)
    (hs : Squarefree n) :
    Represents (oneTwoFiveUpgradeForm c) n ∨
      (∃ d : ℕ, n = 15 * d ^ 2) ∨ ∃ d : ℕ, n = 35 * d ^ 2 :=
  by
  have h := oneTwoFiveUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  rcases
    oneTwoFiveUpgradeRepresentative_represents_squarefree_or_critical_square
      (oneTwoFiveUpgradeLookup c.1 c.2.1 c.2.2).1 hn hs with
    hrep | h15 | h35
  · exact Or.inl ((matrixChangeOfBasisCheck_represents_iff h n).mpr hrep)
  · exact Or.inr (Or.inl h15)
  · exact Or.inr (Or.inr h35)

variable {M : Type*} [AddCommGroup M]

theorem oneTwoFiveUpgrade_universal_of_comp_and_critical {Q : QuadraticForm ℤ M}
    (c : OneTwoFiveUpgradeCode) (hc : OneTwoFiveUpgradeValid c) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = oneTwoFiveUpgradeForm c) (h15 : Represents Q 15)
    (h35 : Represents Q 35) : Universal Q :=
  by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  rcases oneTwoFiveUpgrade_represents_squarefree_or_critical_square c hc hn hs with hrep |
    ⟨d, hd⟩ | ⟨d, hd⟩
  · apply represents_of_comp f
    rw [hf]
    exact hrep
  · rw [hd]
    simpa only [mul_comm] using h15.sq_mul d
  · rw [hd]
    simpa only [mul_comm] using h35.sq_mul d

end Freely290
