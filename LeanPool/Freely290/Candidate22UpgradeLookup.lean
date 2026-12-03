/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup00
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup01
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup02
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup03
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup04
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup05
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup06
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup07
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup08
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup09
public import LeanPool.Freely290.GeneratedCandidate22UpgradeLookup10

/-! # Candidate 22 upgrade lookup

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup table for finite certificate replay. -/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup :
    Fin 11 → Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock10]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup_checked (a : Fin 11) (b : Fin 15) :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (a, b, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (a, b, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup a b c) =
          true :=
  by
  fin_cases a
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup00At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup01At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup02At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup03At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup04At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup05At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup06At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup07At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup08At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup09At14_checked
  · fin_cases b
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At00_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At01_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At02_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At03_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At04_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At05_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At06_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At07_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At08_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At09_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At10_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At11_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At12_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At13_checked
    · exact oneTwoFiveNeighborTwentyTwoUpgradeLookup10At14_checked

end Freely290
