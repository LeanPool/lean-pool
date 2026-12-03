/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup00
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup01
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup02
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup03
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup04
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup05
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup06
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup07
public import LeanPool.Freely290.GeneratedOneTwoThreeCrossNeighborFourteenLookup08

/-! # One two three cross neighbor fourteen escalation -/


@[expose] public section

namespace Freely290

/-- The one two three cross neighbor fourteen upgrade lookup table for finite certificate replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup :
    Fin 9 → Fin 13 → Fin 15 → (Fin 242 × Fin 4) :=
  ![oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock00,
    oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock01,
    oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock02,
    oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock03,
    oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock04,
    oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock05,
    oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock06,
    oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock07,
    oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock08]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup_checked (i : Fin 9) (j : Fin 13) :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup i j k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (i, j, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup i j k).2) =
          true :=
  by
  fin_cases i
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup00At12_checked
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup01At12_checked
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup02At12_checked
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup03At12_checked
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup04At12_checked
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup05At12_checked
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup06At12_checked
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup07At12_checked
  · fin_cases j
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At00_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At01_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At02_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At03_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At04_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At05_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At06_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At07_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At08_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At09_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At10_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At11_checked
    · exact oneTwoThreeCrossNeighborFourteenUpgradeLookup08At12_checked

theorem oneTwoThreeCrossNeighborFourteenUpgrade_universal
    (c : OneTwoThreeCrossNeighborFourteenUpgradeCode)
    (hc : OneTwoThreeCrossNeighborFourteenUpgradeValid c) :
    Universal (oneTwoThreeCrossNeighborFourteenUpgradeForm c) :=
  by
  have h := oneTwoThreeCrossNeighborFourteenUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  exact
    (matrixChangeOfBasisCheck_universal_iff h).mpr
      (oneTwoThreeCrossNeighborFourteenUpgradeRepresentative_universal
        (oneTwoThreeCrossNeighborFourteenUpgradeLookup c.1 c.2.1 c.2.2).1)

end Freely290
